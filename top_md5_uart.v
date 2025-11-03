// uart_rx.v
module uart_rx #(
    parameter CLK_FREQ = 50000000,   // 50 MHz
    parameter BAUD_RATE = 115200
)(
    input  wire clk,
    input  wire reset,       // active-high reset
    input  wire rx,
    output reg  [7:0] data_out,
    output reg  data_valid
);
    localparam integer CLKS_PER_BIT = CLK_FREQ / BAUD_RATE;
    localparam integer HALF_CLKS_PER_BIT = CLKS_PER_BIT / 2;

    reg [15:0] clk_count = 0;
    reg [3:0] bit_index = 0;
    reg [9:0] rx_shift = 0;
    reg rx_busy = 0;
    reg rx_sync1 = 1, rx_sync2 = 1;

    // sync rx to clk domain
    always @(posedge clk) begin
        rx_sync1 <= rx;
        rx_sync2 <= rx_sync1;
    end

    always @(posedge clk or posedge reset) begin
        if (reset) begin
            rx_busy <= 0;
            data_valid <= 0;
            clk_count <= 0;
            bit_index <= 0;
            rx_shift <= 0;
            data_out <= 8'h00;
        end else begin
            data_valid <= 0;
            if (!rx_busy) begin
                if (rx_sync2 == 1'b0) begin
                    // start bit detected
                    rx_busy <= 1;
                    clk_count <= HALF_CLKS_PER_BIT;
                    bit_index <= 0;
                    rx_shift <= 0;
                end
            end else begin
                if (clk_count == CLKS_PER_BIT - 1) begin
                    clk_count <= 0;
                    // sample bit
                    if (bit_index == 0) begin
                        // start bit (ignored)
                    end else if (bit_index >= 1 && bit_index <= 8) begin
                        rx_shift[bit_index-1] <= rx_sync2;
                    end else if (bit_index == 9) begin
                        // stop bit - complete
                        data_out <= rx_shift[7:0];
                        data_valid <= 1;
                        rx_busy <= 0;
                    end
                    bit_index <= bit_index + 1;
                end else begin
                    clk_count <= clk_count + 1;
                end
            end
        end
    end
endmodule





// uart_tx.v
module uart_tx #(
    parameter CLK_FREQ = 50000000,
    parameter BAUD_RATE = 115200
)(
    input  wire clk,
    input  wire reset,      // active-high reset
    input  wire [7:0] data_in,
    input  wire send,
    output reg  tx,
    output reg  busy
);
    localparam integer CLKS_PER_BIT = CLK_FREQ / BAUD_RATE;

    reg [15:0] clk_count = 0;
    reg [3:0] bit_index = 0;
    reg [9:0] tx_shift = 10'b1111111111;

    always @(posedge clk or posedge reset) begin
        if (reset) begin
            tx <= 1'b1;
            busy <= 1'b0;
            clk_count <= 0;
            bit_index <= 0;
            tx_shift <= 10'b1111111111;
        end else begin
            if (send && !busy) begin
                // load start(0), data[7:0], stop(1)
                tx_shift <= {1'b1, data_in, 1'b0};
                busy <= 1'b1;
                clk_count <= 0;
                bit_index <= 0;
            end else if (busy) begin
                if (clk_count == CLKS_PER_BIT - 1) begin
                    clk_count <= 0;
                    tx <= tx_shift[bit_index];
                    bit_index <= bit_index + 1;
                    if (bit_index == 9) begin
                        busy <= 1'b0;
                        tx <= 1'b1;
                    end
                end else begin
                    clk_count <= clk_count + 1;
                end
            end
        end
    end
endmodule




// MD5 Synthesizable Core (full RFC1321, up to 1536-bit input)
// Inputs:
//   message : [1535:0] message bits, little-endian byte/word packing (bit 0 = LSB of first byte)
//   length  : [10:0]   message length in BITS (0..1536)
//   clk, reset, start
// Outputs:
//   digest  : [127:0] MD5 digest {A,B,C,D} where each is 32-bit little-endian word (A is MSW of digest bus)
//   done    : pulses high for one clock when digest valid
module md5_core (
    input  wire [1535:0] message,
    input  wire [10:0]   length,    // in bits
    input  wire          clk,
    input  wire          reset,
    input  wire          start,
    output reg  [127:0]  digest,
    output reg           done
);

    // Parameters
    localparam MAX_MSG_BITS = 1536;
    localparam PAD_BITS     = 2048; // allow up to 4 blocks after padding (we'll support up to 3 input blocks but pad may create up to 4)
    localparam BLOCK_BITS   = 512;
    localparam WORDS_PER_BLOCK = 16;

    // MD5 constants
    reg [31:0] K [0:63];
    reg [5:0]  s_shift [0:63];

    // Internal buffers
    reg [PAD_BITS-1:0] pad_buf;    // padded message buffer
    reg [511:0]        block_buf;  // current 512-bit block
    reg [31:0]         words [0:15];

    // Accumulators
    reg [31:0] a0, b0, c0, d0; // running accumulators
    reg [31:0] A, B, C, D;     // working registers

    // Counters & indices
    reg [2:0]  total_blocks;    // number of 512-bit blocks after padding (1..4)
    reg [2:0]  block_idx;       // current block index 0..total_blocks-1
    reg [5:0]  round_idx;       // 0..63
    reg [11:0] pad_zero_count;  // number of zero bits inserted (computed)

    // computed 64-bit len stored little-endian
    reg [63:0] bit_len64;

    // FSM states
    localparam S_IDLE      = 3'd0;
    localparam S_PAD       = 3'd1;
    localparam S_LOAD      = 3'd2;
    localparam S_ROUND     = 3'd3;
    localparam S_ADD       = 3'd4;
    localparam S_DONE      = 3'd5;

    reg [2:0] state, next_state;

    // temporary regs used in round calculation (declared at module scope)
    reg [31:0] F;
    reg [3:0]  g_idx;
    reg [31:0] temp_rot;

    // integers for constant-bounded for-loops
    integer i;

    // left-rotate function
    function [31:0] rotl;
        input [31:0] x;
        input [4:0]  n;
        begin
            rotl = (x << n) | (x >> (32 - n));
        end
    endfunction

    // Initialize K and s_shift constants (initial block is allowed for constants)
    initial begin
        K[0]  = 32'hd76aa478; K[1]  = 32'he8c7b756; K[2]  = 32'h242070db; K[3]  = 32'hc1bdceee;
        K[4]  = 32'hf57c0faf; K[5]  = 32'h4787c62a; K[6]  = 32'ha8304613; K[7]  = 32'hfd469501;
        K[8]  = 32'h698098d8; K[9]  = 32'h8b44f7af; K[10] = 32'hffff5bb1; K[11] = 32'h895cd7be;
        K[12] = 32'h6b901122; K[13] = 32'hfd987193; K[14] = 32'ha679438e; K[15] = 32'h49b40821;
        K[16] = 32'hf61e2562; K[17] = 32'hc040b340; K[18] = 32'h265e5a51; K[19] = 32'he9b6c7aa;
        K[20] = 32'hd62f105d; K[21] = 32'h02441453; K[22] = 32'hd8a1e681; K[23] = 32'he7d3fbc8;
        K[24] = 32'h21e1cde6; K[25] = 32'hc33707d6; K[26] = 32'hf4d50d87; K[27] = 32'h455a14ed;
        K[28] = 32'ha9e3e905; K[29] = 32'hfcefa3f8; K[30] = 32'h676f02d9; K[31] = 32'h8d2a4c8a;
        K[32] = 32'hfffa3942; K[33] = 32'h8771f681; K[34] = 32'h6d9d6122; K[35] = 32'hfde5380c;
        K[36] = 32'ha4beea44; K[37] = 32'h4bdecfa9; K[38] = 32'hf6bb4b60; K[39] = 32'hbebfbc70;
        K[40] = 32'h289b7ec6; K[41] = 32'heaa127fa; K[42] = 32'hd4ef3085; K[43] = 32'h04881d05;
        K[44] = 32'hd9d4d039; K[45] = 32'he6db99e5; K[46] = 32'h1fa27cf8; K[47] = 32'hc4ac5665;
        K[48] = 32'hf4292244; K[49] = 32'h432aff97; K[50] = 32'hab9423a7; K[51] = 32'hfc93a039;
        K[52] = 32'h655b59c3; K[53] = 32'h8f0ccc92; K[54] = 32'hffeff47d; K[55] = 32'h85845dd1;
        K[56] = 32'h6fa87e4f; K[57] = 32'hfe2ce6e0; K[58] = 32'ha3014314; K[59] = 32'h4e0811a1;
        K[60] = 32'hf7537e82; K[61] = 32'hbd3af235; K[62] = 32'h2ad7d2bb; K[63] = 32'heb86d391;

        s_shift[0]  = 7;  s_shift[1]  = 12; s_shift[2]  = 17; s_shift[3]  = 22;
        s_shift[4]  = 7;  s_shift[5]  = 12; s_shift[6]  = 17; s_shift[7]  = 22;
        s_shift[8]  = 7;  s_shift[9]  = 12; s_shift[10] = 17; s_shift[11] = 22;
        s_shift[12] = 7;  s_shift[13] = 12; s_shift[14] = 17; s_shift[15] = 22;
        s_shift[16] = 5;  s_shift[17] = 9;  s_shift[18] = 14; s_shift[19] = 20;
        s_shift[20] = 5;  s_shift[21] = 9;  s_shift[22] = 14; s_shift[23] = 20;
        s_shift[24] = 5;  s_shift[25] = 9;  s_shift[26] = 14; s_shift[27] = 20;
        s_shift[28] = 5;  s_shift[29] = 9;  s_shift[30] = 14; s_shift[31] = 20;
        s_shift[32] = 4;  s_shift[33] = 11; s_shift[34] = 16; s_shift[35] = 23;
        s_shift[36] = 4;  s_shift[37] = 11; s_shift[38] = 16; s_shift[39] = 23;
        s_shift[40] = 4;  s_shift[41] = 11; s_shift[42] = 16; s_shift[43] = 23;
        s_shift[44] = 4;  s_shift[45] = 11; s_shift[46] = 16; s_shift[47] = 23;
        s_shift[48] = 6;  s_shift[49] = 10; s_shift[50] = 15; s_shift[51] = 21;
        s_shift[52] = 6;  s_shift[53] = 10; s_shift[54] = 15; s_shift[55] = 21;
        s_shift[56] = 6;  s_shift[57] = 10; s_shift[58] = 15; s_shift[59] = 21;
        s_shift[60] = 6;  s_shift[61] = 10; s_shift[62] = 15; s_shift[63] = 21;
    end

    // FSM next-state combinational
    always @(*) begin
        next_state = state;
        case (state)
            S_IDLE:  if (start) next_state = S_PAD;
            S_PAD:   next_state = S_LOAD;
            S_LOAD:  next_state = S_ROUND;
            S_ROUND: if (round_idx == 6'd63) next_state = S_ADD;
                     else next_state = S_ROUND;
            S_ADD:   if (block_idx + 1 < total_blocks) next_state = S_LOAD;
                     else next_state = S_DONE;
            S_DONE:  next_state = S_IDLE;
            default: next_state = S_IDLE;
        endcase
    end

    // Main sequential block: clocked FSM and datapath
    always @(posedge clk or posedge reset) begin
        if (reset) begin
            // reset all stateful regs
            state       <= S_IDLE;
            a0          <= 32'h67452301;
            b0          <= 32'hefcdab89;
            c0          <= 32'h98badcfe;
            d0          <= 32'h10325476;
            A <= 32'h0; B <= 32'h0; C <= 32'h0; D <= 32'h0;
            total_blocks <= 3'd0;
            block_idx   <= 3'd0;
            round_idx   <= 6'd0;
            pad_buf     <= {PAD_BITS{1'b0}};
            bit_len64   <= 64'd0;
            pad_zero_count <= 0;
            digest      <= 128'h0;
            done        <= 1'b0;
        end else begin
            // default assignments to avoid inferred latches
            done <= 1'b0;

            // update state
            state <= next_state;

            case (state)
                S_IDLE: begin
                    // wait for start; keep outputs low
                    digest <= digest; // hold previous digest until new one produced
                end

                S_PAD: begin
                    // Build padded buffer deterministically (no while)
                    // Compute 64-bit length (little-endian representation)
                    bit_len64 <= {56'd0, length}; // length fits in lower bits

                    // copy message bits into pad_buf (0..MAX_MSG_BITS-1)
                    // then set '1' at position length and zeros until 64-bit length appended
                    for (i = 0; i < PAD_BITS; i = i + 1) begin
                        if (i < MAX_MSG_BITS) begin
                            // copy available message bits (if beyond length, we still assign 0)
                            if (i < length)
                                pad_buf[i] <= message[i];
                            else
                                pad_buf[i] <= 1'b0;
                        end else begin
                            pad_buf[i] <= 1'b0;
                        end
                    end

                    // append single '1' bit at index 'length'
                    if (length < PAD_BITS) pad_buf[length] <= 1'b1;

                    // compute pad_zero_count to reach bit index == 448 (mod 512)
                    // pad_zero_count is such that (length + 1 + pad_zero_count) % 512 == 448
                    // arithmetic performed combinationally here
                    begin
                        integer rem;
                        integer needed;
                        rem = (length + 1) % BLOCK_BITS;
                        needed = 0;
                        if (rem <= 448)
                            needed = 448 - rem;
                        else
                            needed = BLOCK_BITS - (rem - 448);
                        pad_zero_count <= needed;
                    end

                    // compute base index to write 64-bit length
                    // len_base = length + 1 + pad_zero_count
                    begin
                        integer len_base;
                        len_base = length + 1 + pad_zero_count;
                        // set zeros in the padding region explicitly
                        for (i = 0; i < PAD_BITS; i = i + 1) begin
                            if ((i > length) && (i < len_base))
                                pad_buf[i] <= 1'b0;
                            // place 64-bit length little-endian starting at len_base
                            else if ((i >= len_base) && (i < len_base + 64)) begin
                                pad_buf[i] <= bit_len64[i - len_base];
                            end
                        end
                        // compute total_blocks = ceil((len_base + 64) / 512)
                        total_blocks <= ((len_base + 64) + (BLOCK_BITS - 1)) / BLOCK_BITS;
                        block_idx <= 3'd0;
                    end
                end // S_PAD

                S_LOAD: begin
                    // Load current 512-bit block into words[] little-endian word packing
                    // block starting bit index:
                    integer bitstart;
                    bitstart = block_idx * BLOCK_BITS;
                    for (i = 0; i < WORDS_PER_BLOCK; i = i + 1) begin
                        // words[i] = pad_buf[bitstart + i*32 +: 32] (but we expand for compatibility)
                        words[i][0]  <= pad_buf[bitstart + i*32 + 0];
                        words[i][1]  <= pad_buf[bitstart + i*32 + 1];
                        words[i][2]  <= pad_buf[bitstart + i*32 + 2];
                        words[i][3]  <= pad_buf[bitstart + i*32 + 3];
                        words[i][4]  <= pad_buf[bitstart + i*32 + 4];
                        words[i][5]  <= pad_buf[bitstart + i*32 + 5];
                        words[i][6]  <= pad_buf[bitstart + i*32 + 6];
                        words[i][7]  <= pad_buf[bitstart + i*32 + 7];
                        words[i][8]  <= pad_buf[bitstart + i*32 + 8];
                        words[i][9]  <= pad_buf[bitstart + i*32 + 9];
                        words[i][10] <= pad_buf[bitstart + i*32 + 10];
                        words[i][11] <= pad_buf[bitstart + i*32 + 11];
                        words[i][12] <= pad_buf[bitstart + i*32 + 12];
                        words[i][13] <= pad_buf[bitstart + i*32 + 13];
                        words[i][14] <= pad_buf[bitstart + i*32 + 14];
                        words[i][15] <= pad_buf[bitstart + i*32 + 15];
                        words[i][16] <= pad_buf[bitstart + i*32 + 16];
                        words[i][17] <= pad_buf[bitstart + i*32 + 17];
                        words[i][18] <= pad_buf[bitstart + i*32 + 18];
                        words[i][19] <= pad_buf[bitstart + i*32 + 19];
                        words[i][20] <= pad_buf[bitstart + i*32 + 20];
                        words[i][21] <= pad_buf[bitstart + i*32 + 21];
                        words[i][22] <= pad_buf[bitstart + i*32 + 22];
                        words[i][23] <= pad_buf[bitstart + i*32 + 23];
                        words[i][24] <= pad_buf[bitstart + i*32 + 24];
                        words[i][25] <= pad_buf[bitstart + i*32 + 25];
                        words[i][26] <= pad_buf[bitstart + i*32 + 26];
                        words[i][27] <= pad_buf[bitstart + i*32 + 27];
                        words[i][28] <= pad_buf[bitstart + i*32 + 28];
                        words[i][29] <= pad_buf[bitstart + i*32 + 29];
                        words[i][30] <= pad_buf[bitstart + i*32 + 30];
                        words[i][31] <= pad_buf[bitstart + i*32 + 31];
                    end

                    // initialize working registers from accumulators
                    A <= a0;
                    B <= b0;
                    C <= c0;
                    D <= d0;
                    round_idx <= 6'd0;
                end // S_LOAD

                S_ROUND: begin
                    // compute F and g_idx deterministically
                    if (round_idx < 6'd16) begin
                        F <= (B & C) | ((~B) & D);
                        g_idx <= round_idx[3:0];
                    end else if (round_idx < 6'd32) begin
                        F <= (D & B) | ((~D) & C);
                        // g = (5*round + 1) % 16;
                        g_idx <= ( (5 * round_idx) + 1 ) % 16;
                    end else if (round_idx < 6'd48) begin
                        F <= B ^ C ^ D;
                        g_idx <= ( (3 * round_idx) + 5 ) % 16;
                    end else begin
                        F <= C ^ (B | (~D));
                        g_idx <= ( (7 * round_idx) ) % 16;
                    end

                    // compute temp = A + F + K[round_idx] + words[g_idx]
                    temp_rot <= A + F + K[round_idx] + words[g_idx];

                    // rotate-left by s_shift and add to B
                    // use rotl function in combinational expression
                    temp_rot <= rotl(temp_rot, s_shift[round_idx]) + B;

                    // rotate registers: A <= D; D <= C; C <= B; B <= temp_rot
                    A <= D;
                    D <= C;
                    C <= B;
                    B <= rotl(A + F + K[round_idx] + words[g_idx], s_shift[round_idx]) + B;

                    // next round
                    round_idx <= round_idx + 6'd1;
                end // S_ROUND

                S_ADD: begin
                    // add working vars into accumulators
                    a0 <= a0 + A;
                    b0 <= b0 + B;
                    c0 <= c0 + C;
                    d0 <= d0 + D;

                    // advance to next block if any
                    if (block_idx + 1 < total_blocks)
                        block_idx <= block_idx + 1;
                end

                S_DONE: begin
                    // produce final digest
                    digest <= {a0, b0, c0, d0};
                    done <= 1'b1;

                    // reset accumulators for next start (so repeated starts are deterministic)
                    a0 <= 32'h67452301;
                    b0 <= 32'hefcdab89;
                    c0 <= 32'h98badcfe;
                    d0 <= 32'h10325476;
                end

                default: begin
                    // safety: should not happen
                    state <= S_IDLE;
                end
            endcase
        end
    end

endmodule




// top_md5_uart.v
// Top module: RX bytes until newline (0x0A) or 192 bytes, then call md5_core,
// then send back 32 hex ASCII chars + newline over UART.

module top_md5_uart (
    input  wire clk,       // 50 MHz
    input  wire reset,     // active-high reset
    input  wire uart_rx,   // from PC TX
    output wire uart_tx    // to PC RX
);
    // parameters
    localparam MAX_BYTES = 192; // 1536 bits
    localparam MAX_BITS  = MAX_BYTES * 8;

    // uart wires
    wire [7:0] rx_byte;
    wire rx_valid;
    reg  tx_send;
    reg  [7:0] tx_byte;
    wire tx_busy;

    // instantiate UARTs
    uart_rx  #(.CLK_FREQ(50000000), .BAUD_RATE(115200)) U_RX (
        .clk(clk), .reset(reset), .rx(uart_rx),
        .data_out(rx_byte), .data_valid(rx_valid)
    );

    uart_tx  #(.CLK_FREQ(50000000), .BAUD_RATE(115200)) U_TX (
        .clk(clk), .reset(reset), .data_in(tx_byte),
        .send(tx_send), .tx(uart_tx), .busy(tx_busy)
    );

    // message buffer flattened
    reg [MAX_BITS-1:0] message_flat;
    reg [7:0] byte_count; // 0..192
    reg collecting;

    // md5 control
    reg start_md5;
    wire done_md5;
    wire [127:0] digest;
    reg [10:0] length_bits; // 0..1536

    // FSM states
    localparam ST_IDLE     = 3'd0;
    localparam ST_COLLECT  = 3'd1;
    localparam ST_START    = 3'd2;
    localparam ST_WAIT     = 3'd3;
    localparam ST_SENDHEX  = 3'd4;
    localparam ST_SEND_EOL = 3'd5;

    reg [2:0] state;
    reg [7:0] send_byte_idx; // 0..31 hex chars (but we'll track byte & nibble)
    reg nibble; // 0 = high nibble to send next, 1 = low nibble next
    reg [7:0] current_digest_byte;

    // instantiate md5_core (must match your md5_core ports exactly)
    // md5_core expects: message[1535:0], length (in bits), clk, reset, start, digest, done
    md5_core MD5_INST (
        .message(message_flat),
        .length(length_bits),
        .clk(clk),
        .reset(reset),
        .start(start_md5),
        .digest(digest),
        .done(done_md5)
    );

    // helper: nibble to ASCII (uppercase)
    function [7:0] nibble_to_ascii;
        input [3:0] n;
        begin
            if (n < 4'd10) nibble_to_ascii = "0" + n;
            else nibble_to_ascii = "A" + (n - 4'd10);
        end
    endfunction

    // collect bytes from UART into message_flat
    always @(posedge clk or posedge reset) begin
        if (reset) begin
            message_flat <= {MAX_BITS{1'b0}};
            byte_count <= 0;
            collecting <= 1'b1;
            state <= ST_IDLE;
            start_md5 <= 1'b0;
            length_bits <= 11'd0;
            tx_send <= 1'b0;
            tx_byte <= 8'h00;
            send_byte_idx <= 0;
            nibble <= 0;
        end else begin
            // default deasserts
            tx_send <= 1'b0;
            start_md5 <= 1'b0;

            case (state)
                ST_IDLE: begin
                    // wait for first byte to begin collecting
                    byte_count <= 0;
                    message_flat <= {MAX_BITS{1'b0}};
                    if (rx_valid) begin
                        // if first byte is newline, treat as zero-length message
                        if (rx_byte == 8'h0A) begin
                            length_bits <= 11'd0;
                            state <= ST_START;
                        end else begin
                            message_flat <= {message_flat[MAX_BITS-9:0], rx_byte};
                            byte_count <= 1;
                            state <= ST_COLLECT;
                        end
                    end
                end

                ST_COLLECT: begin
                    if (rx_valid) begin
                        if (rx_byte == 8'h0A) begin
                            // terminator received - compute length and start
                            length_bits <= byte_count * 8;
                            state <= ST_START;
                        end else begin
                            // if still space, append; else ignore further bytes
                            if (byte_count < MAX_BYTES) begin
                                message_flat <= {message_flat[MAX_BITS-9:0], rx_byte};
                                byte_count <= byte_count + 1;
                                if (byte_count + 1 == MAX_BYTES) begin
                                    // buffer full, start MD5 automatically
                                    length_bits <= (byte_count + 1) * 8;
                                    state <= ST_START;
                                end
                            end
                        end
                    end
                end

                ST_START: begin
                    // pulse start for one cycle
                    start_md5 <= 1'b1;
                    state <= ST_WAIT;
                end

                ST_WAIT: begin
                    if (done_md5) begin
                        // prepare to send hex: start from first digest byte (digest[127:120])
                        send_byte_idx <= 0;
                        nibble <= 0;
                        state <= ST_SENDHEX;
                    end
                end

                ST_SENDHEX: begin
                    if (!tx_busy) begin
                        // current byte index 0..15
                        current_digest_byte <= digest[127 - (send_byte_idx*8) -: 8];
                        if (nibble == 0) begin
                            // send high nibble
                            tx_byte <= nibble_to_ascii(current_digest_byte[7:4]);
                            tx_send <= 1'b1;
                            nibble <= 1;
                        end else begin
                            // send low nibble
                            tx_byte <= nibble_to_ascii(current_digest_byte[3:0]);
                            tx_send <= 1'b1;
                            nibble <= 0;
                            send_byte_idx <= send_byte_idx + 1;
                            if (send_byte_idx == 8'd15) begin
                                // after sending low nibble of last byte, next state will send newline
                                state <= ST_SEND_EOL;
                            end
                        end
                    end
                end

                ST_SEND_EOL: begin
                    if (!tx_busy) begin
                        tx_byte <= 8'h0A; // newline
                        tx_send <= 1'b1;
                        state <= ST_IDLE; // ready for next message
                        // clear buffer for next message
                        message_flat <= {MAX_BITS{1'b0}};
                        byte_count <= 0;
                    end
                end

                default: state <= ST_IDLE;
            endcase
        end
    end

endmodule
