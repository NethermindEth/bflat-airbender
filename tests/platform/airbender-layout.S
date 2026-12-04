.section .text.noos_start_main,"ax",@progbits
.global noos_start_main
noos_start_main:
    lui a0, %hi(rodata_word)
    lw a0, %lo(rodata_word)(a0)
    j noos_start_main
.section .rodata,"a",@progbits
    .balign 128
rodata_word:
    .word 0x11223344
.section __modules,"aw",@progbits
    .word 0x12345678
.section .data,"aw",@progbits
    .word 0xdeadbeef
.section .tdata,"awT",@progbits
    .word 0xabcdef12
