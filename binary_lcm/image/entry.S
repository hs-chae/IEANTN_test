/* Diagnostic Linux harness outside the routine proof. The returned length and
 * prime words are written little-endian in the historical driver's format. */
.section .text.start,"ax",%progbits
.global _start
.type _start,%function
_start:
    mov x0, #3273
    movz x1, #(89693 & 0xffff)
    movk x1, #1, lsl #16
    mov x2, #125
    mov x3, #512
    movz x4, #0x42, lsl #16
    add x4, x4, #8
    bl pc_cover
.global pc_return
pc_return:
    movz x1, #0x42, lsl #16
    str x0, [x1]
    add x2, x0, #1
    lsl x2, x2, #3
    mov x5, x2
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, x5
    cset x0, ne
    mov x8, #93
    svc #0
.size _start,.-_start
.section .bss.output,"aw",%nobits
.balign 8
.global record
record:
    .zero 4104
