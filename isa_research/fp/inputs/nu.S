/* Measured binary64 word, FPCR and FPSR returned by the AArch64 routine. */
.section .probe,"ax",%progbits
.global _start
_start:
    msr fpcr,xzr
    msr fpsr,xzr
    isb
    bl fks2_value
.global nu_return
nu_return:
    sub sp,sp,#32
    str d0,[sp]
    mrs x0,fpcr
    mrs x1,fpsr
    stp x0,x1,[sp,#8]
    mov x1,sp
    mov x0,#1
    mov x2,#24
    mov x8,#64
    svc #0
    cmp x0,#24
    cset x0,ne
    mov x8,#93
    svc #0
