.section .probe,"ax",%progbits
.global _start
_start:
 mov x0,#16
 bl fftw_coefficient
 sub sp,sp,#160
 str x0,[sp,#144]
 mov x0,sp
 bl fftw_output
 mov x0,#1
 mov x1,sp
 mov x2,#136
 mov x8,#64
 svc #0
 mov x0,#0
 mov x8,#93
 svc #0
