/* Two 32-bit AND-immediate words with identical Arm effective rotation. */
.global _start
.text
_start:
  mov w0, #-1
  .inst 0x1200f000
  sub sp, sp, #16
  str w0, [sp]
  mov w0, #-1
  .inst 0x1202f000
  str w0, [sp, #4]
  mov x0, #1
  mov x1, sp
  mov x2, #8
  mov x8, #64
  svc #0
  mov x0, #0
  mov x8, #93
  svc #0
