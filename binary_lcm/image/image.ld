ENTRY(_start)
PHDRS {
  routine PT_LOAD FLAGS(5);
  harness PT_LOAD FLAGS(5);
  output PT_LOAD FLAGS(6);
}
SECTIONS {
  . = 0x400000;
  .producer : { *(.text.pc_cover) } :routine
  . = 0x410000;
  .harness : { *(.text.start) } :harness
  . = 0x420000;
  .output (NOLOAD) : { *(.bss.output) } :output
  /DISCARD/ : { *(.comment) *(.note*) *(.llvm_addrsig) }
}
ASSERT(pc_cover == 0x400000, "routine moved")
ASSERT(pc_return == 0x410020, "return address moved")
ASSERT(record == 0x420000, "buffer moved")
ASSERT(SIZEOF(.output) == 4104, "capacity mismatch")
