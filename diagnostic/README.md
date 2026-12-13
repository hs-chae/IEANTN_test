# Fresh single-step records

The 82 records in steps.tsv are the Cartesian product of the 41 producer instruction sites and two diagnostic register/flag assignments. Every record originates from one raw step in the frozen fresh Lean semantics. Values use unsigned decimal notation, with the low-address byte first. The eight probe bytes come from the destination state's memory at the source-state expression X4+(X0<<3). All uninitialized bytes were A5 hex. The source instruction alone occupied four overwritten bytes. Seed zero uses Xi=i+1 and NZCV=0, seed one uses Xi=2^64−1−i and NZCV=15. SP is 0x430000 and every initial SIMD register is zero. FPSR is an external constant zero in the diagnostic prescription. The frozen integer architecture State has no FPSR field, so no FPSR measurement is reported.

Both checked columns use a map granting every byte, with the engine's 48-bit physical-address bound. Seed zero's STR at site 34 stores at address 13 and fails when eight-byte alignment is enabled. Seed one's STR address is 2^64−13 and is both misaligned and outside that physical width. The raw semantics nevertheless computes the requested diagnostic outputs at both sites. All other checked paths succeed. Raw transition success and denial on these checked paths are separate observations.

```sh
lake env lean --run diagnostic/StepProbe.lean > diagnostic/steps.tsv
```

One foreground generation took 0.55 seconds. The table is diagnostic runtime output, outside the kernel proof. The fresh lane used no second-model answers to produce it.
