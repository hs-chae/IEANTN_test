# Interface for the compiler branch

PrimeCover uses the historical B_existing image from binary_lcm/image. The related binary-compiler manifest states that recompiling the recovered 824-byte primecover.c produced B_compiled bit-for-bit identical to this ELF. That is an identity of artifacts. The ISA execution proof quantifies over the callers specified in primecover.json and has no compiler-correctness premise. The historical x86 executable is a separate target.

The fresh proof entry point is FreshA64.Application.every_successful_return. Arguments are a state with Entry, a FlatMap and MappingOK. Its conclusion gives a returned state, a permission-checked terminating run, uniqueness across all successful fuels, and each of the 454 read64In words. The Returned record includes SP, preserved registers, all SIMD registers, exact write frame and preserved code. Incoming scratch, flags, other bytes and output contents are universal. The concrete ELF entry and least-privilege map have independent proofs.

ISAConsumer.execution_and_quantitative exposes the real covers with membership in the actual final buffer. ISAConsumer.quantitative_positive supplies a checked ELF caller for the standalone historical theorem. Its only analytic premise is Dusart2018.v1.proposition_5_4. The proof closure, rather than shared namespace or import lists, is audited in application/ISAConsumer/Audit.lean.

Both compiler and ISA branches refer to the same executable by digest. Source and machine proofs stay independently checkable. The compiler branch's fixed-output, genuine arithmetic and FP environment observations must be matched to the exact named ELF. Constant-folded and strict procedures have separate identities and FP flag outcomes.
