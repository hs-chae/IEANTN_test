# Historical ASLi rational round-down

The pinned ASLi implementation returns +2 for −3/2 and +1 for −1/2. Its round-down on every negative nonintegral finite rational equals the negative of the mathematical floor. Exact integers and nonnegative inputs agree with floor. The Arm 2019 RoundTowardsZero procedure calls RoundDown only in its nonnegative branch and RoundUp in its negative branch. The two round-up branches agree with ceiling throughout. The parsed division used by the PrimeCover executable therefore has the correct quotient even at the zero-divisor guard. This finding concerns the pinned interpreter. It does not diagnose hardware.

The source binding verifies Arm XML through the existing Multiply.round_source root and recovers the actual ASLi prelude, first named primitive dispatch, and OCaml bodies. Zarith 1.14 q.ml line 193 uses Z.div for Q.to_bigint. Its interface specifies truncation and excludes infinity and undefined. The finite-rational representation and the arithmetic contracts of Zarith remain the external library interface. The fixed-source SHA-256 of q.ml is a94e0ce9659bece3f4444634bc52d4d959249f16d657b356606e3e9095b5e7be.

A direct OCaml reproduction links the original compiled Primops module. From this directory, with ocamlfind, Zarith 1.14 and an ordinary built ASLi checkout at version 5565e7c78abb72a317940aafdd18b6be845b6640:

```sh
work=$(mktemp -d)
cp original.ml "$work/"
(cd "$work" && ocamlfind ocamlopt -package zarith -linkpkg -I "$ASL_LEGACY/_build" \
  "$ASL_LEGACY/_build/asl_ast.cmx" "$ASL_LEGACY/_build/primops.cmx" original.ml -o round && ./round)
```

[ASLi primitive bodies](https://github.com/ISANexus/asl-interpreter-arm/blob/5565e7c78abb72a317940aafdd18b6be845b6640/primops.ml#L89-L105) · [Zarith 1.14 finite rational conversion](https://github.com/ocaml/Zarith/blob/release-1.14/q.ml#L193).
