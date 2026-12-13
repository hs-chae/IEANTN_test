"""Expose the upstream proof conversion before its SOME-only UI filter."""
import argparse
from pathlib import Path
from census import source_index

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
source_index(args.checkout)
source = (args.checkout / "arm/proofs/decode.ml").read_text()
start = source.index("let PURE_DECODE_CONV =")
stop = source.index("  let the_conv = WEAK_CBV_CONV decode_rw in", start)
converter = source[start:stop].replace("let PURE_DECODE_CONV =", "let ISA_RAW_CBV =", 1)
args.output.write_text("(* Upstream s2n-bignum: Apache-2.0 OR ISC OR MIT-0. *)\nopen Compute;;\n"
                       + converter + "  WEAK_CBV_CONV decode_rw;;\n")
