#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${ASL_OUT:?Empty or existing output directory for the independent return lane}"
: "${ASL_LEGACY:?Historical ASLi source checkout and built native executable}"
: "${ASL_HERD:?Checkout containing the published EAC1 git object}"
: "${ASL_PREDECESSOR:?Verified baseline language objects}"
: "${ASL_MATH_ENV:?Math import environment}"
: "${ASL_SNAPSHOT:?Verified c61604ff ASL objects}"
: "${ASL_ARCHIVE:?Pinned 2019 A64 XML release}"
: "${ASL_OCAML_BIN:?Directory containing the pinned OCaml native compiler and ocamlfind}"
: "${ASL_OCAML_LIB:?OCaml switch libraries}"
: "${ASL_LINK_LIB:?GMP native link directory}"
: "${ASL_Z3_LIB:?Native Z3 runtime library directory}"
out=$(realpath -m "$ASL_OUT")
mkdir -p "$out/objects/EarlyReturn" "$out/native"
source "$ASL_MATH_ENV"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
export LEAN_PATH="$out/objects:$ASL_SNAPSHOT:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
export PATH="$ASL_OCAML_BIN:$PATH"
export OCAMLPATH="$ASL_OCAML_LIB"
export LIBRARY_PATH="$ASL_LINK_LIB"
export LD_LIBRARY_PATH="$ASL_Z3_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PYTHONDONTWRITEBYTECODE=1
python3 prepare.py "$ASL_LEGACY" "$ASL_HERD" "$out/objects/EarlyReturn/Input.lean"
(cd "$out/objects" && lean -s 65536 -o EarlyReturn/Input.olean EarlyReturn/Input.lean)
for mod in Language Behavior Graphs Consumer Offside Rebuild Machine Typing Dialects ACL; do
  lean -s 65536 -o "$out/objects/EarlyReturn/$mod.olean" "EarlyReturn/$mod.lean" >"$out/$mod.log"
done
python3 native.py "$ASL_LEGACY" "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$out/native" >"$out/native.json"
cmp "$out/native.json" evidence/native.json
python3 control.py "$ASL_LEGACY" >"$out/controls.json"
cmp "$out/controls.json" evidence/controls.json
python3 inventory.py "$ASL_ARCHIVE" "$out/native/return-parser" "$ASL_LEGACY/prelude.asl" "$out" >"$out/release.json"
cmp "$out/release.json" evidence/release.json
cmp "$out/sites.tsv" <(gzip -dc evidence/sites.tsv.gz)
python3 declarations.py "$ASL_ARCHIVE" "$out/native/return-parser" "$ASL_LEGACY/prelude.asl" "$out" >"$out/declarations.json"
cmp "$out/declarations.json" evidence/declarations.json
cmp "$out/declarations.tsv" <(gzip -dc evidence/declarations.tsv.gz)
python3 independent.py "$ASL_HERD" "$ASL_ARCHIVE" "$ASL_LEGACY" "$out" >"$out/independent.json"
cmp "$out/independent.json" evidence/independent.json
cmp "$out/independent.tsv" <(gzip -dc evidence/independent.tsv.gz)
python3 independent_control.py "$ASL_LEGACY" "$out" >"$out/independent_controls.json"
cmp "$out/independent_controls.json" evidence/independent_controls.json
python3 census.py "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$ASL_LEGACY/prelude.asl" "$out/native/return-parser" "$out" >"$out/joined.json"
cmp "$out/joined.json" evidence/joined.json
(cd "$out/objects" && lean -s 65536 -o EarlyReturn/Inventory.olean EarlyReturn/Inventory.lean)
for mod in Sites Traces Audit; do
  lean -s 65536 -o "$out/objects/EarlyReturn/$mod.olean" "EarlyReturn/$mod.lean" >"$out/$mod.log"
done
cat "$out/Audit.log" "$out/release.json"
