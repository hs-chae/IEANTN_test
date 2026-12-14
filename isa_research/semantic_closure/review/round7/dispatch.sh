#!/usr/bin/env bash
set -euo pipefail
: "${ASL_LEGACY:?Set to built historical ASLi checkout}"
test "$(git -C "$ASL_LEGACY" rev-parse HEAD)" = 5565e7c78abb72a317940aafdd18b6be845b6640
git -C "$ASL_LEGACY" diff --exit-code HEAD -- value.ml primops.ml
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
cp "$(dirname "$0")/dispatch.ml" "$work/"
cd "$work"
base="$ASL_LEGACY/_build"
modules=(asl_ast asl_parser asl_parser_pp visitor asl_visitor utils asl_utils primops tcheck value)
objects=()
for m in "${modules[@]}"; do objects+=("$base/$m.cmx"); done
ocamlfind ocamlopt -linkpkg -thread -package linenoise,zarith,z3,pprint -I "$base" "${objects[@]}" dispatch.ml -o dispatch
./dispatch
