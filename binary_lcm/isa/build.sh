#!/usr/bin/env bash
# Build the machine model and simulation on the same Lean as the mathematical consumer.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
project=$(cd "$here/.." && pwd)
mkdir -p "${1:-$project/.build}"
build=$(cd "${1:-$project/.build}" && pwd)
revision=72cffaefbd014bdc9dea1765251eb851cf02914a
toolchain=leanprover/lean4:v4.34.0-rc2
upstream=${UPSTREAM_DIR:-$build/code-verification}
if ! git -C "$upstream" rev-parse --git-dir >/dev/null 2>&1; then
    mkdir -p "$upstream"
    git -C "$upstream" init -q
    git -C "$upstream" fetch --quiet --depth 1 \
        https://github.com/google-deepmind/code-verification.git "$revision"
    git -C "$upstream" checkout --quiet --detach FETCH_HEAD
fi
upstream=$(cd "$upstream" && pwd)
test "$(git -C "$upstream" rev-parse HEAD)" = "$revision"
git -C "$upstream" diff --quiet "$revision" -- arm64-semantics
arm="$upstream/arm64-semantics"
(cd "$arm" && sha256sum -c "$here/UPSTREAM_SHA256SUMS")
(cd "$arm/Arm64" && lake "+$toolchain" build +Arm64.Trusted.ISA.Semantics:olean)
objects="$build/lean"
mkdir -p "$objects/ProofLib/BV" "$objects/BinaryLCM"
export LEAN_PATH="$objects:$arm/Arm64/.lake/build/lib/lean"
compile() {
    local dir=$1 file=$2
    (cd "$dir" && lean "+$toolchain" -j "${LEAN_JOBS:-8}" -o "$objects/${file%.lean}.olean" "$file")
}
compile "$arm" ProofLib/BV/Flags.lean
compile "$project/image" PrimeCoverImage.lean
compile "$project/machine" BinaryLCM/Fast.lean
compile "$here" UpstreamExample.lean
for m in Memory Stores Simulation Run ExitCases; do
    compile "$here" "BinaryLCM/$m.lean"
done
