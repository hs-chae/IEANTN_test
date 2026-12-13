#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${TOOLCHAIN_BIN:=$(lean --print-prefix)/bin}"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
"$TOOLCHAIN_BIN/clang" --target=aarch64-none-elf -ffreestanding -nostdinc -Iinclude -O2 -fno-unroll-loops -fno-stack-protector -ffunction-sections -c primecover.c -o "$dir/primecover.o"
"$TOOLCHAIN_BIN/clang" --target=aarch64-none-elf -c entry.S -o "$dir/entry.o"
"$TOOLCHAIN_BIN/ld.lld" -m aarch64elf --gc-sections --build-id=none -z max-page-size=4096 -T image.ld "$dir/primecover.o" "$dir/entry.o" -o "$dir/primecover.elf"
out=${1:-primecover.elf}
cp "$dir/primecover.elf" "$out"
chmod +x "$out"
