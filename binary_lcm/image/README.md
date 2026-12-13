# PC-3273-D125 executable image

From this directory, run the following commands. Rebuilding uses the Clang and LLD shipped with the repository's Lean toolchain. On AArch64 Linux the verification driver invokes the ELF directly. On other hosts install a Linux AArch64 user-mode QEMU and place it on PATH or give its path with `--qemu`.

```sh
./build.sh /tmp/pc-3273.elf
python3 binding.py /tmp/pc-3273.elf --mutation-test
python3 verify.py --record /tmp/pc-3273-record.bin
```

The last command compares the producer, driver and reference record byte-for-byte with the baseline ZIP, rebuilds the complete ELF in a temporary directory, compares it with the shipped executable, checks the loaded image against the Lean module, compiles the byte/word equality theorem, executes the producer, and compares its complete output with the historical record. It also checks primality, strict adjacent inequalities, start, tail and capacity independently in Python. The measured run used QEMU 6.2 on x86-64.

To reproduce the emulator version used here on Linux x86-64 without a system-wide installation, run these commands in the image directory.

```sh
tmpdir=$(mktemp -d)
curl -fsSL 'https://archive.ubuntu.com/ubuntu/pool/universe/q/qemu/qemu-user-static_6.2%2bdfsg-2ubuntu6_amd64.deb' -o "$tmpdir/qemu.deb"
(cd "$tmpdir" && echo '95e89161615a06c4cc319eeec98ff0057510d775d05336e1ba7c2b86c320bb2a  qemu.deb' | sha256sum -c -)
dpkg-deb -x "$tmpdir/qemu.deb" "$tmpdir/root"
python3 verify.py --qemu "$tmpdir/root/usr/bin/qemu-aarch64-static" --record /tmp/pc-3273-record.bin
```

## Source and ABI

`primecover.c` is byte-identical to the historical producer in `Solutions/LCMSourcePV.v1/capsules/PRIMECOVER_SOURCE_FIRST_V5.zip` at IEANTN commit `9f108629f0039584250b5e5d781f5313bb3d0ea8`. That archive supplies the source at `primecover/source-only-v2/c/primecover.c`, the driver in the neighboring `drivers-ast/` directory, and the stored output under `primecover/full-source-namespace-final-v1/work/proof/`. The release working copy was `ivy/ieantn-lcm-source-pv-20261112`. Its older ELF is an x86-64 dynamically linked PIE. The current proof selects a fresh AArch64 build.

`include/stdint.h` supplies the compiler-defined 64-bit unsigned type and maximum required for the freestanding build. `entry.S` replaces the driver around the unchanged producer. `image.ld` fixes PC addresses and maps separate code and data regions. The C compilation uses function sections and the link discards unreferenced out-of-line copies of the inlined helpers.

The AAPCS64 routine takes `x0=3273`, `x1=89693`, `x2=125`, `x3=512` and `x4=0x420008` at PC `0x400000`. It uses registers x0–x4 and x8–x13, condition flags and x30. Its body has 41 instructions with no stack access, callees, relocated immediates or separately loaded constants. The store at `0x400088` writes one little-endian uint64 to `x4+8*x0`. The output buffer has 512 words. The final RET at `0x4000a0` returns the count in x0 to PC `0x410020`. The out-of-proof harness stores that count in the preceding eight bytes and emits count plus output in one Linux write. The harness exits zero for the matched write length and one for a failed or partial write. The historical stdio driver instead used exit 1 on a failed count write and 2 on failed data write.

The C routine searches downward from `((den+1)*a−1)/den`, excludes `a`, and tests each candidate by successive divisors starting at two, up to `d ≤ n/d`. The unsigned prechecks reject zero inputs, denominator wrap and multiplication overflow. A failed search, exhausted fuel or reaching the tail returns the current count. The fixed run emitted 454 primes (3299 through 90281), reaching the tail on its final prime. A separate single-instruction QEMU trace observed 656214 producer instructions, including 91432 visits to the divisor-test loop and 454 stores.

## Artifact binding

The proof's code image consists of all 164 bytes loaded at virtual address `0x400000`. The executable also contains 80 bytes of diagnostic harness at `0x410000` and a zero-filled 4104-byte writable segment at `0x420000`. The external `binding.py` checks executable format, target, entry, all three PT_LOAD mappings, sizes, permissions, lack of dynamic/relocation sections and complete byte correspondence to the published Lean data. The routine is a leaf and contains no independent read-only data. The driver compares the complete rebuilt ELF, including the harness, to the selected artifact. Altering the actual candidate-decrement instruction from SUB #1 to SUB #0 fails the binding check.

`PrimeCoverImage.lean` gives the byte list and proves in Lean that the corresponding instruction words expand to these little-endian bytes. `BinaryLCM.initial_fetch` checks fetching from this byte-initialized architectural memory at every instruction site. Subsequent store-frame theorems preserve those instruction fetches. The artifact reader, ELF/kernel loader, debugger/emulator, physical computer, and Linux I/O are external to this routine theorem. The proof targets the issued bytes, so its validity does not rely on correct C-to-machine translation for arbitrary programs.
