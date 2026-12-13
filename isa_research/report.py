"""Render the mobile, standalone research brief using the committed native evidence."""

from html import escape
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def record(path):
    return json.loads((HERE / path).read_text())


def section(title, body):
    return f"<section><h2>{escape(title)}</h2>{body}</section>"


def para(body):
    return "<p>" + body + "</p>"


def table(head, rows):
    return (
        "<table><thead><tr>"
        + "".join("<th>" + escape(s) + "</th>" for s in head)
        + "</tr></thead><tbody>"
        + "".join(
            "<tr>" + "".join("<td>" + escape(str(c)) + "</td>" for c in row) + "</tr>"
            for row in rows
        )
        + "</tbody></table>"
    )


c = record("census/results/joint.json")
out = (
    "<header><p>IEANTN · AArch64 verification</p><h1>PrimeCover and the floating-point binaries</h1>"
    + para(
        "Independent Lean semantics, original DeepMind Lean and original AWS HOL Light. The historical integer proof and the fixed floating-point experiments use the binary bytes."
    )
    + "</header>"
)
out += section(
    "Proved",
    para(
        "<strong>PrimeCover returns 454 primes for every admitted caller.</strong> The routine has 41 static instruction sites. The fetched execution reaches the first return, preserves the caller frame and yields an ordered buffer from 3299 to 90281. Every real <i>x</i> with 3273 ≤ <i>x</i> &lt; 89693 has a returned prime strictly between <i>x</i> and <i>x</i> + <i>x</i>/125. A separate simulation transports the proof to the original DeepMind step relation."
    )
    + para(
        "Under Dusart’s Proposition 5.4, for every <i>n</i> ≥ 10,712,529 there is a positive <i>m</i> &lt; <i>L</i><sub>n</sub> with σ(<i>m</i>) &gt; (1 + 1/(10<i>n</i>)) σ(<i>L</i><sub>n</sub>), where <i>L</i><sub>n</sub> = lcm(1,…,<i>n</i>). The finite prime cover itself has no tail assumption."
    )
    + table(
        ["Floating-point image and boundary", "Checked result"],
        [
            [
                "Scalar FFTW ELF entry to first write syscall",
                "10,814 steps through two calls. All 136 bytes ready for write to fd 1.",
            ],
            [
                "Scalar FFTW procedure, concrete caller",
                "5,395 steps; 17/17 words, FPSR inexact",
            ],
            [
                "FFTW -O2 numerical body, after memset to final store",
                "4,959 steps; 17/17 words, FPSR inexact",
            ],
            [
                "Folded FFTW procedure",
                "26 steps. Fresh Lean and original HOL prove the 17 words and the frame. Original HOL accepts arbitrary LR.",
            ],
            [
                "Strict FKS2 ν procedure, concrete caller",
                "12,245 steps; D0 = 0x3ea54461706c938b, FPSR inexact",
            ],
            [
                "Folded FKS2 ν procedure",
                "3 steps; same D0. Original HOL also proves the loaded literal is returned.",
            ],
        ],
    )
    + para(
        "The fresh integer theorem’s proof-value audit covers 21,603 declarations and reaches the actual decoder, checked step, final memory words and mathematical consumer. Kernel audits found only standard Lean foundations."
    ),
)
union = c["both"] + c["dm_only"] + c["hol_only"]
out += section(
    "Original decoder domains",
    para(
        "All 2³² words were classified. DeepMind’s compiled original decoder was called 4,294,967,296 times. Original HOL supplied 207 guard-reduction theorems and 52,038 closed guard valuations. Two external counting implementations agreed per mask."
    )
    + table(
        ["Raw 32-bit word", "Count"],
        [
            (label, f"{c[key]:,}")
            for label, key in [
                ("Both accept", "both"),
                ("DeepMind only", "dm_only"),
                ("Original HOL only", "hol_only"),
                ("Both reject", "neither"),
            ]
        ],
    )
    + para(f"At least one decoder accepts {union:,} words. Both accept {100 * c['both'] / union:.2f}% of that union.")
    + para(
        "<strong>19,218,432 legal logical-immediate encodings are missing from DeepMind’s decoder.</strong> The 2019 Arm rule ignores unused high rotation bits. Original HOL accepts both <code>1200f000</code> and <code>1202f000</code> as the same AND, while DeepMind rejects the latter. QEMU independently returns <code>55555555</code> for both. This difference is outside PrimeCover."
    ),
)
out += section(
    "Tested",
    para(
        "Among 7,692 common test words, 1,295 decoded in both models. At two initial states per shared word, all 2,590 comparisons matched on PC, SP, X0–X30, the 32 SIMD registers, NZCV and the eight observed memory bytes. HOL Light re-executed the 412 windows initially obtained from an external parser and proved the same numbers. All 2,620 singleton outcomes now have original-kernel memory projections. Event histories and full symbolic updates were retained separately."
    )
    + para(
        "The separate workload test agreed on all 82 fresh/DeepMind projections with executable code and writable data mapped separately. Original HOL had 76 matching singleton outcomes and six empty outcomes across those same site/seed pairs. On the FP paths, original DeepMind reproduced all scalar FFTW and strict ν output words and the observed inexact flags. The original DeepMind model also executed both calls from ELF entry, with all 17 words and the inexact flag at the write boundary. A separate QEMU run of the scalar ELF matched all four milestones and emitted the actual 136 reference bytes."
    ),
)
out += section(
    "Assumed",
    para(
        "The integer proof quantifies over callers with the frozen loaded bytes, register inputs, stable executable code and a writable, readable aligned output buffer. The scalar FFTW process theorem starts with fixed projected registers and stack at SP 0x701110 and stops before Linux executes the syscall. Strict FP checks use the reached finite-normal/signed-zero, nearest-even fragment with traps disabled. The named Arm XML release and source maps are pinned. Physical hardware, the loader and full ASL0 language adequacy remain trust boundaries."
    ),
)
out += section(
    "Unsupported",
    para(
        "Original HOL necessarily stops after the first 15 PrimeCover instructions, at integer UDIV at PC <code>0x40003c</code>. Original HOL also reaches a missing scalar FFTW load after exactly 177 instructions at <code>0x40040c</code> and rejects strict ν’s second instruction. Its state has no FPCR/FPSR. Original DeepMind raises an unsupported vector-FMUL exception at <code>0x210b2c</code> in the separate vectorized FFTW body. These results concern the stated revisions and configurations."
    ),
)
out += section(
    "Unresolved",
    para(
        "The complete decoder-domain counts do not give universal execution equivalence. The two original models represent events, memory permissions, faults and some unpredictable outcomes differently. A global all-state relation and a proof-producing general HOL-to-Lean bridge remain open. Full IEEE/Arm FP language refinement and arbitrary-input FFTW correctness also remain open. The first open transition proof concerns shared loads/stores on aligned, permission-matched memory, including events. For floating point, the next formal obligation is to relate the reached nearest-even arithmetic to the normative Arm FP rules. The per-form CSV lists the other open cases."
    ),
)
out += (
    "<footer><h2>Audit and replay</h2>"
    + para(
        "Branch <code>binary-isa</code>. Integer architecture freeze <code>fb0e7dc3</code>, application freeze <code>1fb72b4f</code>, original-state transport <code>91b3be76</code>, scalar FFTW proof <code>e6b51edb</code>. The original historical machine and Arm-language baseline replay took 1,357.5 seconds. On this host the independent application and mathematical audit took 122.2 seconds and the full native DeepMind census took 138.5 seconds, including bitmap assembly, with 16 joined workers. The historical replay’s peak process RSS was 24,437,264 KiB. The original HOL domain, state and ν proof replay took 688.4 seconds; the separate folded FFTW proof took 171.5 seconds."
    )
    + para(
        "Research authors: fresh_isa_engine, fresh_isa_app, original_hol and the integration author. A separate reviewer replayed the scalar roots and checked the ELF binding and sampled projections. The reviewer then implemented the separately replayed process-entry extension on the frozen scalar proof. Three genuine mutations of carry, zero-divisor semantics and stored bytes failed the appropriate kernel checks. The 70-stage primary replay passed in 1,643.738 seconds after the predecessor rebuild. Separate clean processes verified the additions integrated during that run, including the 46 scalar-wrapper modules and the 177-step HOL obstruction. The compiler branch independently pinned the scalar ELF at <code>2f2e2b81</code>. The branch contains <code>isa_research/REPLAY.md</code>, <code>REPORT.md</code>, the proof and numerical evidence, and the per-form inventory."
    )
    + para(
        '<a href="https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics">Original DeepMind model</a> · <a href="https://github.com/awslabs/s2n-bignum/tree/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs">Original AWS HOL model</a> · <a href="https://developer.arm.com/-/media/developer/products/architecture/armv8-a-architecture/2019-12/A64_ISA_xml_v86A-2019-12.tar.gz">Pinned Arm release</a>'
    )
    + "</footer>"
)
css = """*{box-sizing:border-box}html{background:#f1f4f3;color:#172922;font:16px/1.55 system-ui,sans-serif}body{max-width:52rem;margin:0 auto;padding:1.5rem}header,section,footer{background:white;padding:1.25rem 1.6rem;margin:.85rem 0;border:1px solid #ccd9d1;border-radius:.55rem}header{background:#143b30;color:white}header p:first-child{font-size:.85rem;color:#bfdbce}h1{font-size:clamp(1.7rem,5vw,2.5rem);line-height:1.15}h1,h2,p{margin:0 0 .7rem}h2{font-size:1.22rem;color:#174f3d}p:last-child{margin-bottom:0}table{width:100%;border-collapse:collapse;font-size:.93rem;margin:.8rem 0}th,td{text-align:left;padding:.42rem .3rem;vertical-align:top;border-bottom:1px solid #dae4de}th{color:#29513f}code{font-family:ui-monospace,monospace;font-size:.9em;overflow-wrap:anywhere}a{color:#075343}footer{font-size:.89rem}@media(max-width:36rem){body{padding:.45rem}header,section,footer{padding:1rem}.wrap{word-break:break-word}}"""
(HERE / "REPORT.html").write_text(
    '<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Independent AArch64 verification · IEANTN</title><style>'
    + css
    + "</style></head><body>"
    + out
    + "</body></html>\n"
)
