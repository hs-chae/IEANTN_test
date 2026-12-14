"""Reconstruct the native HOL and Lean endpoints from their original sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PINS = {"hol": "a4e3638841f84c246c7fd58f092f1f2734a0514d",
        "sb": "aa59eba476b9f08fd1f09b6db5ede656f2f48eb0",
        "dm": "72cffaefbd014bdc9dea1765251eb851cf02914a"}
BRIDGE_MODULES = ["Calculus", "Tokens", "Terms", "Logic", "Preservation", "DeepMind", "WordBus", "WideByteMap", "ShuffleLane",
                  "Coordinates", "Hints", "HintDomain", "Branches", "RegisterBranches", "BitPorts", "StatePorts", "Ripple", "HintSimulation", "FetchedMemory", "MemoryPermissions", "MemorySimulation", "FamilyDecode", "FamilyAction", "FamilySimulation", "Word32Bus", "RowAction", "RowSimulation", "BranchSimulation", "EventPorts", "Division", "ShiftBits", "ShiftAction", "ShiftSimulation", "CondFlags", "CondDecode", "CondAction", "CondSimulation", "SelectDecode", "SelectAction", "SelectSimulation", "TestBranchDecode", "TestBranchAction", "TestBranchSimulation", "MultiplyDecode", "MultiplyMath", "MultiplyAction", "MultiplySimulation", "MultiplySites", "PhysicalLanguage", "PhysicalTokens", "PhysicalTerms", "PhysicalTransfer", "PhysicalControls", "MultiplyFormulaTokens", "MultiplyFormulaTerms", "MultiplyFormulaTransfer", "MemoryFormulaTokens", "MemoryFormulaTerms", "MemoryFormulaTransfer",
                  "RegMemoryFormulaTokens", "RegMemoryFormulaTerms", "RegMemoryFormulaTransfer",
                  "RegMemoryComparison", "RegMemoryDispatch", "RegMemoryPath", "RegMemoryDataTrace",
                  "ImmMemoryFormulaTokens", "ImmMemoryFormulaTerms", "ImmMemoryDecode", "ImmMemoryAction",
                  "ImmMemoryFormulaTransfer", "ImmMemoryComparison", "NarrowMemoryFormulaTokens", "NarrowMemoryFormulaTerms",
                  "NarrowMemoryDecode", "NarrowMemoryAction", "NarrowMemoryTransfer", "NarrowMemoryComparison",
                  "MemoryOutsideTokens", "MemoryOutsideTerms", "MemoryOutsideDecode", "MemoryOutsideComparison",
                  "ImmediateMemoryPartition", "PrefetchTokens", "PrefetchTerms", "PrefetchDecode", "PrefetchComparison",
                  "PrefetchAddress", "LiteralMemoryTokens", "LiteralMemoryTerms", "LiteralMemoryDecode",
                  "LiteralMemoryComparison", "LiteralMemoryDataTrace", "WritebackTokens", "WritebackTerms",
                  "WritebackDecode", "WritebackAction", "WritebackTransfer", "WritebackComparison",
                  "NarrowWritebackTokens", "NarrowWritebackTerms", "NarrowWritebackDecode", "NarrowWritebackAction",
                  "NarrowWritebackTransfer", "NarrowWritebackComparison", "WritebackOutsideTokens", "WritebackOutsideTerms",
                  "WritebackOutsideDecode", "WritebackOutsideComparison", "WritebackPartition",
                  "UnscaledTokens", "UnscaledTerms", "UnscaledOutsideTokens", "UnscaledOutsideTerms",
                  "UnscaledDecode", "UnscaledAction", "UnscaledTransfer", "UnscaledComparison", "UnscaledEntries",
                  "NarrowRegisterTokens", "NarrowRegisterTerms", "RegisterOutsideTokens", "RegisterOutsideTerms",
                  "RegisterGridDecode", "RegisterGridAction", "NarrowRegisterTransfer", "RegisterGridPartition",
                  "RegisterGridComparison", "RegisterGridEntries", "MemoryReservedTokens", "MemoryReservedTerms",
                  "MemoryReservedDecode", "MemoryReservedComparison", "AddressingPartition", "AddressingComparison",
                  "AddressingOutside", "AddressingCounts", "StructureDecode", "StructureAction", "StructureOutsideTokens",
                  "StructureOutsideTerms", "StructureOutsideComparison", "StructureOutsideCounts", "StructureOneTokens", "StructureOneTerms", "StructureGraph",
                  "StructureOneTransfer", "StructureOneAction", "StructureOneComparison", "StructureManyTokens", "StructureManyTerms", "StructureManyLayout",
                  "StructureManyTransfer", "StructureManyAction", "StructureManyComparison", "InterleavedTokens", "InterleavedTerms", "InterleavedLayout",
                  "InterleavedStore", "InterleavedAction", "InterleavedProjection", "InterleavedFetched", "InterleavedTransfer", "InterleavedComparison", "StructurePartition"]
HOL_FILES = ["Native.ml", "Cell.ml", "Bus.ml", "Coordinates.ml", "Hints.ml", "HintDomain.ml", "Branches.ml", "RegisterBranches.ml", "BitPorts.ml", "StatePorts.ml", "Ripple.ml", "FetchedMemory.ml", "FamilyMemory.ml", "Word32Memory.ml", "BranchSimulation.ml", "EventPorts.ml", "Division.ml", "VariableShift.ml", "CondFlags.ml", "CondCompare.ml", "Select.ml", "ConditionalBranches.ml", "Multiply.ml", "MultiplySites.ml", "StructureShuffle.ml", "PhysicalFormula.ml", "RegMemoryPath.ml", "ImmMemory.ml", "NarrowMemory.ml", "MemoryOutside.ml", "Prefetch.ml", "LiteralMemory.ml", "WritebackPorts.ml", "WritebackMemory.ml", "NarrowWriteback.ml", "WritebackOutside.ml", "Unscaled.ml", "UnscaledOutside.ml", "NarrowRegister.ml", "RegisterOutside.ml", "MemoryReserved.ml", "StructureOutside.ml", "StructureOne.ml", "StructureMany.ml", "InterleavedMemory.ml", "Export.ml"]


def check_revision(path, pin):
    rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if rev != pin:
        raise ValueError(f"incorrect revision in {path}")
    subprocess.run(["git", "-C", path, "diff", "--quiet", pin, "--"], check=True)


def build_lean(dm, out):
    src = dm / "arm64-semantics"
    target = out / "lean"
    target.mkdir()
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.34.0-rc2", LEAN_PATH=str(target))
    os_env = dict(env)
    os_env.pop("LEAN_SYSROOT", None)
    built = set()
    logpath = out / "lean.log"
    with logpath.open("w") as log:
        def build(module):
            if module in built:
                return
            path = Path(*module.split("."))
            root = src if module.startswith(("Arm64.", "ProofLib.")) else HERE
            file = root / path.with_suffix(".lean")
            for dep in re.findall(r"^(?:(?:public|private|meta) )*import ([a-zA-Z0-9_.]+)",
                                  file.read_text(), re.M):
                if dep.startswith("Arm64.") or dep in {"ProofLib.BV.Flags", "ProofLib.BV.Norm", "ProofLib.Pure.Align"} or dep in BRIDGE_MODULES:
                    build(dep)
                elif not (dep.startswith("Init") or dep.startswith("Std") or dep.startswith("Lean")):
                    raise ValueError(f"unresolved import {dep} in {file}")
            print(f"compile {module}", file=log, flush=True)
            dest = target / path.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-R", root, "-o", dest, file], env=os_env, check=True,
                           stdout=log, stderr=subprocess.STDOUT)
            built.add(module)
        for mod in BRIDGE_MODULES:
            build(mod)
        subprocess.run(["leanchecker", "-v", *BRIDGE_MODULES], cwd=target, env=os_env, check=True,
                       stdout=log, stderr=subprocess.STDOUT)
    output = logpath.read_text()
    for axs in re.findall(r"depends on axioms:\s*\[([^]]*)\]", output):
        if set(a.strip() for a in axs.split(",")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unauthorized proof dependency: {axs}")
    return sorted(built)


def build_hol(sb, hol, out):
    original_proofs = HERE.parents[1] / "hol"
    prepared = out / "cbv.ml"
    subprocess.run([sys.executable, original_proofs / "prepare_gate.py", sb, prepared], check=True)
    helpers = [prepared] + [original_proofs / f for f in (
        "gate.ml", "families.ml", "add_immediate.ml", "raw_branches.ml")]
    helper_load = "\n".join(f"loadt {json.dumps(str(f))};;" for f in helpers)
    load = "\n".join(f"loadt {json.dumps(str(HERE / f))};;" for f in HOL_FILES)
    fp_tokens = HERE.parent / "OriginalClosure/FloatingTokens.lean"
    fp_mask_mutation = out / "changed-floating-scalar-mask.lean"
    fp_source = fp_tokens.read_text()
    scalar_mask = '"N","4280351744"'
    if scalar_mask not in fp_source:
        raise ValueError("missing native scalar floating opcode mask")
    fp_mask_mutation.write_text(fp_source.replace(scalar_mask, '"N","4280351745"', 1))
    vector_tokens = HERE.parent / "OriginalClosure/VectorGapTokens.lean"
    vector_bad = out / "changed-three-same-fp-mask.lean"
    vector_mask = '"N","2669724672"'
    vector_source = vector_tokens.read_text()
    if vector_source.count(vector_mask) != 1:
        raise ValueError("unexpected original three-same vector mask")
    vector_bad.write_text(vector_source.replace(vector_mask, '"N","2669724673"', 1))
    division_tokens = HERE.parent / "LCMClosure/DivisionTokens.lean"
    division_bad = out / "changed-udiv-outcome.lean"
    original_division = division_tokens.read_text()
    if original_division.count('"N","0","N","1"]') != 1:
        raise ValueError("unexpected UDIV impossibility formula")
    division_bad.write_text(original_division.replace('"N","0","N","1"]', '"N","0","N","0"]'))
    physical_tokens = HERE / "PhysicalTokens.lean"
    bad_tokens = out / "mutated-physical-tokens.lean"
    literal = physical_tokens.read_text()
    if literal.count('"ISUB"') != 1:
        raise ValueError("expected one physical MSUB operation")
    bad_tokens.write_text(literal.replace('"ISUB"', '"IADD"'))
    reg_tokens = HERE / "RegMemoryFormulaTokens.lean"
    reg_mutation = out / "mutated-memory-event.lean"
    reg_literals = reg_tokens.read_text()
    if reg_literals.count('"STORE"') != 4:
        raise ValueError("expected four symbolic store roots")
    reg_mutation.write_text(reg_literals.replace('"STORE"', '"LOAD"', 1))
    wb_tokens = HERE / "WritebackTokens.lean"
    wb_mutation = out / "changed-writeback-alias.lean"
    wb_literal = wb_tokens.read_text()
    reg31 = '"E","W5","V","2","A","C","WORD5","N","31","A","X"'
    if wb_literal.count(reg31) != 8:
        raise ValueError("wrong count of native writeback alias guards")
    wb_mutation.write_text(wb_literal.replace(reg31, reg31.replace('"31"', '"30"'), 1))
    narrow_wb = HERE / "NarrowWritebackTokens.lean"
    narrow_mutation = out / "changed-narrow-sign-extension.lean"
    narrow_lit = narrow_wb.read_text()
    if narrow_lit.count('"SX8D"') != 2:
        raise ValueError("wrong number of signed-byte writeback-to-W roots")
    narrow_mutation.write_text(narrow_lit.replace('"SX8D"', '"ZX8D"', 1))
    unscaled = HERE / "UnscaledTokens.lean"
    address_mutation = out / "changed-unscaled-base.lean"
    address_token = '"GPRS","V","1","V","4","A","C","SX9","V","3"'
    unscaled_lit = unscaled.read_text()
    if unscaled_lit.count(address_token) != 16:
        raise ValueError("wrong number of original unscaled narrow effective addresses")
    address_mutation.write_text(unscaled_lit.replace(address_token, address_token.replace('"4"','"2"'), 1))
    narrow_reg = HERE / "NarrowRegisterTokens.lean"
    index_mutation = out / "changed-sign-extended-index.lean"
    grid_lit = narrow_reg.read_text()
    if grid_lit.count('"SX32W"') != 32:
        raise ValueError("wrong number of original SXTW index occurrences")
    index_mutation.write_text(grid_lit.replace('"SX32W"', '"WIDEN"', 1))
    vector_tokens = HERE / "StructureOneTokens.lean"
    vec_literal = vector_tokens.read_text()
    lane_operand = '"LOW64V","A","A","C","VECS","V","1","V","2"'
    if vec_literal.count(lane_operand) != 2:
        raise ValueError("expected both vector D store operand selectors")
    changed_vector = out / "changed-vector-store-operand.lean"
    changed_vector.write_text(vec_literal.replace(lane_operand, lane_operand[:-2]+'5"', 1))
    many_tokens = HERE / "StructureManyTokens.lean"
    fourth_register = '"ADD5","V","2","A","C","WORD5","N","3"'
    many_literal = many_tokens.read_text()
    if many_literal.count(fourth_register) != 8:
        raise ValueError("expected eight fourth vector-register selectors")
    changed_register = out / "changed-fourth-vector.lean"
    changed_register.write_text(many_literal.replace(fourth_register, fourth_register[:-2]+'2"', 1))
    interleaved = HERE / "InterleavedTokens.lean"
    literal = interleaved.read_text()
    first_lane = '"N","8","N","0","N","0"'
    if literal.count(first_lane) != 12:
        raise ValueError("expected the original first byte-lane selectors")
    changed_lane = out / "changed-interleaved-lane.lean"
    changed_lane.write_text(literal.replace(first_lane, first_lane[:-2]+'8"', 1))
    script = f"""
use_file_raise_failure := true;;
verbose := false;;
loadt "arm/proofs/base.ml";;
{helper_load}
{load}
loadt {json.dumps(str(HERE.parent / "OriginalClosure/Logical.ml"))};;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/HintOutside.ml"))};;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/FFTMask.ml"))};;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/FFTBranch.ml"))};;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/RegisterComplement.ml"))};;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/Return.ml"))};;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/FloatingSupport.ml"))};;
let () =
  let checked = closure_physical_check_roots closure_fp_absent_roots {json.dumps(str(fp_tokens))} in
  if List.length checked <> 10 then failwith "missing original floating support root";
  let refused = try ignore(closure_physical_check_roots closure_fp_absent_roots {json.dumps(str(fp_mask_mutation))}); false
                with Failure _ -> true in
  if not refused then failwith "changed floating opcode mask accepted";
  closure_physical_write_roots closure_fp_absent_roots {json.dumps(str(out / "floating-absence.cert"))};;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/VectorGapFamily.ml"))};;
let () =
  let checked = closure_physical_check_roots closure_vector_gap_roots {json.dumps(str(vector_tokens))} in
  if List.length checked <> 1 then failwith "missing native three-same vector root";
  let refused = try ignore(closure_physical_check_roots closure_vector_gap_roots {json.dumps(str(vector_bad))}); false
                with Failure _ -> true in
  if not refused then failwith "changed three-same vector mask accepted";
  closure_physical_write_roots closure_vector_gap_roots {json.dumps(str(out / "vector-gap.cert"))};;
loadt {json.dumps(str(HERE.parent / "LCMClosure/PhysicalDivision.ml"))};;
let division_typed = closure_physical_check_roots closure_udiv_physical_roots {json.dumps(str(division_tokens))};;
let () = if List.length division_typed <> 1 then failwith "missing typed UDIV";;
closure_physical_write_roots closure_udiv_physical_roots {json.dumps(str(out / "udiv-formula.cert"))};;
let () = let rejected = try ignore(closure_physical_check_roots closure_udiv_physical_roots {json.dumps(str(division_bad))}); false
                        with Failure _ -> true in
  if not rejected then failwith "original kernel accepted a successor for unsupported UDIV";;
loadt {json.dumps(str(HERE.parent / "OriginalClosure/MultiplyOutside.ml"))};;
let () =
  logical_check_endpoints ();
  let write_results file ths =
    let ch = open_out file in
    List.iter (fun th -> if hyp th <> [] then failwith "open native result";
      output_string ch (string_of_term(concl th)^"\\n")) ths;
    close_out ch in
  write_results {json.dumps(str(out / "native-memory-row.txt"))}
    [CLOSURE_FAMILY_STR0_TOTAL; CLOSURE_FAMILY_STR3_TOTAL; CLOSURE_FAMILY_LDR0_TOTAL; CLOSURE_FAMILY_LDR3_TOTAL;
     CLOSURE_FAMILY_WSTR0_TOTAL; CLOSURE_FAMILY_WSTR2_TOTAL; CLOSURE_FAMILY_WLDR0_TOTAL; CLOSURE_FAMILY_WLDR2_TOTAL];
  write_results {json.dumps(str(out / "native-branch-row.txt"))} [CLOSURE_B_TOTAL; CLOSURE_BL_TOTAL];
  write_results {json.dumps(str(out / "native-bcond.txt"))} [CLOSURE_BCOND_TOTAL];
  write_results {json.dumps(str(out / "native-comparebranch.txt"))} [CLOSURE_WCBZ_TOTAL; CLOSURE_WCBNZ_TOTAL; CLOSURE_XCBZ_TOTAL; CLOSURE_XCBNZ_TOTAL];
  write_results {json.dumps(str(out / "native-testbranch.txt"))} [CLOSURE_WTBZ_TOTAL; CLOSURE_WTBNZ_TOTAL; CLOSURE_XTBZ_TOTAL; CLOSURE_XTBNZ_TOTAL];
  write_results {json.dumps(str(out / "native-multiply-actions.txt"))} (Array.to_list closure_multiply_decodes);
  write_results {json.dumps(str(out / "native-multiply-outside.txt"))} [CLOSURE_MUL_OUTSIDE_NONE; CLOSURE_MUL_OUTSIDE_TOTAL];
  write_results {json.dumps(str(out / "native-macc.txt"))} [CLOSURE_WMADD_TOTAL; CLOSURE_WMSUB_TOTAL; CLOSURE_XMADD_TOTAL; CLOSURE_XMSUB_TOTAL];
  write_results {json.dumps(str(out / "native-umaccl.txt"))} [CLOSURE_UMADDL_TOTAL; CLOSURE_UMSUBL_TOTAL];
  write_results {json.dumps(str(out / "native-umulh.txt"))} [CLOSURE_UMULH_TOTAL];
  write_results {json.dumps(str(out / "native-smulh.txt"))} [CLOSURE_SMULH_TOTAL];
  write_results {json.dumps(str(out / "native-select-row.txt"))}
    [CLOSURE_WCSEL_TOTAL; CLOSURE_WCSINC_TOTAL; CLOSURE_WCSINV_TOTAL; CLOSURE_WCSNEG_TOTAL;
     CLOSURE_XCSEL_TOTAL; CLOSURE_XCSINC_TOTAL; CLOSURE_XCSINV_TOTAL; CLOSURE_XCSNEG_TOTAL];
  write_results {json.dumps(str(out / "native-conditional-reg.txt"))} [CLOSURE_WCCMN_REG; CLOSURE_WCCMP_REG; CLOSURE_XCCMN_REG; CLOSURE_XCCMP_REG];
  write_results {json.dumps(str(out / "native-conditional-imm.txt"))} [CLOSURE_WCCMN_IMM; CLOSURE_WCCMP_IMM; CLOSURE_XCCMN_IMM; CLOSURE_XCCMP_IMM];
  write_results {json.dumps(str(out / "native-division-row.txt"))} [CLOSURE_DP_OUTSIDE_NONE; CLOSURE_DIV_PHYSICAL_STUCK; CLOSURE_DP_OUTSIDE_TOTAL];
  write_results {json.dumps(str(out / "native-shift-row.txt"))}
    [CLOSURE_WLSLV_TOTAL; CLOSURE_WLSRV_TOTAL; CLOSURE_WASRV_TOTAL; CLOSURE_WRORV_TOTAL;
     CLOSURE_XLSLV_TOTAL; CLOSURE_XLSRV_TOTAL; CLOSURE_XASRV_TOTAL; CLOSURE_XRORV_TOTAL];
  write_results {json.dumps(str(out / "native-return.txt"))} [ISA_RET_FRAME];
  write_results {json.dumps(str(out / "native-dispatch.txt"))} [CLOSURE_HINT_CERTIFICATE; CLOSURE_NOP_TOTAL; CLOSURE_BTI_TOTAL; CLOSURE_REG_UNSUPPORTED; CLOSURE_REG_ABSENT];
  write_results {json.dumps(str(out / "native-fftbranch.txt"))} [FFT_CMP_FULL; FFT_CMP_SIGNED; FFT_TWO_FINITE; FFT_BLE_OUTCOME];
  write_results {json.dumps(str(out / "native-fftmask.txt"))} [FFT_MASK_RAW; FFT_MASK_STEP; FFT_MASK_FINITE];
  write_results {json.dumps(str(out / "native-logical.txt"))} (LOGICAL_RAW_ALIASES @ [LOGICAL_MASK_POSITION]);
  write_results {json.dumps(str(out / "native-hints.txt"))} [CLOSURE_HINT_DOMAIN; CLOSURE_HINT_STEP; CLOSURE_HINT_OUTSIDE_ALL];;
let physical_proofs = closure_physical_check {json.dumps(str(physical_tokens))};;
let () = if List.length physical_proofs <> 3 then failwith "incomplete physical proof set";;
closure_physical_write {json.dumps(str(out / "physical.cert"))};;
let multiply_proofs = closure_physical_check_roots closure_multiply_formula_roots {json.dumps(str(HERE / "MultiplyFormulaTokens.lean"))};;
let () = if List.length multiply_proofs <> 8 then failwith "incomplete multiply-family proof set";;
closure_physical_write_roots closure_multiply_formula_roots {json.dumps(str(out / "multiply-formulas.cert"))};;
let memory_proofs = closure_physical_check_roots closure_memory_formula_roots {json.dumps(str(HERE / "MemoryFormulaTokens.lean"))};;
let () = if List.length memory_proofs <> 2 || hyp CLOSURE_PHYSICAL_FIXED_REGISTERS <> [] then failwith "incomplete memory-site proof set";;
closure_physical_write_roots closure_memory_formula_roots {json.dumps(str(out / "memory-formulas.cert"))};;
let reg_memory_proofs = closure_physical_check_roots closure_memory_family_formula_roots {json.dumps(str(reg_tokens))};;
let () = if List.length reg_memory_proofs <> 8 || hyp CLOSURE_PHYSICAL_GUARDED <> [] then failwith "incomplete register-offset proof set";;
closure_physical_write_roots closure_memory_family_formula_roots {json.dumps(str(out / "reg-memory-formulas.cert"))};;
let imm_memory_proofs = closure_physical_check_roots closure_imm_roots {json.dumps(str(HERE / "ImmMemoryFormulaTokens.lean"))};;
let () = if List.length imm_memory_proofs <> 4 then failwith "incomplete immediate memory row";;
closure_physical_write_roots closure_imm_roots {json.dumps(str(out / "imm-memory-formulas.cert"))};;
let narrow_memory_proofs = closure_physical_check_roots closure_narrow_roots {json.dumps(str(HERE / "NarrowMemoryFormulaTokens.lean"))};;
let () = if List.length narrow_memory_proofs <> 8 then failwith "incomplete narrow memory roots";;
closure_physical_write_roots closure_narrow_roots {json.dumps(str(out / "narrow-memory-formulas.cert"))};;
let outside_memory_proofs = closure_physical_check_roots closure_memory_outside_roots {json.dumps(str(HERE / "MemoryOutsideTokens.lean"))};;
let () = if List.length outside_memory_proofs <> 1 || hyp CLOSURE_MEMORY_OUTSIDE_NONE <> [] then failwith "incomplete outside memory root";;
closure_physical_write_roots closure_memory_outside_roots {json.dumps(str(out / "outside-memory-formulas.cert"))};;
let prefetch_proofs = closure_physical_check_roots closure_prefetch_roots {json.dumps(str(HERE / "PrefetchTokens.lean"))};;
let () = if List.length prefetch_proofs <> 2 || hyp CLOSURE_PRFUM_NONE <> [] || hyp CLOSURE_PRFM_REG_NONE <> [] then failwith "missing prefetch root";;
closure_physical_write_roots closure_prefetch_roots {json.dumps(str(out / "prefetch-formulas.cert"))};;
let literal_memory_proofs = closure_physical_check_roots closure_literal_roots {json.dumps(str(HERE / "LiteralMemoryTokens.lean"))};;
let () = if List.length literal_memory_proofs <> 1 || hyp CLOSURE_LITERAL_MEMORY_NONE <> [] then failwith "missing literal memory root";;
closure_physical_write_roots closure_literal_roots {json.dumps(str(out / "literal-memory-formulas.cert"))};;
let wb_proofs = closure_physical_check_roots closure_wb_roots {json.dumps(str(wb_tokens))};;
let () = if List.length wb_proofs <> 8 || hyp CLOSURE_WB_XORTH <> [] || hyp CLOSURE_WB_WORTH <> [] then failwith "incomplete writeback roots";;
closure_physical_write_roots closure_wb_roots {json.dumps(str(out / "writeback-formulas.cert"))};;
let narrow_wb_proofs = closure_physical_check_roots closure_nwb_roots {json.dumps(str(narrow_wb))};;
let () = if List.length narrow_wb_proofs <> 16 then failwith "incomplete byte and halfword writeback roots";;
closure_physical_write_roots closure_nwb_roots {json.dumps(str(out / "narrow-writeback-formulas.cert"))};;
let outside_wb_proofs = closure_physical_check_roots closure_wb_outside_roots {json.dumps(str(HERE / "WritebackOutsideTokens.lean"))};;
let () = if List.length outside_wb_proofs <> 1 || hyp CLOSURE_WB_OUTSIDE_NONE <> [] then failwith "missing raw signed W/X complement";;
closure_physical_write_roots closure_wb_outside_roots {json.dumps(str(out / "writeback-outside-formulas.cert"))};;
let structure_one = closure_physical_check_roots closure_struct_one_roots {json.dumps(str(vector_tokens))};;
let () = if List.length structure_one <> 8 || List.length closure_structure_mem_ports <> 2 then failwith "incomplete SIMD single-register transfers";;
let () = List.iter (fun (_, (rd,wr)) -> if hyp rd <> [] || hyp wr <> [] then failwith "open SIMD memory width port") closure_structure_mem_ports;;
closure_physical_write_roots closure_struct_one_roots {json.dumps(str(out / "structure-one-formulas.cert"))};;
let () =
  let rejected = try ignore(closure_physical_check_roots closure_struct_one_roots {json.dumps(str(changed_vector))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted Rn instead of Rt as the vector store source";;
let structure_many = closure_physical_check_roots closure_struct_many_roots {json.dumps(str(many_tokens))};;
let () = if List.length structure_many <> 20 then failwith "incomplete multiple-register contiguous structures";;
closure_physical_write_roots closure_struct_many_roots {json.dumps(str(out / "structure-many-formulas.cert"))};;
let () =
  let rejected = try ignore(closure_physical_check_roots closure_struct_many_roots {json.dumps(str(changed_register))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted a repeated vector register in the four-register transfer";;
let interleaved_native = closure_ilv_roots ();;
let interleaved = closure_physical_check_roots interleaved_native {json.dumps(str(interleaved))};;
let () = if List.length interleaved <> 48 then failwith "incomplete interleaved SIMD transfers";;
closure_physical_write_roots interleaved_native {json.dumps(str(out / "interleaved-formulas.cert"))};;
let () =
  let rejected = try ignore(closure_physical_check_roots interleaved_native {json.dumps(str(changed_lane))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted a misplaced interleaved byte";;
let structure_reserved = closure_physical_check_roots closure_structure_outside_roots {json.dumps(str(HERE / "StructureOutsideTokens.lean"))};;
let () = if List.length structure_reserved <> 12 then failwith "incomplete SIMD multiple structure complement";;
closure_physical_write_roots closure_structure_outside_roots {json.dumps(str(out / "structure-outside-formulas.cert"))};;
let addressing_reserved = closure_physical_check_roots closure_memory_reserved_roots {json.dumps(str(HERE / "MemoryReservedTokens.lean"))};;
let () = if List.length addressing_reserved <> 2 then failwith "incomplete native addressing complement";;
closure_physical_write_roots closure_memory_reserved_roots {json.dumps(str(out / "memory-reserved-formulas.cert"))};;
let grid_narrow = closure_physical_check_roots closure_nr_roots {json.dumps(str(narrow_reg))};;
let grid_outside = closure_physical_check_roots closure_register_negatives {json.dumps(str(HERE / "RegisterOutsideTokens.lean"))};;
let () = if List.length grid_narrow <> 46 || List.length grid_outside <> 5 then failwith "incomplete register offset grid";;
closure_physical_write_roots closure_nr_roots {json.dumps(str(out / "narrow-register-formulas.cert"))};;
closure_physical_write_roots closure_register_negatives {json.dumps(str(out / "register-outside-formulas.cert"))};;
let () =
  let rejected = try ignore(closure_physical_check_roots closure_nr_roots {json.dumps(str(index_mutation))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted unsigned extension in place of SXTW";;
let unscaled_proofs = closure_physical_check_roots closure_unscaled_roots {json.dumps(str(unscaled))};;
let () = if List.length unscaled_proofs <> 12 then failwith "incomplete original unscaled roots";;
closure_physical_write_roots closure_unscaled_roots {json.dumps(str(out / "unscaled-formulas.cert"))};;
let unsupported_unscaled_proofs = closure_physical_check_roots closure_unscaled_outside_roots {json.dumps(str(HERE / "UnscaledOutsideTokens.lean"))};;
let () = if List.length unsupported_unscaled_proofs <> 1 || hyp CLOSURE_UNSCALED_OUTSIDE_NONE <> [] then failwith "missing unscaled complement";;
closure_physical_write_roots closure_unscaled_outside_roots {json.dumps(str(out / "unscaled-outside-formulas.cert"))};;
let () =
  let rejected = try ignore(closure_physical_check_roots closure_unscaled_roots {json.dumps(str(address_mutation))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted Rt for Rn in the unscaled store address";;
let () =
  let rejected = try ignore(closure_physical_check_roots closure_nwb_roots {json.dumps(str(narrow_mutation))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted zero-extension for a signed-byte W load";;
let () =
  let rejected = try ignore(closure_physical_check_roots closure_wb_roots {json.dumps(str(wb_mutation))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted an altered base/destination alias guard";;
let () =
  let rejected = try ignore(closure_physical_check_roots closure_memory_family_formula_roots {json.dumps(str(reg_mutation))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted a load event for a register-offset store";;
let () =
  let rejected = try ignore(closure_physical_check {json.dumps(str(bad_tokens))}); false
                 with Failure msg when msg="EQ_MP" -> true in
  if not rejected then failwith "HOL accepted mutation of a native integer instruction";;
let proofs = closure_check_lean_tokens {json.dumps(str(HERE / "Tokens.lean"))};;
closure_write {json.dumps(str(out / "terms.cert"))};;
let () =
  if List.length proofs <> 11 then exit 1;
  List.iter (fun th -> if hyp th <> [] then failwith "open native result")
    [CLOSURE_LDR_ALL; CLOSURE_STR_ALL; CLOSURE_STORE_BYTE; CLOSURE_READ_VALUE;
     CLOSURE_DECODED_STEP; CLOSURE_ELEMENT_IFF; CLOSURE_STORE64_BUS; CLOSURE_LOAD64_BUS;
     CLOSURE_PORT_COORDINATES; CLOSURE_NOP_RAW_STEP; CLOSURE_BTI_RAW_STEP;
     CLOSURE_HINT_DOMAIN; CLOSURE_HINT_STEP; CLOSURE_B_RAW; CLOSURE_BL_RAW;
     CLOSURE_B_FULL; CLOSURE_BL_FULL; CLOSURE_B_OUTCOME; CLOSURE_BL_OUTCOME;
     CLOSURE_FETCH_MISALIGNED; CLOSURE_BRANCH_OFFSET_SIGNED;
     CLOSURE_RET_RAW; CLOSURE_RET_FULL; CLOSURE_RET_OUTCOME;
     CLOSURE_REG_UNSUPPORTED; CLOSURE_REG_NO_STEP;
     CLOSURE_BITS8_INJ; CLOSURE_BITS8_ONTO; CLOSURE_BITS64_INJ; CLOSURE_BITS64_ONTO;
     CLOSURE_ARM_IMAGE; CLOSURE_ARM_EQUAL; CLOSURE_ARM_READS; CLOSURE_HINT_FIELDS;
     CLOSURE_ADD_DIGITS; CLOSURE_SUM_TOTAL; CLOSURE_HINT_GRAPH; CLOSURE_HINT_CERTIFICATE;
     CLOSURE_BIT_COORDINATE; CLOSURE_NORMALIZED_FRAME; CLOSURE_NOP_TOTAL; CLOSURE_BTI_TOTAL;
     CLOSURE_SITE_STR_GRAPH; CLOSURE_SITE_LDR_GRAPH;
     CLOSURE_SITE_STR_BYTES; CLOSURE_SITE_LDR_BYTES; CLOSURE_SCALE3;
     CLOSURE_SITE_STR_CERTIFICATE; CLOSURE_SITE_LDR_CERTIFICATE;
     CLOSURE_SITE_STR_TOTAL; CLOSURE_SITE_LDR_TOTAL; CLOSURE_FAMILY_STR0_CERT;
     CLOSURE_FAMILY_STR3_CERT; CLOSURE_FAMILY_LDR0_CERT; CLOSURE_FAMILY_LDR3_CERT;
     CLOSURE_FETCH32_BYTES; CLOSURE_FAMILY_STR0_TOTAL; CLOSURE_FAMILY_STR3_TOTAL;
     CLOSURE_FAMILY_LDR0_TOTAL; CLOSURE_FAMILY_LDR3_TOTAL;
     CLOSURE_STORE32_BUS; CLOSURE_LOAD32_BUS; CLOSURE_SCALE2; CLOSURE_PORT4_COORDINATES;
     CLOSURE_FAMILY_WSTR0_TOTAL; CLOSURE_FAMILY_WSTR2_TOTAL;
     CLOSURE_FAMILY_WLDR0_TOTAL; CLOSURE_FAMILY_WLDR2_TOTAL; CLOSURE_B_TOTAL; CLOSURE_BL_TOTAL;
     CLOSURE_EVENT_LIST_ISO; CLOSURE_EVENT_LIST_PORTS; ISA_UDIV_NONE; ISA_SDIV_NONE;
     CLOSURE_DIV_PHYSICAL_STUCK; CLOSURE_DP_OUTSIDE_NONE; CLOSURE_DP_OUTSIDE_TOTAL;
     CLOSURE_LSL_BITS; CLOSURE_LSR_BITS; CLOSURE_ASR_BITS; CLOSURE_ROR_BITS;
     CLOSURE_WLSLV_TOTAL; CLOSURE_WLSRV_TOTAL; CLOSURE_WASRV_TOTAL; CLOSURE_WRORV_TOTAL;
     CLOSURE_XLSLV_TOTAL; CLOSURE_XLSRV_TOTAL; CLOSURE_XASRV_TOTAL; CLOSURE_XRORV_TOTAL;
     CLOSURE_CONDITION_ALL; CLOSURE_WRITE_NZCV; CLOSURE_CCMN_ACTION; CLOSURE_CCMP_ACTION;
     CLOSURE_WCCMN_REG; CLOSURE_WCCMN_IMM; CLOSURE_WCCMP_REG; CLOSURE_WCCMP_IMM;
     CLOSURE_XCCMN_REG; CLOSURE_XCCMN_IMM; CLOSURE_XCCMP_REG; CLOSURE_XCCMP_IMM;
     CLOSURE_WCSEL_TOTAL; CLOSURE_WCSINC_TOTAL; CLOSURE_WCSINV_TOTAL; CLOSURE_WCSNEG_TOTAL;
     CLOSURE_XCSEL_TOTAL; CLOSURE_XCSINC_TOTAL; CLOSURE_XCSINV_TOTAL; CLOSURE_XCSNEG_TOTAL;
     CLOSURE_BCOND_TOTAL; CLOSURE_WCBZ_TOTAL; CLOSURE_WCBNZ_TOTAL; CLOSURE_XCBZ_TOTAL; CLOSURE_XCBNZ_TOTAL;
     CLOSURE_WTBZ_TOTAL; CLOSURE_WTBNZ_TOTAL; CLOSURE_XTBZ_TOTAL; CLOSURE_XTBNZ_TOTAL;
     CLOSURE_WMADD_TOTAL; CLOSURE_WMSUB_TOTAL; CLOSURE_XMADD_TOTAL; CLOSURE_XMSUB_TOTAL;
     CLOSURE_UMULH_TOTAL; CLOSURE_SMULH_TOTAL; CLOSURE_UMADDL_TOTAL; CLOSURE_UMSUBL_TOTAL;
     CLOSURE_PRIME_UMULH_STEP; CLOSURE_PRIME_MADD_STEP; CLOSURE_PRIME_MSUB_STEP;
     CLOSURE_MEMORY_PICK_CHECKED; CLOSURE_MEMORY_FETCHED_PATH; CLOSURE_DISCARDED_LOAD; CLOSURE_NARROW_READ8; CLOSURE_NARROW_WRITE8;
     CLOSURE_NARROW_READ16; CLOSURE_NARROW_WRITE16];
  print_endline "HOLBRIDGE_NATIVE_CHECKED";;
exit 0;;
"""
    with (out / "hol.log").open("w") as log:
        subprocess.run([hol / "hol.sh"], input=script, text=True, cwd=sb,
                       env=dict(os.environ, LINE_EDITOR="env"), stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    log = (out / "hol.log").read_text()
    if "HOLBRIDGE_NATIVE_CHECKED" not in log or "\nException:" in log or "\nError:" in log:
        raise ValueError(f"kernel replay failed; see {out / 'hol.log'}")
    formula_sets = [
        ("physical.cert", "PhysicalTokens.lean", "PhysicalTerms.lean", []),
        ("memory-formulas.cert", "MemoryFormulaTokens.lean", "MemoryFormulaTerms.lean", ["--memory"]),
        ("interleaved-formulas.cert", "InterleavedTokens.lean", "InterleavedTerms.lean", ["--token-module", "InterleavedTokens"]),
        ("structure-many-formulas.cert", "StructureManyTokens.lean", "StructureManyTerms.lean", ["--token-module", "StructureManyTokens"]),
        ("structure-one-formulas.cert", "StructureOneTokens.lean", "StructureOneTerms.lean", ["--token-module", "StructureOneTokens"]),
        ("structure-outside-formulas.cert", "StructureOutsideTokens.lean", "StructureOutsideTerms.lean", ["--token-module", "StructureOutsideTokens"]),
        ("memory-reserved-formulas.cert", "MemoryReservedTokens.lean", "MemoryReservedTerms.lean", ["--token-module", "MemoryReservedTokens"]),
        ("narrow-register-formulas.cert", "NarrowRegisterTokens.lean", "NarrowRegisterTerms.lean", ["--token-module", "NarrowRegisterTokens"]),
        ("register-outside-formulas.cert", "RegisterOutsideTokens.lean", "RegisterOutsideTerms.lean", ["--token-module", "RegisterOutsideTokens"]),
        ("unscaled-formulas.cert", "UnscaledTokens.lean", "UnscaledTerms.lean", ["--token-module", "UnscaledTokens"]),
        ("unscaled-outside-formulas.cert", "UnscaledOutsideTokens.lean", "UnscaledOutsideTerms.lean", ["--token-module", "UnscaledOutsideTokens"]),
        ("narrow-writeback-formulas.cert", "NarrowWritebackTokens.lean", "NarrowWritebackTerms.lean", ["--token-module", "NarrowWritebackTokens"]),
        ("writeback-outside-formulas.cert", "WritebackOutsideTokens.lean", "WritebackOutsideTerms.lean", ["--token-module", "WritebackOutsideTokens"]),
        ("writeback-formulas.cert", "WritebackTokens.lean", "WritebackTerms.lean", ["--token-module", "WritebackTokens"]),
        ("literal-memory-formulas.cert", "LiteralMemoryTokens.lean", "LiteralMemoryTerms.lean", ["--token-module", "LiteralMemoryTokens"]),
        ("prefetch-formulas.cert", "PrefetchTokens.lean", "PrefetchTerms.lean", ["--token-module", "PrefetchTokens"]),
        ("outside-memory-formulas.cert", "MemoryOutsideTokens.lean", "MemoryOutsideTerms.lean", ["--outside-memory"]),
        ("narrow-memory-formulas.cert", "NarrowMemoryFormulaTokens.lean", "NarrowMemoryFormulaTerms.lean", ["--narrow"]),
        ("imm-memory-formulas.cert", "ImmMemoryFormulaTokens.lean", "ImmMemoryFormulaTerms.lean", ["--immediate"]),
        ("reg-memory-formulas.cert", "RegMemoryFormulaTokens.lean", "RegMemoryFormulaTerms.lean", ["--memory-family"]),
        ("multiply-formulas.cert", "MultiplyFormulaTokens.lean", "MultiplyFormulaTerms.lean", ["--family"]),
    ]
    for cert_name, token_file, term_file, args in formula_sets:
        physical = out / cert_name
        if physical.read_bytes() != (HERE / cert_name).read_bytes():
            raise ValueError(f"original full successor formulas differ from {cert_name}")
        for generated, flags in ((token_file, ["--tokens"]), (term_file, [])):
            actual = subprocess.check_output([sys.executable, HERE / "physical_emit.py", physical, *args, *flags])
            if actual != (HERE / generated).read_bytes():
                raise ValueError(f"unreproducible physical formula artifact: {generated}")
    cert = out / "terms.cert"
    if cert.read_bytes() != (HERE / "terms.cert").read_bytes():
        raise ValueError("original definitions differ from the retained certificate")
    for generated, flags in (("Tokens.lean", ["--tokens"]), ("Terms.lean", [])):
        actual = subprocess.check_output([sys.executable, HERE / "emit.py", cert, *flags])
        if actual != (HERE / generated).read_bytes():
            raise ValueError(f"unreproducible generated artifact: {generated}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name, default in (("hol", "/tmp/isa-hol-light"), ("sb", "/tmp/isa-hol-s2n-source"),
                          ("dm", "/tmp/lcm-isa-upstream-1212")):
        p.add_argument("--" + name, type=Path, default=Path(default))
    p.add_argument("--out", type=Path, required=True, help="fresh output directory")
    p.add_argument("--only", choices=["lean", "hol"])
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    started = time.monotonic()
    receipt = {"revisions": {}, "kernels": []}
    if args.only != "hol":
        check_revision(args.dm, PINS["dm"])
        receipt["lean_modules"] = build_lean(args.dm, args.out)
        receipt["revisions"]["dm"] = PINS["dm"]
        receipt["kernels"].append("lean")
    if args.only != "lean":
        for name in ("sb", "hol"):
            check_revision(getattr(args, name), PINS[name])
            receipt["revisions"][name] = PINS[name]
        build_hol(args.sb, args.hol, args.out)
        receipt["kernels"].append("hol")
    receipt["tokens_sha256"] = hashlib.sha256((HERE / "Tokens.lean").read_bytes()).hexdigest()
    receipt["physical_formulas_sha256"] = hashlib.sha256((HERE / "physical.cert").read_bytes()).hexdigest()
    receipt["memory_formulas_sha256"] = hashlib.sha256((HERE / "memory-formulas.cert").read_bytes()).hexdigest()
    receipt["interleaved_formulas_sha256"] = hashlib.sha256((HERE / "interleaved-formulas.cert").read_bytes()).hexdigest()
    receipt["structure_many_formulas_sha256"] = hashlib.sha256((HERE / "structure-many-formulas.cert").read_bytes()).hexdigest()
    receipt["structure_one_formulas_sha256"] = hashlib.sha256((HERE / "structure-one-formulas.cert").read_bytes()).hexdigest()
    receipt["structure_outside_formulas_sha256"] = hashlib.sha256((HERE / "structure-outside-formulas.cert").read_bytes()).hexdigest()
    receipt["memory_reserved_formulas_sha256"] = hashlib.sha256((HERE / "memory-reserved-formulas.cert").read_bytes()).hexdigest()
    receipt["narrow_register_formulas_sha256"] = hashlib.sha256((HERE / "narrow-register-formulas.cert").read_bytes()).hexdigest()
    receipt["register_outside_formulas_sha256"] = hashlib.sha256((HERE / "register-outside-formulas.cert").read_bytes()).hexdigest()
    receipt["unscaled_formulas_sha256"] = hashlib.sha256((HERE / "unscaled-formulas.cert").read_bytes()).hexdigest()
    receipt["unscaled_outside_formulas_sha256"] = hashlib.sha256((HERE / "unscaled-outside-formulas.cert").read_bytes()).hexdigest()
    receipt["narrow_writeback_formulas_sha256"] = hashlib.sha256((HERE / "narrow-writeback-formulas.cert").read_bytes()).hexdigest()
    receipt["writeback_outside_formulas_sha256"] = hashlib.sha256((HERE / "writeback-outside-formulas.cert").read_bytes()).hexdigest()
    receipt["writeback_formulas_sha256"] = hashlib.sha256((HERE / "writeback-formulas.cert").read_bytes()).hexdigest()
    receipt["literal_memory_formulas_sha256"] = hashlib.sha256((HERE / "literal-memory-formulas.cert").read_bytes()).hexdigest()
    receipt["prefetch_formulas_sha256"] = hashlib.sha256((HERE / "prefetch-formulas.cert").read_bytes()).hexdigest()
    receipt["outside_memory_formulas_sha256"] = hashlib.sha256((HERE / "outside-memory-formulas.cert").read_bytes()).hexdigest()
    receipt["narrow_memory_formulas_sha256"] = hashlib.sha256((HERE / "narrow-memory-formulas.cert").read_bytes()).hexdigest()
    receipt["immediate_memory_formulas_sha256"] = hashlib.sha256((HERE / "imm-memory-formulas.cert").read_bytes()).hexdigest()
    receipt["register_memory_formulas_sha256"] = hashlib.sha256((HERE / "reg-memory-formulas.cert").read_bytes()).hexdigest()
    receipt["multiply_formulas_sha256"] = hashlib.sha256((HERE / "multiply-formulas.cert").read_bytes()).hexdigest()
    receipt["elapsed_seconds"] = round(time.monotonic() - started, 3)
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
