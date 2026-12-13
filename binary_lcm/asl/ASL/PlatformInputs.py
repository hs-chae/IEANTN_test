"""Extract complete ASL text nodes for the independent architectural helper checks."""
import argparse
import json
import re
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree as ET

SHARED = {
    "cfgHaveEL": "shared/functions/system/HaveEL",
    "cfgHasArchVersion": "shared/functions/system/HasArchVersion",
    "cfgHaveAnyAArch32": "shared/functions/system/HaveAnyAArch32",
    "cfgHighestELUsingAArch32": "shared/functions/system/HighestELUsingAArch32",
    "cfgHaveAArch32EL": "shared/functions/system/HaveAArch32EL",
    "cfgELStateUsingAArch32K": "shared/functions/system/ELStateUsingAArch32K",
    "cfgELStateUsingAArch32": "shared/functions/system/ELStateUsingAArch32",
    "cfgELUsingAArch32": "shared/functions/system/ELUsingAArch32",
    "cfgUsingAArch32": "shared/functions/system/UsingAArch32",
    "cfgS1TranslationRegime": "shared/translation/translation/S1TranslationRegime",
    "cfgIsSecureBelowEL3": "shared/functions/system/IsSecureBelowEL3",
    "cfgHavePACExt": "aarch64/functions/pac/pac/HavePACExt",
    "cfgHaveMTEExt": "shared/functions/extension/HaveMTEExt",
    "cfgHaveNV2Ext": "shared/functions/extension/HaveNV2Ext",
    "cfgHaveVirtHostExt": "shared/functions/extension/HaveVirtHostExt",
    "vmFullTranslate": "aarch64/translation/translation/AArch64.FullTranslate",
    "vmTranslateAddress": "aarch64/translation/translation/AArch64.TranslateAddress",
    "vmCheckDebug": "aarch64/translation/debug/AArch64.CheckDebug",
    "vmGenerateDebugExceptionsFrom": "aarch64/debug/enables/AArch64.GenerateDebugExceptionsFrom",
    "vmGenerateDebugExceptions": "aarch64/debug/enables/AArch64.GenerateDebugExceptions",
    "vmNoFault": "aarch64/translation/faults/AArch64.NoFault",
    "vmCreateFaultRecord": "aarch64/functions/aborts/AArch64.CreateFaultRecord",
    "vmHasS2Translation": "shared/translation/translation/HasS2Translation",
    "vmEL2Enabled": "shared/functions/system/EL2Enabled",
    "vmHaltOnBreakpointOrWatchpoint": "shared/debug/halting/HaltOnBreakpointOrWatchpoint",
    "vmIsFault": "shared/functions/aborts/IsFault",
    "generalRegs": "aarch64/functions/registers/X",
    "programCounter": "aarch64/functions/registers/PC",
    "branchTo": "shared/functions/registers/BranchTo",
    "branchAddr": "shared/functions/memory/AArch64.BranchAddr",
    "addrTop": "shared/functions/memory/AddrTop",
    "mem": "aarch64/functions/memory/Mem",
    "memSingle": "aarch64/functions/memory/AArch64.MemSingle",
    "alignment": "aarch64/functions/memory/AArch64.CheckAlignment",
    "bigEndian": "shared/functions/memory/BigEndian",
    "extendReg": "aarch64/instrs/extendreg/ExtendReg",
}
FILES = {
    "shared_pseudocode.xml": ("a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a", SHARED, "Library"),
    "ret.xml": ("ec9464d941270d69f9619188c2ca39418b13802f4dee48cf8d74331a81429ab5", {"ret": "aarch64/instrs/branch/unconditional/register"}, "Operation"),
    "b_uncond.xml": ("db598e398b82fe1c2cfddd71304077d18a108d52eebfa1335e399e36b9349461", {"bUncond": "aarch64/instrs/branch/unconditional/immediate"}, "Operation"),
    "str_reg_gen.xml": ("008a924e7b347d544f57f8c833fb00d6e1b72a27c7c6783e771f495ff45818bb", {"strReg": "aarch64/instrs/memory/single/general/register"}, "Operation"),
}


def generate(xml, out):
    result = ["import ASL.Lexer", "namespace BinaryLCM.ASL.PlatformInputs",
              "set_option maxRecDepth 10000", "set_option maxHeartbeats 4000000"]
    interned = {}
    def source_line(line):
        if line in interned:
            return interned[line]
        key = f"line{len(interned)}"
        interned[line] = key
        uncommented = line.split("//", 1)[0]
        tokens = re.findall(r"[A-Za-z0-9._']+|[^ A-Za-z0-9._']", uncommented)
        indent = len(uncommented) - len(uncommented.lstrip(" "))
        projected = f"[({indent},{json.dumps(tokens)})]" if tokens else "[]"
        result.append(f"private def {key}Raw : String := {json.dumps(line)}")
        result.append(f"private def {key} : List Lexer.Line := {projected}")
        result.append(f"private theorem {key}_checked : Lexer.lines {key}Raw = {key} := by rfl")
        return key
    for f, (digest, selected, kind) in FILES.items():
        raw = (xml / f).read_bytes()
        if sha256(raw).hexdigest() != digest:
            raise ValueError(f"incorrect release or changed XML: {f}")
        document = ET.fromstring(raw)
        for name, anchor in selected.items():
            matches = [n for p in document.iter("ps") if p.get("name") == anchor
                       and p.get("secttype") == kind for n in p.findall("pstext")]
            if len(matches) != 1:
                raise ValueError(f"ambiguous or missing text: {f} {anchor}")
            body = "".join(matches[0].itertext())
            if '"###' in body:
                raise ValueError("raw-string delimiter collision")
            # Store source character data as lossless newline-delimited chunks.
            # Every line's token projection is recomputed by Lean's own lexer.
            raw_lines = body.split("\n")
            assert "\n".join(raw_lines) == body
            keys = list(map(source_line, raw_lines))
            raw_refs = ",".join(k + "Raw" for k in keys)
            token_refs = ",".join(keys)
            result.append(f"def {name}Text : List String := [{raw_refs}]")
            result.append(f"def {name} : List Lexer.Line := ([{token_refs}] : List (List Lexer.Line)).flatten")
            rewrites = ",".join(k + "_checked" for k in dict.fromkeys(keys))
            result.append(f"theorem {name}_checked : {name}Text.flatMap Lexer.lines = {name} := by "
                          f"simp only [{name}Text,{name},List.flatMap_cons,List.flatMap_nil,"
                          f"List.flatten_cons,List.flatten_nil,{rewrites}]")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(result + ["end BinaryLCM.ASL.PlatformInputs", ""]), encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("xml", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.xml, args.output)
