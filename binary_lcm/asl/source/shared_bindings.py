"""Generate statements tying each lane's helper input to the unique full XML registry entry."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json


def registry(path):
    spec = spec_from_file_location(path.stem, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def generate(out, available):
    asl = Path(__file__).resolve().parents[1]
    reader = registry(asl/"ASL"/"ParserInputs.py")
    platform = registry(asl/"ASL"/"PlatformInputs.py")
    refs = [(path, "Inputs."+key) for key,path in reader.HELPERS.items()]
    refs += [(path, '(String.intercalate "\\n" PlatformInputs.'+key+'Text)')
             for key,path in platform.SHARED.items()]
    refs += [
        ("shared/functions/system/ConditionHolds", "Source.conditionText"),
        ("aarch64/instrs/integer/shiftreg/ShiftReg", "Source.shiftText"),
        ("shared/functions/common/LSL", "Source.lslText"),
    ]
    imports = ["import ASL.DecodeSharedDocument", "import ASL.DecodeTexts", "import ASL.ReaderInputs",
               "import ASL.PlatformInputs", "import ASL.ControlSource", "import ASL.ShiftSource"]
    header = ["", "namespace BinaryLCM.ASL.SharedBindings", "",
              "set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000", ""]
    footer = ["", "end BinaryLCM.ASL.SharedBindings", ""]
    claims, proofs, lemmas = [], [], []
    for key, value in refs:
        if key not in available:
            raise ValueError(f"helper outside transitive source closure: {key}")
        name = key.rsplit("/",1)[-1].replace(".","_")
        def formula(library):
            return f"XML.sharedBody {library} {json.dumps(key)} = some {value}"
        lemmas.append(f"theorem from_{name} : {formula('SharedDocument.tree0')} := by rfl")
        claims.append(formula("library"))
        proofs.append("from_"+name)
    module_names = []
    for i in range(0,len(lemmas),8):
        module = f"DecodeSharedGroup{i//8}"
        module_names.append(module)
        (out/f"{module}.lean").write_text("\n".join(imports + header + lemmas[i:i+8] + footer))
    lines = [f"import ASL.{name}" for name in module_names] + header
    lines += ["def Resolves (library : XML.Element) : Prop :=", "  " + " ∧\n  ".join(claims), "",
              "theorem resolves_official : Resolves SharedDocument.tree0 := ⟨"+", ".join(proofs)+"⟩", "",
              "/-- Missing the first required official symbol prevents linking with any library. -/",
              f"theorem missing_symbol_rejected (library : XML.Element) (missing : XML.sharedBody library {json.dumps(refs[0][0])} = none) : ¬ Resolves library := by",
              "  intro h", "  have bad := missing.symm.trans h.1", "  contradiction", "",
              "/-- An empty external symbol registry fails to link. -/",
              "theorem empty_rejected : ¬ Resolves (.element \"instructionsection\" [] \"\" \"\" 0 0 (some [])) := by",
              "  intro h", "  have bad := h.1", "  change none = some _ at bad", "  contradiction"]
    (out/"DecodeSharedBindings.lean").write_text("\n".join(lines + footer))


def lane_checks(rows, out):
    """Relate the documents to the concrete input modules consumed by every instruction lane."""
    files = ["encodingindex.xml"] + sorted({r["file"] for r in rows})
    input_map = {f"{s}.xml": f"Inputs.{s}" for s in ("umulh","madd","msub","udiv")}
    for file,name in {"ret.xml":"ret", "b_uncond.xml":"bUncond", "str_reg_gen.xml":"strReg"}.items():
        input_map[file] = f'(String.intercalate "\\n" PlatformInputs.{name}Text)'
    input_map["b_cond.xml"] = "Source.branchText"
    lines = ["import ASL.DecodeOperationBytes",
             "import ASL.ReaderInputs", "import ASL.PlatformInputs", "import ASL.ControlSource",
             "", "namespace BinaryLCM.ASL.LaneSources", "open Documents", "",
             "set_option maxRecDepth 32000", "set_option maxHeartbeats 10000000", ""]
    for file,source in sorted(input_map.items()):
        enc = next(r["encoding"] for r in rows if r["file"] == file)
        name = file.removesuffix(".xml")
        doc = "tree" + str(files.index(file))
        k = sorted({r["encoding"] for r in rows}).index(enc)
        lines += [f'private theorem text_{name} : String.join ChunkChecks.chunks{k} = {source} := by rfl',
                  f'theorem from_{name} : XML.passages {doc} {json.dumps(enc)} ["Execute"] = some [{source}] := by rw [ChunkChecks.xml{k}, text_{name}]',
                  f'theorem operation_{name} : OperationSource.raw {json.dumps(file)} = some ({source}.toList.map Char.toNat) := by rw [ChunkChecks.bytes{k}, text_{name}]; rfl']
    lines += ["end BinaryLCM.ASL.LaneSources", ""]
    (out/"DecodeLaneBindings.lean").write_text("\n".join(lines))
