#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${ASL_PREDECESSOR:?Set this to the output of binary_lcm/asl_language/verify.py}"
: "${ASL_LEGACY:?Set this to a git checkout containing the historical ASLi pin}"
: "${ASL_HERD:?Set this to a herdtools7 checkout containing aslref-v1.0-eac1}"
: "${ASL_SYSREG:?Set this to the pinned SysReg_xml_v86A-2019-12.tar.gz}"
: "${ASL_MATH_ENV:?Set this to the math environment produced by the predecessor/ISA replay}"
source "$ASL_MATH_ENV"
ASL_OUT=${ASL_OUT:-$(mktemp -d)}
ASL_OUT=$(realpath -m "$ASL_OUT")
mkdir -p "$ASL_OUT/AslClosure"
export LEAN_PATH="$ASL_OUT:$ASL_PREDECESSOR:$ASL_PREDECESSOR/baseline/source:$LEAN_PATH"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
python3 prepare.py "$ASL_LEGACY" "$ASL_OUT/AslClosure/Source.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/Source.olean AslClosure/Source.lean)
python3 prepare_ddi.py "$ASL_HERD" "$ASL_OUT/AslClosure/DDIInputs.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/DDIInputs.olean AslClosure/DDIInputs.lean)
PYTHONDONTWRITEBYTECODE=1 python3 prepare_helpers.py "$ASL_LEGACY" "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$ASL_OUT/AslClosure/HelperInputs.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/HelperInputs.olean AslClosure/HelperInputs.lean)
PYTHONDONTWRITEBYTECODE=1 python3 prepare_condition.py "$ASL_LEGACY" "$ASL_OUT/AslClosure/ConditionInputs.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/ConditionInputs.olean AslClosure/ConditionInputs.lean)
PYTHONDONTWRITEBYTECODE=1 python3 prepare_ports.py "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$ASL_SYSREG" "$ASL_LEGACY" "$ASL_OUT/AslClosure/PortInputs.lean" --stage-output "$ASL_OUT/AslClosure/StageInput.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/PortInputs.olean AslClosure/PortInputs.lean)
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/StageInput.olean AslClosure/StageInput.lean)
PYTHONDONTWRITEBYTECODE=1 python3 prepare_stage.py "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$ASL_OUT/AslClosure/StageBodies.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/StageBodies.olean AslClosure/StageBodies.lean)
PYTHONDONTWRITEBYTECODE=1 python3 prepare_flags.py "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$ASL_LEGACY" "$ASL_OUT/AslClosure/FlagInputs.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/FlagInputs.olean AslClosure/FlagInputs.lean)
PYTHONDONTWRITEBYTECODE=1 python3 prepare_walk.py "$ASL_PREDECESSOR/baseline/source/xml/shared_pseudocode.xml" "$ASL_SYSREG" "$ASL_OUT/AslClosure/WalkInputs.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/WalkInputs.olean AslClosure/WalkInputs.lean)
PYTHONDONTWRITEBYTECODE=1 python3 prepare_repeat.py "$ASL_LEGACY" "$ASL_HERD" "$ASL_OUT/AslClosure/RepeatInputs.lean"
(cd "$ASL_OUT" && lean -s 65536 -o AslClosure/RepeatInputs.olean AslClosure/RepeatInputs.lean)
for mod in Operators Published Interpreter CallDispatch ConditionRules HelperLibrary Procedures Condition EndianSource EndianCore PortLayout PortSources ControlReg PhysicalSource PhysicalBytes MemoryPorts Endian PortControls StageSource StageMode StageBranch StageSyntax DescriptorUpdate WalkFlags StageTailSource StageTail StagePrivilege StagePermissionSource StagePermission StageAccess CacheSource CacheRegisters CacheHints CacheAttribute WalkAttrs WalkEntrySource TableSource TableImage WalkRoot WalkLow WalkRegime WalkCommon WalkGate WalkDispatch WalkReadSource WalkPtw WalkNesting WalkLoop WalkSplit WalkIteration WalkRepeat WalkPostSource WalkFault WalkFront WalkNoFault WalkFinish WalkRecord WalkEnvelopeSource WalkEnvelope TableWalk WalkEarly WalkHistorical LeafAttrs PageView StagePort WalkCallerCore StageMapped ConditionControls HelperControls Machine StagePages PageReturn WorkloadTables WalkCaller Audit; do
  lean -s 65536 -o "$ASL_OUT/AslClosure/$mod.olean" "AslClosure/$mod.lean"
done
