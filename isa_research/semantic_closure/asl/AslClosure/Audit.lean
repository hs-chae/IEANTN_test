import AslClosure.Machine
import AslClosure.PortControls
import AslClosure.StageBranch
import AslClosure.DescriptorUpdate
import AslClosure.WalkFlags
import AslClosure.WorkloadTables
import AslClosure.WalkHistorical
import AslClosure.WalkEarly
import AslClosure.WalkCaller
import AslClosure.StageTail
import AslClosure.StageAccess
import AslClosure.PageReturn
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command
namespace AslClosure.TranslationScope
open BinaryLCM.Reference BinaryLCM.ASL.Platform

/-- The established memory API can distinguish two aligned writable intervals
inside one 4-KiB page solely with its bytewise protection map. -/
def splitMemory : Memory := ⟨fun _ => 0,fun a =>
  some ⟨true,decide (a.toNat < 8),false⟩⟩

theorem first_allowed : (stage1 splitMemory 0 8 .write).fault = false := by decide +kernel
theorem second_denied : (stage1 splitMemory 8 8 .write).fault = true := by decide +kernel

theorem no_uniform_page : ¬ ∃ permission : Nat → Bool,
    ∀ a : Address, (stage1 splitMemory a 8 .write).fault = permission (a.toNat / 4096) := by
  rintro ⟨per,h⟩
  have first : false = per 0 := first_allowed.symm.trans (h 0)
  have second : true = per 0 := second_denied.symm.trans (h 8)
  exact Bool.noConfusion (first.trans second.symm)

end AslClosure.TranslationScope

namespace AslClosure.Audit

private def owned (n : Name) :=
  [`AslClosure,`BinaryLCM].any (·.isPrefixOf (privateToUserName n))

private partial def visit (env : Environment) (front : List Name) (paths : NameMap (List Name)) :
    NameMap (List Name) := Id.run do
  let parent :: todo := front | return paths
  let mut seen := paths
  let mut next := []
  if let some info := env.find? parent then
    if let some value := info.value? true then
      for c in value.getUsedConstants do
        if owned c && !(seen.contains c) then
          seen := seen.insert c (c :: (paths.find? parent).get!)
          next := c :: next
  return visit env (todo ++ next) seen

private def checkPaths (fromName : Name) (toNames : List Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let paths := visit env [fromName] (({} : NameMap (List Name)).insert fromName [fromName])
  for t in toNames do
    let some path := paths.find? t | throwError "no proof or runtime value edge {fromName} -> {t}"
    logInfo m!"VALUE {String.intercalate " -> " (path.reverse.map Name.toString)}"

run_cmd do
  checkPaths ``tick [``add64,``or64,``and64,``xor64,``not64,``Source.primitive,``Source.dispatch,
    ``Legacy.call,``Legacy.run,``Legacy.invoke,``Legacy.usesBody,``Legacy.primitiveNames,``Legacy.Condition.sourced,``Legacy.Endian.execute,``Legacy.Endian.sourced,``Legacy.Endian.lower,``Legacy.Endian.elSource,
    ``Legacy.Endian.source,
    ``Ports.readField,``Ports.viaCurrent,``Ports.access,``Ports.initial,``Ports.Input.initCall,``Ports.ctlText,``Ports.regimeText,
    ``Ports.alignment,``Ports.layout,``Ports.Input.fields,``Ports.physicalSection,``Ports.registry,``Ports.reopen,
    ``Ports.Input.node,``Ports.parsePort,``Ports.readBytes,``Ports.writeBytes,``Legacy.Condition.pred,``Legacy.Condition.officialText,
    ``Legacy.ConditionInput.scopeDecl,``Legacy.ConditionInput.implicit,``Legacy.ConditionInput.getField,`AslClosure.Legacy.select._f,``Legacy.parse,``Legacy.readEnum,
    ``Legacy.Input.callBody,``Legacy.Input.caseStmt,``BinaryLCM.ASL.XML.sharedBody,``DDI.Input.andBits,``DDI.Input.orBits,``DDI.Input.notBits,``DDI.Input.addBits,``Source.functionCall,``BinaryLCM.LanguageReference.ACL.loadedRules,``BinaryLCM.ASL.XML.decode]
  checkPaths ``tick_eq [``Legacy.library_bound,``Legacy.condition_rules_checked,``Legacy.Endian.profile_result,``Legacy.Endian.selection,``Legacy.Endian.levels_loaded,
    ``Ports.user_field,``Ports.alignment_eq,``Ports.access_all,``Ports.controlling_EL0,``Ports.port_little,
    ``Ports.read_bytes_eq,``Ports.write_bytes_eq,``Legacy.Endian.sourced_equal,``Legacy.Condition.sourced_equal,``Legacy.Condition.execution_agrees,``Legacy.Condition.ordered_writes,``Legacy.Condition.program_eq,``Legacy.read_checked,``Legacy.table_call,``Legacy.body_dispatch,``Legacy.ordered_returns,``Legacy.shift_all,``Legacy.extend_all,
    ``binary_implements,``unary_implements,``typed_binary,``DDI.rule_binding,``DDI.legacy_satisfies,``DDI.unique,``legacy_read,``acl_read]
  checkPaths ``store_aligned [``Legacy.Endian.selection,``Legacy.Endian.sourced_equal,
    ``BinaryLCM.ASL.Platform.memWrite_eq]
  checkPaths ``tick [``Ports.Stage.descriptor,``Ports.Stage.historicalPhase,``Ports.Stage.parseBranch,
    ``Ports.Stage.currentM,``Ports.Stage.enable,``Ports.Stage.procNode]
  checkPaths ``tick [``Ports.Tables.Envelope.execute,``Ports.Tables.Envelope.enter,``Ports.Tables.Envelope.tested,``Ports.Tables.Envelope.skeleton,
    ``Ports.Tables.Gate.baseAllowed,``Ports.WalkInputs.whole,``Ports.Cache.regime32]
  checkPaths ``tick_eq [``Ports.Tables.Envelope.executed,``Ports.Tables.Envelope.entered,``Ports.Tables.Gate.pass_gate,``Ports.Tables.Envelope.bound,
    ``Ports.Cache.regime64]
  checkPaths ``tick [``Ports.Tables.Post.localCnP,``Ports.FlagInputs.bitAlias]
  checkPaths ``tick_eq [``Ports.Tables.Post.local_cnp_zero]
  checkPaths ``tick [``Ports.Tables.Post.finish,``Ports.Tables.Post.postResult,``Ports.Tables.Post.calls,
    ``Ports.Tables.Post.noFault,``Ports.Tables.Post.cnp,``Ports.Tables.Post.unknownDomain,``Ports.WalkInputs.post,
    ``Ports.Tables.View.attributes,``Ports.Tables.View.requests]
  checkPaths ``tick_eq [``Ports.Tables.Post.record_result,``Ports.Tables.Post.no_fault_status,``Ports.Tables.Post.no_cnp]
  checkPaths ``Ports.Tables.Post.historical_access_flag [``Ports.Tables.policies,``Ports.Tables.Post.upper_fault,
    ``Ports.Tables.Post.af_result,``Ports.Tables.Post.make_fault]
  checkPaths ``tick [``Ports.Tables.Loop.step,``Ports.Tables.Loop.oneOrTwo,``Ports.Tables.Loop.repeatWhen,
    ``Ports.RepeatInputs.repeatArm,``Ports.RepeatInputs.decideLoop,``Ports.WalkInputs.loopBody,
    ``Ports.Tables.Loop.hardware,``Ports.Tables.Read.descriptor,``Ports.Tables.Read.currentInfo,``Ports.Tables.Read.extension,
    ``Ports.Tables.Read.defaultInfo,``Ports.Tables.Read.nvEffect]
  checkPaths ``tick_eq [``Ports.Tables.policies,``Ports.Tables.Loop.compare,``Ports.Tables.Loop.published_when,
    ``Ports.Tables.Loop.first_step,``Ports.Tables.Loop.second_step,``Ports.Tables.Loop.execute_append,
    ``Ports.Tables.Loop.rejoined,``Ports.Tables.Read.table_access,``Ports.Tables.Read.no_effect]
  checkPaths ``tick [``Ports.Tables.Entry.startFor,``Ports.Tables.Entry.route,``Ports.Tables.Entry.firstPath,
    ``Ports.Tables.Entry.lowEntry,``Ports.Tables.Entry.commonEntry,``Ports.Tables.Entry.geometry,``Ports.Tables.Entry.tableBase,
    ``Ports.Tables.Entry.walkAttrs,``Ports.Tables.Entry.short,``Ports.Tables.Entry.control,``Ports.Tables.Entry.readTcr,
    ``Ports.Tables.Entry.Regime.host,``Ports.Tables.Entry.Regime.secure,``Ports.WalkInputs.firstStage]
  checkPaths ``tick_eq [``Ports.Tables.Entry.start_selected,``Ports.Tables.Entry.route_selected,``Ports.Tables.Entry.settings_eq,
    ``Ports.Tables.Entry.low_selected,``Ports.Tables.Entry.common_selected,``Ports.Tables.Entry.first_table,``Ports.Tables.Entry.granule,
    ``Ports.Tables.Entry.table_attrs,``Ports.Tables.Entry.table_hints,``Ports.Tables.Entry.Regime.guest,``Ports.Tables.Entry.Regime.secure_value]
  checkPaths ``tick [``Ports.Tables.inspect,``Ports.Tables.walk,``Ports.Tables.fetch,``Ports.Tables.physical,
    ``Ports.Tables.check,``Ports.Tables.covers,``Ports.Tables.parseLayout]
  checkPaths ``tick [``Ports.Tables.attrFields,``Ports.FlagInputs.attrRows,``Ports.Cache.decodeFor,
    ``Ports.Cache.hintsFor,``Ports.Cache.defaultsFor,``Ports.Cache.disabledFor,``Ports.Cache.mair,
    ``Ports.Cache.indexedMAIR,``Ports.Cache.constants,``Ports.Cache.wxn,``Ports.StageInput.cacheFields,
    ``Ports.StageBodies.s1AttrDecode]
  checkPaths ``tick_eq [``Ports.Tables.page_attributes,``Ports.Cache.realized,``Ports.Cache.mapped_result,
    ``Ports.Cache.full_hints,``Ports.Cache.normal_defaults,``Ports.Cache.mair_el0,``Ports.Cache.field_i,
    ``Ports.Cache.field_c,``Ports.Cache.wxn_clear]
  checkPaths ``tick_eq [``Ports.Tables.selected,``Ports.Tables.reached,``Ports.Tables.identity,``Ports.Tables.permissions]
  checkPaths ``tick [``Ports.Stage.Tail.execute,``Ports.Stage.Permission.region,``Ports.Stage.Permission.execute,
    ``Ports.Stage.Privilege.access,``Ports.Stage.Update.runFields,``Ports.Stage.flatUpdate]
  checkPaths ``tick_eq [``Ports.Stage.Tail.result,``Ports.Stage.Permission.region_eq,
    ``Ports.Stage.Permission.result,``Ports.Stage.Update.no_update]
  checkPaths ``tick_eq [``Ports.Stage.descriptor_eq,``Ports.Stage.historical_phase,``Ports.Stage.evaluated_mode]
  checkPaths ``memoryFetch [``Ports.Stage.descriptor,``Ports.fetch32,``Ports.readBytes,``Ports.parsePort,``Ports.Input.node]
  checkPaths ``memoryWrite [``Ports.Stage.descriptor,``Ports.write64,``Ports.writeBytes,``Ports.readField,``Ports.access]
  checkPaths ``Ports.Stage.Tail.execute [``Ports.Stage.Syntax.firstPath,``Ports.StageBodies.firstStageTranslate,``Ports.Stage.Tail.suffix]
  checkPaths ``Ports.Stage.Permission.region [``Ports.Stage.Permission.execute,``Ports.Stage.Syntax.permissionPath,``Ports.Stage.Privilege.access,
    ``Ports.Stage.Privilege.level,``Ports.StageBodies.checkPermission,``Ports.StageBodies.accessUsesEL]
  checkPaths ``Ports.Tables.walk [``Ports.Tables.parseLayout,``Ports.FlagInputs.tableRows,``Ports.Tables.fetch,
    ``Ports.Tables.physical,``Ports.readBytes]
  checkPaths ``Ports.Tables.permissions [``Ports.Tables.reached,``Ports.Tables.read_entries,``Ports.Stage.Permission.result]
  checkPaths ``Ports.Stage.WalkFlags.historicalCheck [``Ports.Stage.WalkFlags.leaf,``Ports.Stage.WalkFlags.historical,
    ``Ports.Stage.WalkFlags.guardValue,``Ports.FlagInputs.localRecord,``Ports.FlagInputs.updates,``Ports.Stage.Update.runFields]
  checkPaths ``Ports.Stage.Update.run [``Ports.Stage.Syntax.updatePath,``Ports.StageBodies.checkAndUpdateDescriptor,
    ``BinaryLCM.ASL.Offside.Code.run]
  checkPaths ``Ports.Stage.historicalPhase [``Ports.Stage.parseBranch,``Ports.Stage.parse,``Ports.Stage.modeLines,
    ``Ports.Stage.walkLines,``Ports.Stage.beforeCall,``Ports.Stage.procNode,``Ports.registry,
    ``Ports.Stage.applyBranch,``Ports.Stage.eval,``Ports.Stage.currentM,``Ports.viaCurrent,
    ``Ports.StageInput.modeField,``Ports.Stage.hasStage2,``Ports.Stage.hasNV2,``Ports.StageInput.unknownBits]
  checkPaths ``Ports.Stage.historical_phase [``Ports.Stage.evaluated_mode,``Ports.Stage.on_current,
    ``Ports.Stage.noStage2,``Ports.Stage.mode_bit,``Ports.Stage.currentM_el0,``Ports.Stage.unknown_is_zero,
    ``Ports.Stage.branch_parsed]
  checkPaths ``Ports.Pages.first_returns [``Ports.Pages.entry_valid,``Ports.Pages.stores_through,``Ports.Pages.store_mapped,``Ports.Pages.fetch_mapped,``tick_eq, ``BinaryLCM.Reference.transfer]
  checkPaths ``Ports.Tables.Post.historical_record_fault [``Ports.Tables.Post.returned_upper,``Ports.Tables.policies,``Ports.Stage.WalkFlags.local_unset]
  checkPaths ``tick [``Ports.Stage.Mapped.descriptor,``Ports.Stage.Caller.run,``Ports.Tables.Post.withLocals]
  checkPaths ``tick_eq [``Ports.Stage.Mapped.descriptor_eq,``Ports.Stage.Caller.initialized_published]
  checkPaths ``Ports.Pages.actual_caller [``Ports.Stage.Mapped.covered,``Ports.Pages.all_accesses]
  checkPaths ``Ports.Stage.Caller.run [``Ports.Stage.historicalPhase,``Ports.Tables.Envelope.traverse,``Ports.Tables.Post.withLocals,
    ``Ports.Tables.Post.taggedResult,``Ports.Stage.Tail.execute,``Ports.Stage.Permission.execute,``Ports.Stage.Update.runFields]
  checkPaths ``Ports.Pages.all_translation_modes [``Ports.Stage.Caller.uninitialized_fails,``Ports.Stage.Caller.initialized_historical,
    ``Ports.Stage.Caller.initialized_published,``Ports.Tables.Post.tagged_upper,``Ports.Tables.Post.tagged_leaf,
    ``Ports.Stage.Update.missing_af,``Ports.Stage.Update.no_update,``Ports.Tables.Post.local_gp_zero]
  for root in [``Ports.Pages.actual_caller,``Ports.Stage.Mapped.descriptor_eq,``Ports.Pages.all_translation_modes,``Ports.Stage.Caller.uninitialized_fails,
    ``Ports.Stage.Caller.initialized_historical,``Ports.Stage.Caller.initialized_published,``Ports.Tables.Post.local_cnp_zero,``Ports.Tables.Post.retained_cnp,``Ports.Tables.Envelope.bound,``Ports.Tables.Envelope.entered,``Ports.Tables.Gate.pass_gate,
    ``Ports.Tables.Post.historical_record_fault,``Ports.Tables.Post.historical_access_flag,``Ports.Tables.Post.record_result,``Ports.Tables.Post.no_fault_status,
    ``Ports.Tables.Post.af_result,``Ports.Tables.Post.no_cnp,``Ports.Tables.policies,``Ports.Tables.Loop.unique_trace,``Ports.Tables.Loop.historical_when,
    ``Ports.Tables.Loop.published_when,``Ports.Tables.Loop.first_step,``Ports.Tables.Loop.second_step,
    ``Ports.Tables.Read.table_access,``Ports.Tables.historical_on_page,``Ports.Tables.Entry.start_selected,``Ports.Tables.Entry.low_selected,
    ``Ports.Tables.Entry.common_selected,``Ports.Tables.Entry.first_table,``Ports.Tables.Entry.table_attrs,``Ports.Cache.old_shareable,``Ports.Cache.realized,``Ports.Cache.configured_fields,
    ``Ports.Cache.wxn_clear,``Ports.Tables.page_attributes,``Ports.Pages.all_accesses,``Ports.Tables.selected,``Ports.Tables.identity,``Ports.Tables.permissions,``Ports.Tables.physical_reads,``Ports.Tables.leaf_flags,
    ``Ports.Stage.WalkFlags.historical_check_fails,``Ports.Stage.WalkFlags.local_unset,
    ``Ports.Stage.WalkFlags.preserved,``Ports.Stage.finish_unset,``Ports.Stage.Update.missing_af,``Ports.Stage.Update.missing_ap,``Ports.Stage.Tail.result,``Ports.Stage.Permission.result,``Ports.Stage.Permission.region_eq,
    ``Ports.Stage.Permission.write_implies_read,``Ports.Stage.Privilege.unprivileged,``Ports.Stage.Update.no_update,``Ports.Stage.Update.no_update_evaluates,``Ports.Pages.first_returns,``Ports.Pages.entry_valid,``Ports.Pages.old_page_obstruction,``Ports.Pages.reached_fetch,``Ports.Pages.reached_store,``Ports.Pages.stage_fetch,``Ports.Pages.stage_store,
    ``Ports.Stage.historical_phase,``Ports.Stage.nested_only,``Ports.Stage.stage2_mode,``Ports.Stage.enabled_fetch,``Ports.Stage.enabled_data,``Ports.Stage.disabled,
    ``fetch_aligned_bytes,``store_aligned_bytes,``Ports.kernel_field,``Ports.user_field,``Ports.initial_bound,``Ports.endian_fields,``Ports.fits_physical,``TranslationScope.no_uniform_page,
    ``Ports.read_after_write,``Ports.changed_order,``Ports.changed_write_width,
    ``Ports.port_little,``Ports.read_bytes_eq,``Ports.write_bytes_eq,``store_aligned,``Legacy.Endian.el0_only,``Legacy.Endian.higher_only,``Legacy.Endian.a32_only,
    ``Legacy.Condition.ordered_writes,``Legacy.Condition.conjunction_skips_right,
    ``Legacy.Condition.execution_agrees,``Legacy.bool_hoists,``Legacy.ordered_returns,``Legacy.sourceCalls_equal,``Legacy.library_bound,
    ``Legacy.assign_outer,``expression_equal,``orr_interface_equal,``DDI.mixed_add,``tick_eq,``typed_binary,``unequal_width,``binary_implements,``unary_implements] do
    let axs ← Lean.collectAxioms root
    unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "{root} has unexpected axioms: {axs}"
    logInfo m!"AXIOMS {root}: {axs}"

end AslClosure.Audit
