import EarlyReturn.Machine
import EarlyReturn.Traces
import EarlyReturn.ACL
import EarlyReturn.Typing
import EarlyReturn.Dialects
import Lean
open Lean Elab Command

private partial def reachable (env : Environment) (nodes : List Name) (seen : NameSet) : NameSet :=
  match nodes with
  | [] => seen
  | n::rest =>
    if seen.contains n then reachable env rest seen
    else
      let children := match env.find? n with
        | some ci => match ci.value? true with | some e => e.getUsedConstants.toList | none => []
        | none => []
      reachable env (children ++ rest) (seen.insert n)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 18000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  for (root,targets) in [(``EarlyReturn.tick,[``EarlyReturn.Consumer.run,``EarlyReturn.Consumer.returned,``EarlyReturn.interpreted,
       ``EarlyReturn.Control.run,``EarlyReturn.Control.named,``EarlyReturn.Control.bind,``EarlyReturn.Input.published,``EarlyReturn.original,``EarlyReturn.Input.statements,``EarlyReturn.Input.sequence]),
      (``EarlyReturn.Traces.every_prefix,[``EarlyReturn.Inventory.site_graph,``EarlyReturn.Graphs.projection]),
      (``EarlyReturn.Inventory.independently_typed_site,[``EarlyReturn.Inventory.site_typing,``EarlyReturn.Typing.partition]),
      (``EarlyReturn.Dialects.literal_bare,[``EarlyReturn.Dialects.parsed,``EarlyReturn.Typing.source_rules,``EarlyReturn.Input.emptyFunction]),
      (``EarlyReturn.Inventory.independent_site,[``EarlyReturn.Inventory.entries,``EarlyReturn.sourced]),
      (``EarlyReturn.Inventory.site_graph,[``EarlyReturn.Graphs.projection,``EarlyReturn.Input.returnWrites]),
      (``EarlyReturn.Inventory.site_typing,[``EarlyReturn.Inventory.entries,``EarlyReturn.Typing.partition]),
      (``EarlyReturn.Inventory.census_site,[``EarlyReturn.Inventory.entries,``EarlyReturn.sourced]),
      (``EarlyReturn.ACL.sequential,[``EarlyReturn.ACL.loaded,``BinaryLCM.LanguageReference.Lisp.stmtCases]),
      (``EarlyReturn.Typing.partition,[``EarlyReturn.Typing.source_rules,``EarlyReturn.Input.publishedTypes]),
      (``EarlyReturn.sourced,[``EarlyReturn.bindings,``EarlyReturn.exact_return,``EarlyReturn.operands_iff]),
      (``EarlyReturn.first_returns,[``EarlyReturn.Consumer.run_agrees,``EarlyReturn.Consumer.returned_eq,``AslClosure.Ports.Pages.first_returns])] do
    let found := reachable env [root] {}
    for target in targets do
      unless found.contains target do throwError "missing {root} -> {target}"
      logInfo m!"VALUE {root} -> {target}"
  for n in [``EarlyReturn.bindings,``EarlyReturn.operands_iff,``EarlyReturn.sourced,``EarlyReturn.exits,
      ``EarlyReturn.Traces.every_prefix,``EarlyReturn.Traces.raw_rejects,``EarlyReturn.Inventory.independently_typed_site,``EarlyReturn.Dialects.literal_bare,``EarlyReturn.Dialects.grouped_pair,``EarlyReturn.Inventory.independent_site,``EarlyReturn.Inventory.site_graph,``EarlyReturn.Graphs.rules_loaded,``EarlyReturn.Graphs.contents,``EarlyReturn.Graphs.projection,
      ``EarlyReturn.Inventory.census_site,``EarlyReturn.Inventory.dynamic_site,``EarlyReturn.Inventory.site_typing,``EarlyReturn.Control.function_eq,``EarlyReturn.Inventory.reached_totals,
      ``EarlyReturn.ACL.sequential,``EarlyReturn.ACL.tuple_disagreement,``EarlyReturn.Typing.partition,``EarlyReturn.Typing.typed_empty_tuple,
      ``EarlyReturn.call_outcomes,``EarlyReturn.Consumer.run_function,``EarlyReturn.tick_eq,``EarlyReturn.first_returns] do
    let axs ← collectAxioms n
    unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms for {n}: {axs}"
    logInfo m!"AXIOMS {n}: {axs}"
