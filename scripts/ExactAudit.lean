import Lean
import LeanExport.Basic

/- Verification entry point for the exact series question. The proposition,
   an explicit recipe's correctness, a resolution and a supporting theorem
   are separate checks. Export the chosen roots and all their dependencies. -/
open Lean

private def audit (mode : String) (mod decl : Name) : CoreM Unit := do
  let env ← getEnv
  let some base := env.getModuleIdx? `Statement.Exact
    | throwError "The proof must import Statement.Exact"
  for defName in [`MinimaxTesting.Exact.Target, `MinimaxTesting.Exact.Impossible,
                  `MinimaxTesting.Exact.Realises] do
    unless env.getModuleIdxFor? defName == some base do
      throwError "Wrong module for {defName}"
  let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "{decl} is not declared in {mod}"
  let some info := env.find? decl | throwError "Unknown declaration {decl}"
  if mode == "statement" then
    unless mod == `Statement.Exact &&
        [`MinimaxTesting.Exact.Target, `MinimaxTesting.Exact.Impossible].contains decl do
      throwError "Expected a frozen proposition"
    unless info.type == mkSort .zero do throwError "{decl} must be a proposition"
  else
    unless info matches .thmInfo _ do throwError "{decl} must be a theorem"
    if mode != "theorem" then
      let [u] := info.levelParams | throwError "Expected one arbitrary universe level"
      let ty := info.type.consumeMData
      if mode == "witness" then
        let .app f (.const recipe []) := ty
          | throwError "Expected Realises applied to a named closed recipe"
        unless f == mkConst `MinimaxTesting.Exact.Realises [.param u] do
          throwError "Expected the exact Realises type"
        let some (.defnInfo _) := env.find? recipe
          | throwError "The recipe must be a named definition"
        IO.println s!"Inspect the construction of {recipe} independently."
      else
        let target ← match mode with
          | "positive" => pure `MinimaxTesting.Exact.Target
          | "negative" => pure `MinimaxTesting.Exact.Impossible
          | _ => throwError "Unknown verification mode"
        unless ty == mkConst target [.param u] do
          throwError "Expected exactly {target} with no additional assumptions"
  let axs ← collectAxioms decl
  IO.println s!"{decl} in {mod} depends on {axs.toList}"
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Forbidden axiom {ax} in the dependencies of {decl}"

unsafe def main (args : List String) : IO Unit := do
  let [mode, mod, decl, path] := args
    | throw <| IO.userError "Expected mode, module, declaration and export path"
  let roots := if mode == "statement" then
      [`MinimaxTesting.Exact.Target, `MinimaxTesting.Exact.Impossible]
    else [decl.toName]
  initSearchPath (← findSysroot)
  withImportModules #[{ module := mod.toName }] {} fun env => do
    let ctx : Core.Context := { fileName := "ExactAudit.lean", fileMap := default }
    for root in roots do
      discard <| Core.CoreM.toIO (audit mode mod.toName root) ctx { env }
    IO.FS.withFile path .write fun out =>
      IO.withStdout (.ofHandle out) (LeanExport.dumpEnv env (some roots))
