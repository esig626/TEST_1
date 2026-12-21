import Lean
import LeanExport.Basic

/- Check the named declaration in the compiled module, then export just its
   dependencies and the declaration itself for replay in empty environments. -/
open Lean

private def audit (mode : String) (mod decl : Name) : CoreM Unit := do
  let env ← getEnv
  unless (env.getModuleIdx? `Statement).isSome do
    throwError "The module must import Statement"
  let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "{decl} is not declared in {mod}"
  let some info := env.find? decl | throwError "Unknown declaration {decl}"
  if mode == "statement" then
    unless decl == `MinimaxTesting.MixtureTheorem && mod == `Statement do
      throwError "Expected the frozen proposition"
  else
    unless info matches .thmInfo _ do
      throwError "{decl} must be a theorem"
    if mode == "f1" then
      let [u] := info.levelParams | throwError "F1 must hold at arbitrary universe level"
      let target := mkConst `MinimaxTesting.MixtureTheorem [.param u]
      unless info.type.consumeMData == target do
        throwError "F1 must have exactly the frozen type, with no extra premises"
    else if mode != "theorem" then
      throwError "Unknown verification mode"
  let axs ← collectAxioms decl
  IO.println s!"{decl} in {mod} depends on {axs.toList}"
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Forbidden axiom {ax} in the dependencies of {decl}"

unsafe def main (args : List String) : IO Unit := do
  let [mode, mod, decl, path] := args | throw <| IO.userError "Expected mode, module, declaration and export path"
  initSearchPath (← findSysroot)
  withImportModules #[{ module := mod.toName }] {} fun env => do
    let ctx : Core.Context := { fileName := "Audit.lean", fileMap := default }
    discard <| Core.CoreM.toIO (audit mode mod.toName decl.toName) ctx { env }
    IO.FS.withFile path .write fun out =>
      IO.withStdout (.ofHandle out) (LeanExport.dumpEnv env (some [decl.toName]))
