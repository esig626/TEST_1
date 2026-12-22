import Lean
import LeanExport.Basic

/- Separate statement and result gates for the converse of Theorem 4.
   Export the very declaration whose origin, type and dependencies were audited. -/
open Lean

private def checkDeclaration (mode : String) (mod decl : Name) : CoreM Unit := do
  let env ← getEnv
  let targetModule := `Statement.Theorem4.Target
  let targetName := `MinimaxTesting.Theorem4.Target
  let some origin := env.getModuleIdx? targetModule | throwError "Import the frozen target"
  unless env.getModuleIdxFor? targetName == some origin do
    throwError "Wrong origin for the frozen target"
  let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "{decl} is not declared in {mod}"
  let some info := env.find? decl | throwError "Unknown declaration {decl}"
  let [u] := info.levelParams | throwError "Expected exactly one arbitrary universe"
  if mode == "statement" then
    unless mod == targetModule && decl == targetName && info.type.consumeMData == mkSort .zero do
      throwError "Expected the frozen proposition only"
    unless info matches .defnInfo _ do
      throwError "The statement must be a definition"
  else
    unless info matches .thmInfo _ do
      throwError "Only a theorem may be submitted"
    unless mode == "proof" || mode == "disproof" do
      throwError "Invalid result mode"
    let target := mkConst targetName [.param u]
    let expected := if mode == "proof" then target else mkApp (mkConst ``Not) target
    unless info.type.consumeMData == expected do
      throwError "Wrong type. Expected exactly {expected}, with no extra premises"
  let axs ← collectAxioms decl
  IO.println s!"{mode}: {decl} in {mod} depends on {axs.toList}"
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Forbidden axiom {ax} in dependencies of {decl}"

unsafe def main (args : List String) : IO Unit := do
  let [mode, mod, decl, path] := args | throw <| IO.userError "Expected mode, module, declaration, export path"
  initSearchPath (← findSysroot)
  withImportModules #[{ module := mod.toName }] {} fun env => do
    let ctx : Core.Context := { fileName := "Theorem4Audit.lean", fileMap := default }
    discard <| Core.CoreM.toIO (checkDeclaration mode mod.toName decl.toName) ctx { env }
    IO.FS.withFile path .write fun out =>
      IO.withStdout (.ofHandle out) (LeanExport.dumpEnv env (some [decl.toName]))
