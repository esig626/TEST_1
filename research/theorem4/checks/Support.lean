import Lean

/-! Additional individual origin, type and transitive axiom checks. The frozen
verdict checker still produces the export replayed by the two kernels. -/
open Lean

def checkItem (mod decl : Name) : CoreM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "Incorrect origin for {decl}"
  let some (.thmInfo th) := env.find? decl | throwError "Expected theorem {decl}"
  let axs ← collectAxioms decl
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Forbidden axiom {ax} for {decl}"
  let ty ← Meta.MetaM.run' (Meta.ppExpr th.type)
  IO.println (Json.mkObj [
    ("module", toJson mod.toString), ("theorem", toJson decl.toString),
    ("universes", toJson (th.levelParams.map Name.toString)),
    ("type", toJson ty.pretty), ("axioms", toJson (axs.toList.map Name.toString))]).compress

unsafe def main (args : List String) : IO Unit := do
  let [roster] := args | throw <| IO.userError "expected origin roster"
  let lines := (← IO.FS.readFile roster).splitOn "\n"
  initSearchPath (← findSysroot)
  withImportModules #[{module := `Statement.Theorem4.Result}] {} fun env => do
    let ctx : Core.Context := {fileName := "Support.lean", fileMap := default}
    let mut st : Core.State := {env}
    for line in lines do
      if line.isEmpty then continue
      let [mod,decl] := line.splitOn " " | throw <| IO.userError "bad roster line"
      let (_,st') ← Core.CoreM.toIO (checkItem mod.toName decl.toName) ctx st
      st := st'
