import Lean
import Lean.Replay
open Lean

/-! Recheck the project constants against the upstream environment.
    Modules must be given in import order, one name per line. -/

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let file := args.headD "modules.txt"
  let names := ((← IO.FS.readFile file).splitOn "\n").map String.trim |>.filter (· != "")
  if names.isEmpty then throw (IO.userError "No project modules")
  let mut upstream : NameSet := {}
  let mut seen : NameSet := {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut skipped := 0
  for name in names do
    let n := name.toName
    let (data, _) ← readModuleData (← findOLean n)
    for dep in data.imports do
      unless dep.runtimeOnly || seen.contains dep.module do
        unless [`Init, `Std, `Mathlib, `Lean].any (fun p => p.isPrefixOf dep.module) do
          throw (IO.userError s!"Unlisted prerequisite {dep.module} of {n}")
        upstream := upstream.insert dep.module
    seen := seen.insert n
    for info in data.constants do
      if info.isUnsafe || info.isPartial then
        skipped := skipped + 1
        continue
      if info.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Placeholder in {info.name}")
      match info with
      | .axiomInfo _ => throw (IO.userError s!"Project axiom {info.name}")
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      cs := cs.insert info.name info
  IO.println s!"Project modules {names.length}, safe constants {cs.size}, theorem entries {thms}, skipped partial or unsafe declarations {skipped}"
  let deps : Array Import := upstream.toList.toArray.map (fun n => {module := n})
  let env ← importModules deps {}
  for (key, _) in cs do
    if env.contains key then throw (IO.userError s!"Already in base {key}")
  for key in [`OPAC038.unbounded_irreducible, `OPAC038.unbounded_margin, `OPAC038.unbounded_miller, `OPAC038.unbounded_parity_standard, `OPAC038.eventual_raw_and_miller, `OPAC038.eventual_nonlinear_parity, `OPAC038.eventual_trace_limits] do
    let some ci := cs[key]? | throw (IO.userError s!"No declaration {key}")
    for ref in ci.type.getUsedConstants do
      unless env.contains ref do throw (IO.userError s!"Project symbol {ref} in type of {key}")
    IO.println s!"Statement of {key} uses only upstream symbols."
  IO.println "Replaying all safe declarations through the Lean kernel."
  let out ← Lean.Environment.replay cs env
  for (key, _) in cs do
    unless out.contains key do throw (IO.userError s!"Missing {key}")
  IO.println "PASS. All listed safe declarations replayed. No project axiom or sorryAx."
