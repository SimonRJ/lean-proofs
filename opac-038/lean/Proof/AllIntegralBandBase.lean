import AllIntegralLiftBase

/-! A degree window contains arithmetic bounds only. In particular
there is no hypothesis about counts of exceptional profiles. -/
namespace OPAC038.Tilt
open PartitionTail

structure DegreeWindow (d n M : ℕ) : Prop where
  big : 64 ≤ d
  banded : band (scale d) n
  scaleLower : scale d ≤ 5*M
  scaleUpper : M ≤ 4*scale d
  large : threshold ≤ M
  lowerSquare : M*M ≤ n+M
  upperSquare : n ≤ M*M+M

theorem DegreeWindow.window {d n M : ℕ} (s : DegreeWindow d n M) : DegreeWindow d n M := s
end OPAC038.Tilt

namespace OPAC038.BandLift
open Lean

def direct (n : Name) : Bool :=
  n == ``Tilt.Sampling || n == ``Tilt.Sampling.big || n == ``Tilt.Sampling.banded ||
    n == ``Tilt.Sampling.scaleLower || n == ``Tilt.Sampling.scaleUpper ||
    n == ``Tilt.Sampling.large || n == ``Tilt.Sampling.lowerSquare ||
    n == ``Tilt.Sampling.upperSquare || n == ``Tilt.Sweep.Joint ||
    n == ``Tilt.Sweep.Joint.toSampling

def newName (n : Name) : Name :=
  if n == ``Tilt.Sweep.Joint then ``Tilt.DegreeWindow
  else if n == ``Tilt.Sweep.Joint.toSampling then ``Tilt.DegreeWindow.window
  else if direct n then n.replacePrefix ``Tilt.Sampling ``Tilt.DegreeWindow
  else `OPAC038.BandCopy ++ n

def inSource (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.isAtomic && m != `Mathlib && m != `Lean && m != `Std && m != `Init

/-- Collect the transitive dependency graph from the requested endpoint. -/
def closure (env : Environment) (roots : List Name) : CoreM (Array Name) := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut out := #[]
  for _ in [:2000000] do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || !inSource env n then continue
    seen := seen.insert n
    out := out.push n
    if direct n then continue
    let some ci := env.find? n | throwError "unknown dependency {n}"
    for m in ci.getUsedConstantsAsSet do
      if !seen.contains m && inSource env m then todo := m :: todo
  unless todo.isEmpty do throwError "dependency graph too large"
  return out

/-- Theorems whose full types are independent of the regularity test
can be referenced unchanged, regardless of their original proof terms. -/
def relevant (ci : ConstantInfo) : NameSet :=
  if ci.isTheorem then ci.type.getUsedConstantsAsSet else ci.getUsedConstantsAsSet

def affected (env : Environment) (names : Array Name) : CoreM NameSet := do
  let mut active : NameSet := {}
  let mut future := #[]
  for n in names do
    if direct n then
      active := active.insert n
    else
      let some ci := env.find? n | throwError "unknown source {n}"
      future := future.push (n,relevant ci)
  for _ in [:names.size+1] do
    let mut again := #[]
    let mut changed := false
    for (n,deps) in future do
      if deps.toList.any (fun m => active.contains m) then
        active := active.insert n
        changed := true
      else again := again.push (n,deps)
    if !changed then break
    future := again
  return active



def adjust (active : NameSet) (e : Expr) : CoreM Expr := do
  let mut cur := e.replace fun z =>
    match z with
    | .const n us => if active.contains n then some (.const (newName n) us) else none
    | _ => none
  for _ in [:64] do
    let upd := cur.replace fun z =>
      match z with
      | .proj n i t => if active.contains n then some (.proj (newName n) i t) else none
      | _ => none
    if upd == cur then return upd
    cur := upd
  throwError "excessive projection nesting"

def copyOne (active : NameSet) (ci : ConstantInfo) : CoreM Unit := do
  let n := newName ci.name
  if ci.isUnsafe || ci.isPartial then throwError "nonlogical declaration {ci.name}"
  let t ← adjust active ci.type
  match ci with
  | .thmInfo v =>
    let body ← adjust active v.value
    addDecl (.thmDecl { v with name := n, type := t, value := body, all := [n] })
  | .defnInfo v =>
    let body ← adjust active v.value
    addDecl (.defnDecl { v with name := n, type := t, value := body, all := [n] })
  | .inductInfo v =>
    unless v.all == [ci.name] do throwError "mutual inductive unsupported {ci.name}"
    let ctors ← v.ctors.mapM fun k => do
      let some (.ctorInfo c) := (← getEnv).find? k | throwError "no constructor {k}"
      let ty ← adjust active c.type
      pure ({name := newName k, type := ty} : Constructor)
    addDecl (.inductDecl v.levelParams v.numParams [{name := n,type := t,ctors := ctors}] false)
  | .ctorInfo _ | .recInfo _ =>
    unless (← getEnv).contains n do throwError "missing inductive component {n}"
  | _ => throwError "unsupported declaration {ci.name}"

/-- A structure and its constructor declarations must be inserted together.
Other references are replayed strictly after their dependencies. -/
def depends (env : Environment) (ci : ConstantInfo) : CoreM NameSet := do
  match ci with
  | .inductInfo v =>
    let mut deps := ci.type.getUsedConstantsAsSet
    for k in v.ctors do
      let some c := env.find? k | throwError "missing constructor {k}"
      deps := deps ++ c.type.getUsedConstantsAsSet
    return deps.erase ci.name
  | .ctorInfo v => return ({} : NameSet).insert v.induct
  | .recInfo v => return .ofList v.all
  | _ => return ci.getUsedConstantsAsSet

def transport (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let names ← closure env roots
  let active ← affected env names
  let mut done : NameSet := {}
  let mut future := #[]
  for n in names do
    if direct n then
      done := done.insert n
    else if active.contains n then
      let some ci := env.find? n | throwError "unknown constant {n}"
      let deps ← depends env ci
      future := future.push (ci,deps.toList.filter (fun m => active.contains m))
  logInfo m!"Rechecking {future.size} declarations on arithmetic degree windows."
  for _ in [:names.size+1] do
    let mut again := #[]
    let mut changed := false
    for (ci,deps) in future do
      if deps.all (fun m => done.contains m) then
        copyOne active ci
        done := done.insert ci.name
        changed := true
      else again := again.push (ci,deps)
    if !changed then break
    future := again
  unless future.isEmpty do throwError "cyclic dependency at {future[0]!.1.name}"
  for n in roots do
    unless done.contains n do throwError "missing result for {n}"

end OPAC038.BandLift
