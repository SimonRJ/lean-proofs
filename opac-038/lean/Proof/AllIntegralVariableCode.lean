import AllIntegralBand
import AllIntegralVariableBase
import AllFlexGap

/-! Kernel-checked transport of the fitted estimates to an arbitrary
tilt scale in the logarithmic window. A new first parameter is threaded
through every affected declaration, including the structure constructor
types. The directly affected arithmetic lemmas are proved separately. -/
namespace OPAC038.ScaleLift
open Lean Tilt

def canonical (n : Name) : Name :=
  ((n.replacePrefix `OPAC038.BandCopy.OPAC038 `OPAC038).replacePrefix
    `OPAC038.Uncut.OPAC038 `OPAC038)

def dest (n : Name) : Name :=
  let u := canonical n
  if (`OPAC038).isPrefixOf u then u.replacePrefix `OPAC038 `OPAC038.Adapt
  else `OPAC038.Adapt ++ u

def candidate (n : Name) : Name :=
  let u := canonical n
  if u == ``Tilt.scale then ``Tilt.ScaleData.scale
  else if (`OPAC038.Tilt.DegreeWindow).isPrefixOf u then
    u.replacePrefix `OPAC038.Tilt.DegreeWindow `OPAC038.Tilt.Flex.Sampling
  else if (`OPAC038.Tilt.Sweep.Admissible).isPrefixOf u then
    u.replacePrefix `OPAC038.Tilt.Sweep.Admissible `OPAC038.Tilt.Flex.Admissible
  else if u == ``Tilt.Sweep.size_bracket then ``Tilt.Flex.Sweep.size_lower
  else if (`OPAC038.Tilt).isPrefixOf u then u.replacePrefix `OPAC038.Tilt `OPAC038.Tilt.Flex
  else u.replacePrefix `OPAC038 `OPAC038.Flex

def resolve (env : Environment) (n : Name) : Name :=
  let alt := candidate n
  if alt != n && env.contains alt then alt else dest n

def direct (env : Environment) (n : Name) : Bool :=
  env.contains (resolve env n)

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
    if direct env n then continue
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
    if direct env n then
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





def v : Expr := .fvar ⟨`_scale_argument⟩

def closeType (e : Expr) : Expr :=
  mkForall `σ .default (mkConst ``ScaleData) (e.abstract #[v])

def closeBody (e : Expr) : Expr :=
  mkLambda `σ .default (mkConst ``ScaleData) (e.abstract #[v])

def adjust (env : Environment) (active : NameSet) (e : Expr) : CoreM Expr := do
  let stripped := e.replace fun u =>
    if u.isAppOfArity ``And.left 3 &&
        (canonical (u.appArg!.getAppFn.constName?.getD .anonymous) == ``Tilt.Sweep.size_bracket) then some u.appArg!
    else none
  let mut cur := stripped.replace fun z =>
    match z with
    | .const n us => if active.contains n then some (mkApp (.const (resolve env n) us) v) else none
    | _ => none
  for _ in [:64] do
    let upd := cur.replace fun z =>
      match z with
      | .proj n i t => if active.contains n then some (.proj (resolve env n) i t) else none
      | _ => none
    if upd == cur then return upd
    cur := upd
  throwError "excessive projection nesting"

def copyOne (env : Environment) (active : NameSet) (ci : ConstantInfo) : CoreM Unit := do
  let n := dest ci.name
  if ci.isUnsafe || ci.isPartial then throwError "nonlogical declaration {ci.name}"
  let t := closeType (← adjust env active ci.type)
  match ci with
  | .thmInfo val =>
    let body := closeBody (← adjust env active val.value)
    addDecl (.thmDecl { val with name := n, type := t, value := body, all := [n] })
  | .defnInfo val =>
    let body := closeBody (← adjust env active val.value)
    addDecl (.defnDecl { val with name := n, type := t, value := body, all := [n] })
  | .inductInfo val =>
    unless val.all == [ci.name] do throwError "mutual inductive unsupported {ci.name}"
    let ctors ← val.ctors.mapM fun k => do
      let some (.ctorInfo c) := env.find? k | throwError "no constructor {k}"
      let ty := closeType (← adjust env active c.type)
      pure ({name := dest k, type := ty} : Constructor)
    addDecl (.inductDecl val.levelParams (val.numParams+1) [{name := n,type := t,ctors := ctors}] false)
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
    if direct env n then
      done := done.insert n
    else if active.contains n then
      let some ci := env.find? n | throwError "unknown constant {n}"
      let deps ← depends env ci
      future := future.push (ci,deps.toList.filter (fun m => active.contains m))
  logInfo m!"Rechecking {future.size} declarations at variable scale."
  for _ in [:names.size+1] do
    let mut again := #[]
    let mut changed := false
    for (ci,deps) in future do
      if deps.all (fun m => done.contains m) then
        copyOne env active ci
        done := done.insert ci.name
        changed := true
      else again := again.push (ci,deps)
    if !changed then break
    future := again
  unless future.isEmpty do throwError "cyclic dependency at {future[0]!.1.name}"
  for n in roots do
    unless done.contains n do throwError "missing result for {n}"

end OPAC038.ScaleLift
