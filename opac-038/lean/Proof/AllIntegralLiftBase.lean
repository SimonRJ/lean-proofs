import Lean
import CofinalProducts

/-! Reuse the contour proofs with a strictly weaker regularity test.
Only proof terms and transparent definitions are copied. Each copy is a
new declaration checked by Lean's normal declaration checker. -/
namespace OPAC038.Tilt.Sweep
open Growth Singletons Layout WindowLaw Torus.Dominance Reduction

structure Admissible (d M : ℕ) (f : ℕ → ℕ) : Prop where
  singleton : 1 ≤ f 1
  estimates : Estimates d f
  paid : Paid M f
  product : Pairs.ProductBound M f

theorem Regular.admissible {d M : ℕ} {f : ℕ → ℕ} (h : Regular d M f) :
    Admissible d M f := ⟨h.singleton.1,h.estimates,h.paid,h.product⟩
end OPAC038.Tilt.Sweep

namespace OPAC038.ContourLift
open Lean

def base : Name := ``OPAC038.Tilt.Sweep.Regular
def target : Name := ``OPAC038.Tilt.Sweep.Admissible

def direct (n : Name) : Bool :=
  n == base || n == ``Tilt.Sweep.Regular.estimates || n == ``Tilt.Sweep.Regular.singleton ||
    n == ``Tilt.Sweep.Regular.paid || n == ``Tilt.Sweep.Regular.product

def newName (n : Name) : Name :=
  if direct n then n.replacePrefix base target else `OPAC038.Uncut ++ n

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

def fromSingleton (e : Expr) : Bool :=
  e.isAppOf ``Tilt.Sweep.Regular.singleton ||
    match e with
    | .proj n i _ => n == base && i == 0
    | _ => false

/-- The old positive singleton proof is obtained by projecting the first
component of a conjunction. The weaker structure stores it directly. -/
def adjust (active : NameSet) (e : Expr) : Expr :=
  let stripped := e.replace fun u =>
    if u.isAppOfArity ``And.left 3 && fromSingleton u.appArg! then some u.appArg!
    else match u with
      | .proj `And 0 t => if fromSingleton t then some t else none
      | _ => none
  stripped.replace fun u =>
    match u with
    | .const n us => if active.contains n then some (.const (newName n) us) else none
    | _ => none

def copyOne (active : NameSet) (ci : ConstantInfo) : CoreM Unit := do
  let n := newName ci.name
  if ci.isUnsafe || ci.isPartial then throwError "nonlogical declaration {ci.name}"
  match ci with
  | .thmInfo v =>
    addDecl (.thmDecl { v with name := n, type := adjust active v.type, value := adjust active v.value, all := [n] })
  | .defnInfo v =>
    addDecl (.defnDecl { v with name := n, type := adjust active v.type, value := adjust active v.value, all := [n] })
  | _ => throwError "unsupported declaration {ci.name}"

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
      future := future.push (ci,ci.getUsedConstantsAsSet.toList.filter (fun m => active.contains m))
  logInfo m!"Rechecking {future.size} declarations with the upper singleton cut removed."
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
  unless future.isEmpty do throwError "cyclic dependency"
  for n in roots do
    unless done.contains n do throwError "missing result for {n}"

end OPAC038.ContourLift
