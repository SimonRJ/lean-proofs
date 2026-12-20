import SpinWeight

/-!
# The coordinate order matching the actual row
An arbitrary bijection from suffix labels to block coordinates need not
preserve repeated rows. The offsets below respect every block boundary.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

open OPAC038.Pivot

theorem slot_take (ks : List ℕ) (i : Fin ks.length) (k : ℕ)
    (hk : k < ks.get i) :
    (ks.take i.val).sum + k < ks.sum ∧
    slot ks ((ks.take i.val).sum + k) = i.val := by
  induction ks with
  | nil => exact Fin.elim0 i
  | cons u ks ih =>
    cases i using Fin.cases with
    | zero =>
      change k < u at hk
      simp [slot,hk]
      omega
    | succ i =>
      have h := ih i hk
      simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,slot]
      rw [add_assoc,if_neg (by omega),Nat.add_sub_cancel_left,h.2]
      omega

variable (a : Sample)
theorem suffix_size (i : Fin a.tail.length) : laterDim a i = a.tail.get i := by
  have ne : i.succ ≠ first a := Fin.succ_ne_zero _
  rw [laterDim,dim,if_neg ne,Nat.sub_zero]
  rfl

theorem tail_sum : a.tail.sum = tail a := by
  have l : N a + a.tail.sum = rank a.row := a.len
  unfold tail
  omega

def locate (u : Key (laterDim a)) : Fin (tail a) :=
  ⟨(a.tail.take u.1.val).sum + u.2.val,by
    rw [← tail_sum]
    exact (slot_take a.tail u.1 u.2.val ((suffix_size a u.1) ▸ u.2.isLt)).1⟩

theorem slot_locate (u : Key (laterDim a)) :
    slot a.tail (locate a u) = u.1.val :=
  (slot_take a.tail u.1 u.2.val ((suffix_size a u.1) ▸ u.2.isLt)).2

theorem locate_injective : Function.Injective (locate a) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have e : i.val = j.val := by
    exact (slot_locate a ⟨i,u⟩).symm.trans ((congrArg (fun z : Fin (tail a) =>
       slot a.tail z) h).trans (slot_locate a ⟨j,v⟩))
  obtain rfl := Fin.ext e
  have z := congrArg Fin.val h
  change (a.tail.take i.val).sum + u.val = (a.tail.take i.val).sum + v.val at z
  rw [Fin.ext (Nat.add_left_cancel z)]

def byBlock : Fin (tail a) ≃ Key (laterDim a) :=
  (Equiv.ofBijective (locate a) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨locate_injective a, (later_count a).trans (Fintype.card_fin _).symm⟩)).symm

theorem block_slot (b : Fin (tail a)) :
    slot a.ks (N a + b.val) = ((byBlock a b).1.val + 1) := by
  have e : locate a (byBlock a b) = b := (byBlock a).symm_apply_apply b
  have h := slot_locate a (byBlock a b)
  rw [e] at h
  change slot (N a :: a.tail) _ = _
  rw [slot,if_neg (by omega),Nat.add_sub_cancel_left,h]

theorem coords_first (e : Fin (tail a) ≃ Key (laterDim a))
    (x : Coord a (first a)) (y : Fin (tail a) → ℝ) :
    (coords a e).symm (x,y) (first a) = x := by
  have h := (coords a e).apply_symm_apply (x,y)
  have z := congrArg Prod.fst h
  change (splitBlocks a ((coords a e).symm (x,y))).1 = x at z
  rw [splitBlocks_apply] at z
  exact z

theorem coords_rest (e : Fin (tail a) ≃ Key (laterDim a))
    (x : Coord a (first a)) (y : Fin (tail a) → ℝ)
    (i : Fin a.tail.length) (v : Fin (laterDim a i)) :
    (coords a e).symm (x,y) i.succ v = y (e.symm ⟨i,v⟩) := by
  have h := (coords a e).apply_symm_apply (x,y)
  have z := congrArg Prod.snd h
  let Z := (coords a e).symm (x,y)
  change flatten (laterDim a) e ((splitBlocks a Z).2) = y at z
  rw [splitBlocks_apply] at z
  have u := congrArg (flatten (laterDim a) e).symm z
  rw [MeasurableEquiv.symm_apply_apply] at u
  exact congrFun (congrArg (fun g : Points (laterDim a) => g i) u) v

#print axioms slot_take
#print axioms block_slot
#print axioms coords_rest
end OPAC038.Torus.Iterated.Fitted.Spin
