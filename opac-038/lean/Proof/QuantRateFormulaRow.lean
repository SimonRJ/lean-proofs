import QuantAngularSaved

/-! Recover each actual height and trace power in physical order,
without losing the phase of a possibly vanishing product. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Formula
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem prod_names (a : Sample) (F : NameAt a → ℂ) :
    ∏ k, F (physicalLabel a k) = ∏ i, ∏ v, F ⟨i,v⟩ := by
  have h := Equiv.prod_comp (physicalEquiv a) F
  rw [Fintype.prod_sigma] at h
  exact h

theorem position (a : Sample) (k : Fin (WindowLaw.rank a.row)) :
    (a.ks.take (physicalLabel a k).1.val).sum + (physicalLabel a k).2.val = k.val := by
  by_cases h : k.val < topDim a + 1
  · let l : Fin (topDim a+1) := ⟨k.val,h⟩
    have hk : k = Spin.left (rank_eq a) l := rfl
    rw [hk,physicalLabel_left]
    change 0 + l.val = l.val
    exact Nat.zero_add _
  · let l : Fin (tail a) := ⟨k.val - (topDim a+1),by have := rank_eq a; omega⟩
    have hk : k = Spin.right (rank_eq a) l := Fin.ext (Nat.add_sub_of_le (le_of_not_gt h)).symm
    rw [hk,physicalLabel_right]
    have e : (a.tail.take (byBlock a l).1.val).sum + (byBlock a l).2.val = l.val :=
      congrArg Fin.val ((byBlock a).symm_apply_apply l)
    change (N a + (a.tail.take (byBlock a l).1.val).sum) + (byBlock a l).2.val =
      topDim a + 1 + l.val
    rw [add_assoc,e,dim_top]

theorem slot (a : Sample) (k : Fin (WindowLaw.rank a.row)) :
    OPAC038.Pivot.slot a.ks k.val = (physicalLabel a k).1.val := by
  have h := (slot_take a.ks (physicalLabel a k).1 (physicalLabel a k).2.val
    (physicalLabel a k).2.isLt).2
  rw [position] at h
  exact h

theorem index_height {e : Exp} {s : ℕ} {ks : List ℕ} (same : matchesAt e s ks)
    (i : Fin ks.length) (v : Fin (ks.get i)) :
    e (s+(ks.take i.val).sum + v.val) = e (s+(ks.take i.val).sum) := by
  induction ks generalizing s with
  | nil => exact Fin.elim0 i
  | cons b t ih =>
    rw [matchesAt] at same
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,List.take_zero,List.sum_nil,Nat.add_zero]
      exact same.1 _ (Nat.le_add_right _ _) (Nat.add_lt_add_left v.isLt _)
    | succ i =>
      simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,← Nat.add_assoc]
      exact ih same.2 i v

theorem height (a : Sample) (f : ℕ → ℕ) (k : Fin (WindowLaw.rank a.row)) :
    target a.row k = ((fittedSource a f).height (physicalLabel a k).1:ℤ) := by
  have h := index_height a.same (physicalLabel a k).1 (physicalLabel a k).2
  rw [zero_add,position] at h
  exact h

variable (ρ : Radii) (x : T (WindowLaw.rank a.row)) (V : NodeList a)

def Matches : Prop :=
  ∀ k, Damping.node ρ x k = V (physicalLabel a k).1 (physicalLabel a k).2

theorem wave_negative {r : ℕ} (ρ : Radii) (x : T r) (k : Fin r) (p : ℕ) :
    wave ρ k (-(p:ℤ)) x = (Damping.node ρ x k ^ p)⁻¹ := by
  rw [← Damping.natural_wave]
  apply eq_inv_of_mul_eq_one_left
  rw [← wave_add,neg_add_cancel]
  simp [wave,k.isLt]

theorem mon_eq (f : ℕ → ℕ) (h : Matches ρ x V) :
    mon ρ (target a.row) x = ∏ i, ∏ v, (V i v ^ (fittedSource a f).height i)⁻¹ := by
  rw [mon,← prod_names a (fun q => (V q.1 q.2 ^ (fittedSource a f).height q.1)⁻¹)]
  refine prod_congr rfl fun k _ => ?_
  rw [height a f,wave_negative,h k]

theorem trace_eq (h : Matches ρ x V) (k : ℕ) :
    S ρ k x = ∑ i, ∑ v, V i v ^ k := by
  rw [Spread.sum_form]
  simp only [Damping.natural_wave,h _]
  exact physical_sum a (fun q => V q.1 q.2 ^ k)

theorem high_eq (f : ℕ → ℕ) (l : ℕ) :
    highProduct ρ f l x = ∏ k ∈ Ico 2 (l+2), S ρ k x ^ (f k) := by
  induction l with
  | zero => simp [highProduct]
  | succ l ih =>
    rw [highProduct,ih,show l+1+2=l+2+1 by omega,
      prod_Ico_succ_top (by omega : 2 ≤ l+2),mul_comm]

theorem powers_eq (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (h : Matches ρ x V) :
    (S ρ 1 x)^(f 1-1) * highProduct ρ f (a.n-1) x =
      ∏ p : ↥(powers a f), (∑ i, ∑ v, V i v ^ p.val)^(fittedSource a f).multiplicity p := by
  obtain ⟨hn,_⟩ := Combined.cutoff_disjoint a.S.toSampling
  let B (k : ℕ) := S ρ k x ^ Sweep.cycles f k
  have t : ∏ k ∈ powers a f, B k = ∏ k ∈ Ico 1 (a.n+1), B k := by
    apply prod_subset
    · intro k hk
      obtain ⟨lo,ne⟩ := (powers_iff reg k).mp hk
      refine mem_Ico.mpr ⟨lo,?_⟩
      by_contra! bad
      simp [Sweep.cycles,hf.2.1 k (by omega)] at ne
    · intro k hk hn'
      have z := (mem_Ico.mp hk).1
      rw [powers_iff reg] at hn'
      have e : Sweep.cycles f k = 0 := by omega
      simp [B,e]
  have t' : ∏ p : ↥(powers a f), (∑ i, ∑ v, V i v ^ p.val)^(fittedSource a f).multiplicity p =
      ∏ k ∈ powers a f, B k := by
    rw [← prod_coe_sort (powers a f) B]
    apply prod_congr rfl
    intro p _
    unfold B
    rw [trace_eq ρ x V h]
    rfl
  rw [t',t,high_eq,show a.n-1+2=a.n+1 by omega,
    ← prod_Ico_consecutive _ (by decide : 1 ≤ 2) (by omega : 2 ≤ a.n+1),
    show Ico 1 2 = ({1} : Finset ℕ) by decide,prod_singleton]
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    have d := (mem_Ico.mp hk).1
    simp [B,Sweep.cycles,show k ≠ 1 by omega]

#print axioms mon_eq
#print axioms powers_eq
end OPAC038.Torus.Iterated.Fitted.Outside.Formula
