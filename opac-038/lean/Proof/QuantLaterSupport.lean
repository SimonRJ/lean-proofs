import QuantScalar

/-! The active powers indexed in the gradient and the initial frequency
segment in the Abel calculation give exactly the same ideal moment. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

theorem ideal_support {a : Sample} {f : ℕ → ℕ} (reg : Sweep.Regular (index a.u) a.M f)
    (p d : ℝ) {r : ℕ} (hr : r=1 ∨ r=2) (N : ℕ) (hN : Moments.cutoff (index a.u) ≤ N) :
    let s := fittedSource a f
    (∑ k, (s.multiplicity k:ℝ)*frac p ((s.frequency k:ℝ)*d)*((s.frequency k:ℝ)*d)^r) =
      ∑ k ∈ range N, ((d*((k:ℝ)+1))^(r-1) * frac p (d*((k:ℝ)+1))) *
        (d*(((k:ℝ)+1) * Sweep.cycles f (k+1))) := by
  let v := fun i : ℕ => (Sweep.cycles f i:ℝ)*frac p ((i:ℝ)*d)*((i:ℝ)*d)^r
  have sub : powers a f ⊆ Ico 1 (N+1) := by
    intro k hk
    have b := mem_Icc.mp (mem_filter.mp hk).1
    exact mem_Ico.mpr ⟨b.1,Nat.lt_succ_of_le (b.2.trans hN)⟩
  have eq : ∑ i ∈ powers a f, v i = ∑ i ∈ Ico 1 (N+1), v i := by
    refine Finset.sum_subset sub ?_
    intro i hi hu
    have h : Sweep.cycles f i = 0 := by
      by_contra! z
      exact hu ((powers_iff reg i).mpr ⟨(mem_Ico.mp hi).1,Nat.pos_of_ne_zero z⟩)
    simp only [v,h,Nat.cast_zero,zero_mul]
  refine (sum_attach (powers a f) v).trans (eq.trans ?_)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i _
  unfold v
  rw [add_comm 1 i,Nat.cast_succ,mul_comm ((i:ℝ)+1) d]
  rcases hr with rfl|rfl <;> norm_num <;> ring

#print axioms ideal_support
end OPAC038.Torus.Iterated.Fitted.Outside

