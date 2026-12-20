import QuantRateRadialRow

/-! Bound the radial prefactor error summably. This uses the source at
one pure imaginary argument and pays for unequal block sizes by T^6. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Arc Comparison Chord
variable {R : ℝ}
namespace Radial


theorem dim_pos (a : Sample) (f : ℕ → ℕ) (i : Index a) :
    0 < ((fittedSource a f).size i:ℝ) := by
  exact_mod_cast (show 0 < (fittedSource a f).size i from fitted_size_pos a i)

theorem row_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (_ : PreparedColumn a f R) (i : Fin a.tail.length),
      let s := fittedSource a f
      ∑ k, (s.multiplicity k:ℝ) * s.traceCost R k i.succ * (∑ j, s.traceCost R k j) ≤
        18*(s.size i.succ:ℝ)^2 := by
  obtain ⟨n,H⟩ := fitted_mixed_poly 3 R hR
  obtain ⟨m,G⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨k,S⟩ := later_step_small (80000*(40*R+1)^2)
  refine ⟨m+n+k,?_⟩
  intro a hm f hf reg p l s
  let i : Index a := l.succ
  let N := (s.size i:ℝ)
  let B := (blocks a:ℝ)
  have bp : 0 < B := by
    unfold B
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  have np : 0 < N := dim_pos a f i
  have bd := Bands.sharp_rank a
  have hz := probe_bound hR
  have row (j : Index a) : entry R a f i j ≤
      (if i = j then 9*N^2 else 0) + 9*N^2/B := by
    rw [entry_eq p]
    by_cases eq : i = j
    · subst j
      rw [if_pos rfl]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have q : 80000*(40*R+1)^2*step a.M ≤ 1 := by linarith only [S a (by omega)]
      have b := (diagonal p (G a (by omega) bd f hf reg) reg l).trans q
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ 9*(N*N)) b).trans_eq (by ring)
    · rw [if_neg eq,zero_add]
      let v := ‖s.mixedPower (fun _ => 1) i (probe R) j (probe R)‖
      have vn : 0 ≤ v := norm_nonneg _
      have b : v * (Saddle.T a.M ^ 3)^2 ≤ 1/(16*B) :=
        H a (by omega) bd f hf reg (fun _ => 1) (by intros;norm_num) i _ hz j _ hz eq
      rw [← pow_mul] at b
      have e : (s.size j:ℝ) * v ≤ N * (1/B) := calc
        _ ≤ N * Saddle.T a.M ^ 6 * v :=
          mul_le_mul_of_nonneg_right (gap_size_ratio a f j i) vn
        _ = N * (v * Saddle.T a.M ^ 6) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (b.trans (one_div_le_one_div_of_le bp (by linarith))) np.le
      change 9*(N*(s.size j:ℝ))*v ≤ _
      convert mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 9*N) using 1 <;> ring
  have u : ∑ k, (s.multiplicity k:ℝ) * s.traceCost R k l.succ * (∑ j, s.traceCost R k j) =
      ∑ j, entry R a f i j := by
    simp_rw [mul_sum]
    exact sum_comm
  rw [u]
  refine (sum_le_sum fun j _ => row j).trans ?_
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  change 9*N^2 + B*(9*N^2/B) ≤ 18*N^2
  rw [mul_div_cancel₀ _ bp.ne']
  linarith

#print axioms row_uniform
end Radial
end OPAC038.Torus.Iterated.Fitted.Outside

