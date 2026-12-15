import AllProfileDeformed
import AllIntegralGapUniform

/-! The slack in the local reserve can be paid on the actual
deformed reference. Use one third of the allowed error on the radial
sum and one third on the change of normalized trace. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Coupled Reduction WindowLaw Tilt.Layout
variable {γ D : ℝ} {n : ℕ} {e : ℕ → List ℕ}

theorem tight_band {ε : ℝ} (he : 0 < ε) (hγ : 0 < γ) (h1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ i : Fin (B n :: t).length, ∀ k : ℕ, 1/depth n (t.length+1) (i.val+1) ≤ (k:ℝ) →
        radialSum n t k ≤ (1+ε)*(before n t i:ℝ) := by
  filter_upwards [ready hγ h1,depth_gap hγ h1 1 1,
    v_small.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n h gap thin
  intro t p i k band
  have a := (valid h p i).1
  have rp : 1 ≤ (before n t i:ℝ) := by exact_mod_cast a.R_pos
  have b : count n t i.succ = (dim n t i:ℝ) := rfl
  have q := mul_le_mul_of_nonneg_right thin.le (Nat.cast_nonneg (α:=ℝ) (before n t i))
  have l := enough h a.wide
  have s (j : Labels n t) :
      count n t j * exp (-(k:ℝ)*depth n (t.length+1) j.val) ≤
      (if j < i.succ then count n t j else 0) +
      (if j = i.succ then count n t j else 0) + count n t j / M n := by
    have nn : 0 ≤ count n t j / M n := div_nonneg (by unfold count; positivity) h.mass.le
    rcases lt_trichotomy j i.succ with lt|eq|gt
    · rw [if_pos lt,if_neg (ne_of_lt lt),add_zero]
      exact (radial_node h t k j).trans (le_add_of_nonneg_right nn)
    · rw [if_neg (not_lt.mpr eq.ge),if_pos eq,zero_add]
      exact (radial_node h t k j).trans (le_add_of_nonneg_right nn)
    · rw [if_neg (not_lt.mpr gt.le),if_neg (ne_of_gt gt),zero_add,zero_add]
      have z := gap t p (i.val+1) j.val (by omega) gt
      rw [pow_one,one_mul] at z
      exact radial_late h i j z band
  refine (Finset.sum_le_sum (s:=univ) fun j _ => s j).trans ?_
  rw [sum_add_distrib,sum_add_distrib,earlier_count,sum_ite_eq',if_pos (mem_univ _),
    ← sum_div,total_count,b]
  linarith only [q,l,a.small,tail_count h p]


theorem tight_trace (hg : 0 < γ) (hu : γ < 1) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) (f : ℕ → ℕ), Profile n f → rejected n f = false →
      ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
      (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
      ∀ u : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n →
        0 < ‖deformed n t row f laws u k‖ ∧ ‖deformed n t row f laws u k‖ ≤ (1+tolerance γ / 3)*radialSum n t k := by
  have ep : 0 < tolerance γ/3 := by unfold tolerance; linarith only [hu]
  have eu : tolerance γ/3 < 1 := by unfold tolerance; linarith only [hg]
  filter_upwards [trace_small hg hu hd ep] with n h
  intro t p row f hf ok laws _ supp u bu k _ _
  have rp := radial_positive n t k
  rw [deformed,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  split
  next hk =>
    let x := (source n t row f).P laws u ⟨k,hk⟩
    have d : ‖x - 1‖ ≤ tolerance γ/3 := h t p row f hf ok laws supp u bu ⟨k,hk⟩
    have b := abs_le.mp ((abs_norm_sub_norm_le x 1).trans d)
    rw [norm_one] at b
    have pos : 0 < ‖x‖ := by linarith only [eu,b.1]
    refine ⟨mul_pos rp pos,?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [b.2] : ‖x‖ ≤ 1+tolerance γ/3) rp.le
  next =>
    rw [norm_one,mul_one]
    exact ⟨rp,le_mul_of_one_le_left rp.le (by linarith only [ep])⟩


theorem prefix_room {t : List ℕ} (h : Ready γ n) (p : Chain γ n (N n+B n) t)
    (i : Fin (B n :: t).length) :
    (before n t i : ℝ)^2 ≤ M n / Limit.alpha := by
  have a := (valid h p i).1
  have q := pow_le_pow_left₀ (by positivity) a.below.le 2
  rw [goal,c,mul_pow] at q
  change _ ≤ √(γ / Limit.alpha) ^ 2 * √(M n) ^ 2 at q
  rw [sq_sqrt (div_pos h.pos Limit.alpha_pos).le,sq_sqrt h.mass.le] at q
  refine q.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left h.mass.le h.small.le) Limit.alpha_pos.le

#print axioms tight_band
#print axioms tight_trace
#print axioms prefix_room
end OPAC038.AllScale
