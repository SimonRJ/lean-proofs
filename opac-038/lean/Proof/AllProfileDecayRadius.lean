import AllScaleSource

/-! Aligned radial denominator, including frequencies of zero multiplicity.
All earlier blocks contribute at nearly full strength on the new scale. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.AllScale
open Tilt.ExactDegree Coupled
variable {n L l : ℕ} {γ ξ : ℝ}

def radialSum (n : ℕ) (t : List ℕ) (k : ℕ) :=
  ∑ j : Labels n t, ((sizes n t).get j:ℝ) * exp (-(k:ℝ)*depth n (t.length+1) j.val)

theorem aligned_eq (n : ℕ) (t row : List ℕ) (f : ℕ → ℕ) (k : ↥(active n f)) :
    (source n t row f).aligned k = radialSum n t k.val := rfl

theorem depth_upper (h : Ready γ n) (p : 1 ≤ l) (le : l ≤ L) :
    depth n L l ≤ (M n)^(-(1:ℝ)/3) := by
  have m : 1 ≤ M n := by linarith only [h.big]
  rw [depth,if_neg (by omega : l ≠ 0)]
  apply rpow_le_rpow_of_exponent_le m
  have a : (l:ℝ) ≤ L := by exact_mod_cast le
  have b : (l:ℝ)/(3*(L+1)) ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem radial_lower (hγ : 0 < γ) (h1 : γ < 1) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ i : Fin (B n :: t).length, ∀ k : ℕ, (before n t i : ℝ) *
        exp (-(k:ℝ)*ξ*depth n (t.length+1) (i.val+1)/4) ≤ radialSum n t k := by
  filter_upwards [ready hγ h1,depth_gap hγ h1 (4/ξ) 0] with n h g
  intro t chain i k
  rw [← prev n t [] (fun _ => 0),FiniteSource.previous,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun j : Labels n t => j < i.succ) univ) (fun j _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  have lt : j.val < i.val+1 := (mem_filter.mp hj).2
  have q : depth n (t.length+1) j.val ≤ ξ*depth n (t.length+1) (i.val+1)/4 := by
    by_cases z : j.val = 0
    · rw [z,show depth n (t.length+1) 0 = 0 by simp [depth]]
      have := depth_pos (L:=t.length+1) h (by omega : 1 ≤ i.val+1)
      positivity
    have a := g t chain j.val (i.val+1) (by omega) lt
    rw [pow_zero,mul_one,div_mul_eq_mul_div,div_le_iff₀ hξ] at a
    linarith only [a]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) k)]

#print axioms radial_lower
end OPAC038.AllScale

