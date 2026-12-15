import AllProfileRadialBase

/-! In the reciprocal band of a later block the current size is at
most 2v times the preceding rank. All subsequent blocks together
contribute at most one tenth of one node. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.AllScale
open Tilt.ExactDegree Coupled
variable {n k : ℕ} {t : List ℕ} {γ : ℝ}

theorem tail_count (h : Ready γ n) (p : Chain γ n (N n+B n) t) :
    (↑(N n+B n+t.sum):ℝ)/M n ≤ 1/10 := by
  rw [div_le_iff₀ h.mass]
  refine (upper_root h p).trans ?_
  apply (Real.sqrt_le_left (by linarith only [h.big])).mpr
  linarith only [mul_le_mul_of_nonneg_left h.big h.mass.le]

theorem radial_band (hγ : 0 < γ) (h1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ i : Fin (B n :: t).length, ∀ k : ℕ, 1/depth n (t.length+1) (i.val+1) ≤ (k:ℝ) →
        radialSum n t k ≤ 5/4*(before n t i:ℝ) := by
  filter_upwards [ready hγ h1,depth_gap hγ h1 1 1] with n h gap
  intro t p i k band
  have a := (valid h p i).1
  have rp : 1 ≤ (before n t i:ℝ) := by exact_mod_cast a.R_pos
  have b : count n t i.succ = (dim n t i:ℝ) := rfl
  have q : (dim n t i:ℝ) ≤ (before n t i:ℝ)/10 := by
    linarith only [a.small,mul_le_mul_of_nonneg_right h.thin
      (Nat.cast_nonneg (α:=ℝ) (before n t i)),rp]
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
  linarith only [q,rp,tail_count h p]

#print axioms radial_band
end OPAC038.AllScale

