import AllScaleWidth
import AllScaleSeparation

/-! A logarithmic lower bound for every later scale and a direct
comparison of any two physical widths. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}


theorem sigma_small (h : Ready γ n) (u : Allowed γ n R b) :
    sigma n R b ≤ 1 := by
  have a := (sigma_bounds h u).2.2.2.2
  have z : slack γ * sigma n R b ^ 2 ≤ slack γ * 1 := by
    linarith only [a,h.tiny,h.step_pos]
  exact le_of_sq_le_sq ((le_of_mul_le_mul_left z (slack_pos h)).trans_eq (by norm_num))
    (by norm_num)

theorem sigma_floor (h : Ready γ n) (p : Chain γ n (N n+B n) t) (i : Fin (B n :: t).length) :
    1 ≤ Tn n^6 * sigma n (before n t i) (dim n t i) := by
  let R := before n t i
  let b := dim n t i
  let s := sigma n R b
  obtain ⟨u,w⟩ := valid h p i
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have z := h.depth_pos
  have k := h.step_pos
  have y := h.mass
  have sp : 0 < s := (sigma_bounds h u).2.1
  have low : v n * R ≤ 2 * (b:ℝ) := by
    unfold R b
    linarith only [(abs_le.mp w).1,enough h u.wide]
  have q : √(M n) ≤ (R:ℝ) * (2*Tn n^5) :=
    h.N_room.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast u.wide) (by positivity))
  have y₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) q 2
  rw [sq_sqrt y.le] at y₁
  have y₂ : v n * M n ≤ 8*s^2*M n*Tn n^10 := by
    have b₁ : (R:ℝ) * b ≤ s^2 * M n := (sigma_bounds h u).2.2.1
    linarith only [mul_le_mul_of_nonneg_left y₁ k.le,
      mul_le_mul_of_nonneg_right low (show 0 ≤ (R:ℝ)*Tn n^10 by positivity),
      mul_le_mul_of_nonneg_right b₁ (by positivity : 0 ≤ Tn n^10)]
  have y₃ : 8 ≤ v n*Tn n^2 := by
    have d : 8 * U n ≤ Tn n^2 := by
      rw [sq]
      exact mul_le_mul (by linarith only [h.depth]) h.small_log h.tall_pos.le z.le
    linarith only [mul_le_mul_of_nonneg_left d k.le,h.scale]
  have y₄ : 1 ≤ (Tn n^6*s)^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos k y)
    linarith only [y₂,mul_le_mul_of_nonneg_right y₃ (by positivity : 0 ≤ s^2*M n*Tn n^10)]
  exact le_of_sq_le_sq ((by norm_num : (1:ℝ)^2 ≤ 1).trans y₄) (by positivity : 0 ≤ Tn n^6*s)

def later (n : ℕ) (t : List ℕ) (i : Fin (B n :: t).length) :=
  tau n (B n :: t).length (i.val+1) (before n t i) (dim n t i)

theorem later_gap (hγ : 0 < γ) (h1 : γ < 1) {A : ℝ} (a : 0 ≤ A) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ i j : Fin (B n :: t).length, i < j →
        A*Tn n^d * later n t i ≤ later n t j := by
  filter_upwards [ready hγ h1,depth_gap hγ h1 A (d+6)] with n h g
  intro t p i j ij
  let s := sigma n (before n t i) (dim n t i)
  let r := sigma n (before n t j) (dim n t j)
  let x := depth n (t.length+1) (i.val+1)
  let y := depth n (t.length+1) (j.val+1)
  have e : A*Tn n^(d+6)*x ≤ y := g t p _ _ (by omega) (Nat.succ_lt_succ ij)
  have a₁ := h.depth_pos
  have b : 0 < x := depth_pos h (by omega)
  have f : 0 < r := (sigma_bounds h (valid h p j).1).2.1
  have l : s ≤ 1 := sigma_small h (valid h p i).1
  have w : 1 ≤ Tn n^6 * r := sigma_floor h p j
  change A*Tn n^d*(x*s) ≤ y*r
  rw [pow_add] at e
  linarith only [mul_le_mul_of_nonneg_right e f.le,
    mul_le_mul_of_nonneg_left (l.trans w) (by positivity : 0 ≤ A*Tn n^d*x)]

#print axioms sigma_floor
#print axioms later_gap
end OPAC038.AllScale
