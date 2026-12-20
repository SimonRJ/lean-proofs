import AllScaleFloor
import AllScaleTrim
import AllMomentPaper

/-! The top physical width for the all-degree rows uses the accepted
column's actual second moment, with cut K = floor(M^(17/20)). -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

open Tilt.ExactDegree

def highVariance (n : ℕ) (f : ℕ → ℕ) := ∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^2 * Tilt.Sweep.cycles f k
def topTau (n : ℕ) (f : ℕ → ℕ) := (N n:ℝ) / √(highVariance n f)

theorem root_moment {x V : ℝ} (hx : 0 < x) (l : x^3 / 32768 ≤ V) (u : V ≤ 784*x^3) :
    x * √x ≤ 200 * √V ∧ √V ≤ 28*x*√x := by
  have p : 0 < V := lt_of_lt_of_le (by positivity) l
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt p.le,sq_sqrt hx.le]
    linarith only [l,p]
  · apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt p.le,sq_sqrt hx.le]
    linarith only [u]

theorem top_width (hγ : 0 < γ) (h1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → rejected n f = false →
      0 < topTau n f ∧ 1 ≤ 56*Tn n^5*M n*topTau n f ∧
      Tn n^5*M n*topTau n f ≤ 200 := by
  filter_upwards [ready hγ h1,high_moments] with n h w
  intro f hf ok
  obtain ⟨l,u,_⟩ := w f hf ok
  have p := h.mass
  have q := h.depth_pos
  have s : 0 < highVariance n f := lt_of_lt_of_le (by positivity : 0 < M n^3/32768) l
  have b := root_moment (V:=highVariance n f) p l u
  have z : 0 < (N n:ℝ) := by unfold N; positivity
  unfold topTau
  refine ⟨by positivity,?_,?_⟩
  · rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    linarith only [b.2,mul_le_mul_of_nonneg_right h.N_room p.le]
  · rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have v := (le_div_iff₀ (by positivity : 0 < Tn n^5)).mp h.N_bounds.1
    linarith only [mul_le_mul_of_nonneg_right v p.le,b.1]

theorem top_gap (hγ : 0 < γ) (h1 : γ < 1) {A : ℝ} (a : 0 < A) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → rejected n f = false →
      ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ i : Fin (B n :: t).length, A*Tn n^d * topTau n f ≤ later n t i := by
  filter_upwards [ready hγ h1,top_width hγ h1,
    log_over_root (by positivity : 0 < 200*A) (d+6)] with n h b w
  intro f hf ok t g i
  let x := depth n (B n :: t).length (i.val+1)
  let s := sigma n (before n t i) (dim n t i)
  have y := h.mass
  have z := h.depth_pos
  have lo : M n ^ ((1:ℝ)/3) ≤ x*M n := by
    have v := mul_le_mul_of_nonneg_right (radii h (by omega : 1 ≤ i.val+1) i.isLt).1 y.le
    rw [← Real.rpow_add_one y.ne',show -(2:ℝ)/3 + 1 = 1/3 by norm_num] at v
    exact v
  obtain ⟨q,_,u⟩ := b f hf ok
  have e : M n ≤ (n:ℝ) := by rw [← M_sq]; exact le_self_pow₀ (by linarith only [h.big]) (by decide)
  have vv : 200*A*Tn n^(d+6) ≤ x*M n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z.le (Real.log_le_log y e) (d+6))
      (by positivity : 0 ≤ 200*A)).trans (w.trans lo)
  have small : M n * topTau n f ≤ 200 := by
    rw [mul_assoc] at u
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ M n*topTau n f)
      (one_le_pow₀ (by linarith only [h.depth] : 1 ≤ Tn n))).trans u
  have r : A*Tn n^(d+6) * topTau n f ≤ x := by
    apply le_of_mul_le_mul_right _ y
    linarith only [vv,mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ A*Tn n^(d+6))]
  have f₁ : 1 ≤ Tn n^6*s := sigma_floor h g i
  have sp : 0 < s := (sigma_bounds h (valid h g i).1).2.1
  rw [pow_add] at r
  change A*Tn n^d * topTau n f ≤ x*s
  linarith only [mul_le_mul_of_nonneg_right r sp.le,
    mul_le_mul_of_nonneg_left f₁ (by positivity : 0 ≤ A*Tn n^d*topTau n f)]

#print axioms top_width
#print axioms top_gap
end OPAC038.AllScale
