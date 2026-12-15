import QuantHeightLater
import QuantGap

/-! The actual nearest-integer heights and the second-block adjustment
consume at most 1/32 in the later gradient on the entire spatial disk. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw Coupled

private theorem angular_height_norm (h : ℕ) (H d : ℝ) (z : ℂ) (n : ℕ) :
    ‖-Complex.I*h * (d:ℂ) * z / n - (-Complex.I*(H:ℂ)*(d:ℂ)*z/n)‖ =
      |(h:ℝ)-H| * |d| * ‖z‖/(n:ℝ) := by
  rw [← sub_div,← sub_mul,← sub_mul,← mul_sub,← Complex.ofReal_natCast,← Complex.ofReal_sub]
  simp only [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_natCast]

theorem fitted_height_cost (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f : ℕ → ℕ, ∀ i : Fin a.tail.length,
      ∀ z : ℂ, ‖z‖ ≤ 40*R →
      let s := fittedSource a f
      ‖-Complex.I*s.height i.succ * (s.width i.succ:ℂ) * z / s.size i.succ -
        (-Complex.I*(Saddle.rawHeight a.M a.tail.length (i.val+1) (laterBefore a i)
          (laterDim a i) : ℂ) * (s.width i.succ:ℂ) * z / s.size i.succ)‖ ≤ 1/32 := by
  have rp : 0 < R := by linarith only [hR]
  obtain ⟨m,hm⟩ := gap_depth (by positivity : 0 < 12800*R) 6
  refine ⟨m,?_⟩
  intro a am f i z hz s
  have hd := hm a am f i.succ
  rw [depth_later] at hd
  have np : 1 ≤ (N a:ℝ) := by
    exact_mod_cast (show 0 < N a by unfold N Saddle.startBlock; positivity)
  have nr : (N a:ℝ) ≤ (s.size i.succ:ℝ)*Saddle.T a.M ^ 6 :=
    gap_size_ratio a f (first a) i.succ
  have ni : 0 < (s.size i.succ:ℝ) := by
    have l : 16 ≤ s.size i.succ := a.all_large (List.get_mem a.ks i.succ)
    exact_mod_cast (show 0 < s.size i.succ by omega)
  have wp : |s.width i.succ| ≤ laterDepth a i * 5 := by
    have p := (laterDepth_bounds a i).1
    obtain ⟨_,_,_,lo,hi⟩ := laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)
    have sn := (show 0 ≤ 1/(a.M:ℝ) by positivity).trans lo
    rw [width_later, abs_of_nonneg (mul_nonneg p sn)]
    exact mul_le_mul_of_nonneg_left hi p
  rw [angular_height_norm, div_le_iff₀ ni]
  have hc := (fitted_height_later a f i).trans (by linarith only [np,nr] :
    1 + (N a:ℝ) ≤ 2 * ((s.size i.succ:ℝ)*Saddle.T a.M ^ 6))
  refine (mul_le_mul (mul_le_mul hc wp (abs_nonneg _) (by positivity)) hz
    (norm_nonneg _) (by have := (laterDepth_bounds a i).1; positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hd ni.le]

#print axioms fitted_height_cost
end OPAC038.Torus.Iterated.Fitted.Outside

