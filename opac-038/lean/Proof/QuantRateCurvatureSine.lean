import LaterRatio
import QuantGap
import FittedMissing

/-! The sine term is negligible on the whole fourfold disk. This bound
uses the actual later depth rather than a Taylor coefficient at the origin. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric Filter Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
open OPAC038.TransportFix
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

theorem later_width_rate (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ (f : ℕ → ℕ) (i : Fin a.tail.length),
      (fittedSource a f).width i.succ * (5*R) ≤ step a.M / 200 := by
  obtain ⟨m,H⟩ := gap_depth (show 0 < 1000*R by linarith) 1
  refine ⟨m,?_⟩
  intro b hm g i
  have e := H b hm g i.succ
  rw [depth_later,pow_one] at e
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large b.h b.S.toSampling)
  have ct : Saddle.cube b.M ≤ Saddle.T b.M := by
    rw [← he]
    simpa only [pow_one] using pow_le_pow_right₀
      (by linarith only [hc] : 1 ≤ Saddle.cube b.M) (by decide : 1 ≤ 3)
  have r : 0 < R := by linarith
  have pos := later_pos b i
  have hn : laterSigma b widthJ i ≤ 1 := by
    nlinarith only [(laterSigma_step b i).2,(step_small (Saddle.initial b.h) b.S.toSampling).2]
  rw [width_later]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pos.le hn)
    (by positivity : 0 ≤ 5*R)) ?_
  apply le_of_mul_le_mul_right _ (by linarith only [hc] : 0 < Saddle.cube b.M)
  rw [div_mul_eq_mul_div,hw]
  linarith only [e,mul_le_mul_of_nonneg_right ct (mul_nonneg r.le pos.le)]

theorem later_sine_rate (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ (f : ℕ → ℕ) (U : Fields a R)
      (i : Fin a.tail.length) (x y : ℂ), ‖x‖ ≤ 4*R → ‖y‖ ≤ 4*R →
      ‖(fittedSource a f).sineLog i.succ (x + Coupled.ext (U.u i.succ) x)
        (y + Coupled.ext (U.u i.succ) y)‖ ≤ step a.M := by
  obtain ⟨m,H⟩ := later_width_rate R hR
  refine ⟨m,?_⟩
  intro b hm g U i x y hx hy
  let w := (fittedSource b g).width i.succ
  let u := Coupled.ext (U.u i.succ)
  let t := (w:ℂ) * ((x + u x) - (y + u y)) / 2
  have p : 0 < w := by
    unfold w
    rw [width_later]
    exact mul_pos (later_pos b i) (laterSigma_step b i).1
  have pt (z : ℂ) (hz : ‖z‖ ≤ 4*R) : ‖z + u z‖ ≤ 5*R := by
    have h : ‖u z‖ ≤ 1/4 :=
      (Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u i.succ).trans U.bound)
    exact (norm_add_le _ _).trans (by linarith)
  have bt : ‖t‖ ≤ step b.M / 200 := by
    unfold t
    rw [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    have v : w*(5*R) ≤ step b.M/200 := H b hm g i
    have k := (norm_sub_le _ _).trans (add_le_add (pt x hx) (pt y hy))
    linarith only [mul_le_mul_of_nonneg_left k p.le,v]
  obtain ⟨hs,hb⟩ := step_small (Saddle.initial b.h) b.S.toSampling
  change ‖if t = 0 then (0:ℂ) else Complex.log (Complex.sin t / t)‖ ≤ step b.M
  split
  · rw [norm_zero]; exact hs.le
  · rename_i ne
    have q := FiniteSource.sine_ratio_close (by linarith only [bt,hb] : ‖t‖ ≤ 1/100) ne
    have h := Complex.norm_log_one_add_half_le_self (q.trans
      (by linarith only [bt,hb] : ‖t‖ ≤ 1/2))
    rw [add_sub_cancel] at h
    linarith only [h,q,bt,hs]

#print axioms later_width_rate
#print axioms later_sine_rate
end OPAC038.Torus.Iterated.Fitted.Outside
