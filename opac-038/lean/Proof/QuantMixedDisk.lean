import QuantMixedDirect
import QuantSeriesJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Joint holomorphy and uniform control of the mixed power kernel
    after the actual block displacement. -/
noncomputable section
open Real Finset MeasureTheory Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def mixedDisk (f : ℕ → ℕ) (U : Fields a R) (W : ↥(powers a f) → ℂ)
    (i j : Index a) (z : ℂ × ℂ) : ℂ :=
  (fittedSource a f).mixedPower W i (FiniteSource.node U.u i z.1) j
    (FiniteSource.node U.u j z.2)

theorem transformed_bound (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) {z : ℂ}
    (hz : z ∈ closedBall 0 (4*R)) : ‖FiniteSource.node U.u i z‖ ≤ 40*R := by
  have b : ‖Coupled.ext (U.u i) z‖ ≤ 1/4 :=
    (Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u i).trans U.bound)
  have h := mem_closedBall_zero_iff.mp hz
  exact (norm_add_le _ _).trans (by linarith only [hR,b,h])

theorem transformed_analytic (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) {z : ℂ}
    (hz : z ∈ closedBall 0 (4*R)) :
    AnalyticAt ℂ (FiniteSource.node U.u i) z := by
  have hz' : z ∈ ball (0:ℂ) (16*R) :=
    mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hz,hR])
  have ha : AnalyticAt ℂ (Coupled.ext (U.u i)) z :=
    (U.holo i).differentiableOn.analyticAt (isOpen_ball.mem_nhds hz')
  exact analyticAt_id.add ha

theorem A_analytic (a : Sample) (f : ℕ → ℕ) (k : ↥(powers a f)) (i : Index a)
    (z : ℂ) : AnalyticAt ℂ ((fittedSource a f).A k i) z := by
  apply Differentiable.analyticAt
  unfold FiniteSource.A
  fun_prop

theorem mixedDisk_analytic (hR : 10^6 ≤ R) (U : Fields a R) (W : ↥(powers a f) → ℂ)
    (i j : Index a) : AnalyticOnNhd ℂ (mixedDisk f U W i j) (QuantSeries.disk (4*R)) := by
  intro z hz
  have hx : AnalyticAt ℂ (fun w : ℂ × ℂ => FiniteSource.node U.u i w.1) z :=
    (transformed_analytic hR U i hz.1).comp' analyticAt_fst
  have hy : AnalyticAt ℂ (fun w : ℂ × ℂ => FiniteSource.node U.u j w.2) z :=
    (transformed_analytic hR U j hz.2).comp' analyticAt_snd
  let s := fittedSource a f
  let term := fun (k : ↥(powers a f)) (w : ℂ × ℂ) => (s.multiplicity k:ℂ) * W k *
    s.A k i (FiniteSource.node U.u i w.1) * s.A k j (FiniteSource.node U.u j w.2) /
      ((s.size i:ℂ)*(s.size j:ℂ))
  refine Finset.analyticAt_sum (f:=term) univ ?_
  intro k _
  unfold term
  simp only [div_eq_mul_inv]
  exact (((analyticAt_const (v:=(s.multiplicity k:ℂ) * W k)).mul
    ((A_analytic a f k i _).comp' hx)).mul ((A_analytic a f k j _).comp' hy)).mul
      (analyticAt_const (v:=((s.size i:ℂ)*(s.size j:ℂ))⁻¹))

theorem fitted_mixed_disk (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (U : Fields a R) (W : ↥(powers a f) → ℂ), (∀ k, ‖W k‖ ≤ 4) →
        ∀ i j, i ≠ j →
        QuantSeries.Disk R (step a.M ^ 2 / (16*(blocks a:ℝ))) (mixedDisk f U W i j) := by
  obtain ⟨m,h⟩ := fitted_mixed_power R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg U W hw i j ne
  refine ⟨mixedDisk_analytic hR U W i j,?_⟩
  intro z hz
  exact h a am bd f hf reg W hw i _ (transformed_bound hR U i hz.1)
    j _ (transformed_bound hR U j hz.2) ne

theorem fitted_mixed_represented (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (U : Fields a R) (W : ↥(powers a f) → ℂ), (∀ k, ‖W k‖ ≤ 4) →
        ∀ (i j : Index a), i ≠ j → ∀ (x : Coord a i) (y : Coord a j),
        Empirical.Represented R (step a.M ^ 2 / (64*(blocks a:ℝ))) i j x y
          (QuantSeries.pairing R (mixedDisk f U W i j) i j x y) := by
  obtain ⟨m,h⟩ := fitted_mixed_disk R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg U W hw i j ne x y
  have d := h a am bd f hf reg U W hw i j ne
  have eq : step a.M ^ 2 / (16*(blocks a:ℝ)) = 4 * (step a.M ^ 2 / (64*(blocks a:ℝ))) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    ring
  rw [eq] at d
  exact d.represented (by linarith) i j x y

#print axioms transformed_analytic
#print axioms mixedDisk_analytic
#print axioms fitted_mixed_disk
#print axioms fitted_mixed_represented
end OPAC038.Torus.Iterated.Fitted.Outside

