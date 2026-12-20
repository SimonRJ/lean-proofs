import AllIntegralMass
import AllIntegralPhase

/-! Uniform two-sided relative errors at the prescribed fitted mass. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


open Character Reflection EqualBlock
variable {K C c η : ℝ} {p : Pieces a}

namespace Geometry
variable (g : Geometry a)

theorem sharp_central (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (hK : 1 ≤ K)
    (sk : Small a (K * chargeConstant C)) (tie : Tied g.D g.scales)
    (hf : Profile a.n f) (one : 1 ≤ f 1) :
    let X := g.mass (sliceScale c g.L p)
    K * |(∫ x in g.core, rawF a f g.D (rank_eq a) x).re - X| ≤ 30 * X := by
  have he := sl.logEstimate
  have hb := charge_pos sl.positive
  have hc := sliceScale_pos p g.L sl.scale
  have hw : ∀ i, g.scales i * g.L ≤ 1/2 := fun i => (g.hw _).trans (by norm_num)
  let data := from_factors f g.D g.t g.scales (sliceScale c g.L p) (byBlock a)
    (he.canonical hb g.large) hb sm g.ht (fun _ => g.hs _) hc g.db hw
    (he.factors hb g.large hc tie hf one)
  exact data.normalise.approx hb (g.mass_pos hc).le hK sk

theorem sharp_first {X : ℝ} (hp : 0 < η)
    (h : Limit.Relative (rawF a f g.D (rank_eq a)) (Stage.pair (g.D.contour (rank_eq a)))
      g.core X ((rank a.row:ℝ)^2) η)
    (core : 1/η * |(∫ x in g.core, rawF a f g.D (rank_eq a) x).re - X| ≤ 30 * X) :
    |(EqualBlock.mass a.ks:ℝ)*(A a.n a.row f:ℝ) - X| ≤ 31*η*X := by
  let F := rawF a f g.D (rank_eq a)
  have u : |(∫ x in g.core, F x).re - X| ≤ 30*X*η := by
    rw [one_div,inv_mul_le_iff₀ hp] at core
    exact core.trans_eq (mul_comm _ _)
  obtain ⟨hf,_,fa,_⟩ := Stage.moments_AB a.n f a.row a.ks (g.D.contour (rank_eq a)) a.len a.same
  have v : |(∫ x in g.coreᶜ, F x).re| ≤ η*X :=
    (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans h.tail)
  have w : (EqualBlock.mass a.ks:ℝ)*(A a.n a.row f:ℝ) = (∫ x, F x).re := by
    have t : (∫ x, F x) = (EqualBlock.mass a.ks:ℂ)*(A a.n a.row f:ℂ) := fa
    rw [t]
    simp [Complex.mul_re]
  rw [w,← integral_add_compl h.measurable (show Integrable F volume from hf),Complex.add_re,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add u v).trans_eq (by ring))

theorem sharp_second {X : ℝ} (hp : 0 < η) (hη : η ≤ 1/2000)
    (h : Limit.Relative (rawF a f g.D (rank_eq a)) (Stage.pair (g.D.contour (rank_eq a)))
      g.core X ((rank a.row:ℝ)^2) η) :
    |(EqualBlock.mass a.ks:ℝ)*(B a.n a.row f:ℝ) - (rank a.row:ℝ)^2*((EqualBlock.mass a.ks:ℝ)*(A a.n a.row f:ℝ))| ≤
      10*η*√(a.n:ℝ)*X := by
  obtain ⟨hf,hg,fa,fb⟩ := Stage.moments_AB a.n f a.row a.ks (g.D.contour (rank_eq a)) a.len a.same
  have b := (Limit.relative_mass h (by positivity) hp.le hη hf hg).2
  have fa' : (∫ x, rawF a f g.D (rank_eq a) x) = (EqualBlock.mass a.ks:ℂ)*(A a.n a.row f:ℂ) := fa
  have fb' : (∫ x, Stage.pair (g.D.contour (rank_eq a)) x * rawF a f g.D (rank_eq a) x) =
      (EqualBlock.mass a.ks:ℂ)*(B a.n a.row f:ℂ) := fb
  rw [fa',fb'] at b
  have eq (m : ℕ) (j : ℤ) : (m:ℂ)*(j:ℂ)=((m:ℝ)*(j:ℝ):ℝ) := by push_cast;rfl
  rw [eq,eq,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (rank_le_sqrt a) (show 0 ≤ 5*η by positivity)).trans_eq
      (by ring)) h.positive.le)

end Geometry
#print axioms Geometry.sharp_central
#print axioms Geometry.sharp_first
#print axioms Geometry.sharp_second
end OPAC038.Torus.Iterated.Fitted.Outside
