import QuantBands
import QuantTransfer

/-! Reserve half the angular gain. The remaining half pays the
later deletion budget including the first-failure case. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}


theorem Geometry.exterior_price (g : Geometry a) (x : Circles a)
    (he : pack a x ∈ g.coreᶜ) : 1 ≤ Iterated.price (a:=a) (g.deleted x) := by
  have ne : g.deleted x ≠ ∅ := fun e => he ((empty_iff g.D g.radii _).mp e)
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr ne
  have h : 1 ≤ (Labels.size a.fittedPlan.ks j:ℝ) := by
    exact_mod_cast (show 1 ≤ a.fittedPlan.ks.get j.1 from
      (show 1 ≤ 16 by decide).trans (a.all_large (List.get_mem _ _)))
  exact h.trans (single_le_sum (f:=fun i => (Labels.size a.fittedPlan.ks i:ℝ))
    (fun _ _ => Nat.cast_nonneg _) hj)

theorem band_scalar {R M N b X Y G : ℝ}
    (hr : 10^15 ≤ R) (hm : 1 ≤ M) (hn : 0 < N) (hb : 0 ≤ b)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : 1 ≤ X+Y)
    (h : (R/100)^2/4 * Y ≤ 10^16 * G + (M/8)/N*b) :
    1/M - X*R^2/45035996273704960 - b*M/(112589990684262400*N) - G ≤
      -(10^9)*(X+Y) - G/2 := by
  have mp : 0 < M := by linarith
  have u := div_le_self (by norm_num : (0:ℝ) ≤ 1) hm
  have r := pow_le_pow_left₀ (show (0:ℝ) ≤ 10^15 by norm_num) hr 2
  have c : (M/8)/N*b ≤ 2*10^16 * (b*M/(112589990684262400*N)) := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg hb mp.le) hn.le]
  linarith only [u,h,c,he,hx,hy,mul_le_mul_of_nonneg_left r hx,
    mul_le_mul_of_nonneg_right r hy]

namespace PreparedColumn
variable {R : ℝ} (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def distant :=
  let g := p.safe.widths.geom U
  (Shift.farSet a.M (g.frameX x) (g.frameI x)).card

theorem band_suppression (hR : 10^15 ≤ R) (reg : Sweep.Regular (index a.u) a.M f)
    (he : pack a x ∈ (p.safe.widths.geom U).coreᶜ)
    (high : p.highActual U x ≤ exp (p.frameCost U x -
      (p.distant U x:ℝ)*a.M/(112589990684262400*N a))*p.highReference U x)
    (low : let g := p.safe.widths.geom U
           (R/100)^2/4 * Later.budget (Severe.n a) (Severe.labels a (g.deleted x)) a.tail.length ≤
             10^16 * p.gain U x + ((a.M:ℝ)/8)/(N a)*(p.distant U x:ℝ)) :
    let g := p.safe.widths.geom U
    p.bandActual U x ≤
      exp (-(10^9)*Iterated.price (a:=a) (g.deleted x) +
           (p.residualCost U x - p.gain U x)/2) * p.bandReference U x := by
  intro g
  have h := g.exterior_price x he
  rw [Severe.price_split] at h ⊢
  have hn : 0 < (N a:ℝ) := by
    have hn := (Saddle.first_room a.h a.S.toSampling).1
    exact_mod_cast (show 0 < Saddle.startBlock a.M by omega)
  have hm : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling;omega)
  have k := band_scalar hR hm hn (Nat.cast_nonneg _) (by positivity)
      (by unfold Later.budget;exact sum_nonneg fun _ _ => by positivity) h low
  refine (p.band_comparison U x reg high).trans ?_
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (p.band_nonneg U x reg)
  unfold frameCost
  dsimp only
  unfold g at *
  linarith only [k]

end PreparedColumn
#print axioms Geometry.exterior_price
#print axioms band_scalar
#print axioms PreparedColumn.band_suppression
end OPAC038.Torus.Iterated.Fitted.Outside

