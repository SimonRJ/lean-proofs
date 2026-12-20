import QuantSevereNodes
import QuantAngularTrace
import QuantFrameHigh
import QuantDepthPivot

/-! The deletion price counts every label exactly once in the
high and later comparisons. The two bands use the same physical
profile and the same centred displacement. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Later
namespace Severe

theorem card_labels (J : Deleted a) (i : Fin a.tail.length) :
    (labels a J i.val).card = removed (a:=a) J i.succ := by
  let h : Fin (a.tail.get i) → ℕ := fun v => laterBefore a i + v.val
  have hin : Function.Injective h := by
    intro v u e
    exact Fin.ext (Nat.add_left_cancel e)
  have he : labels a J i.val = (deletedIn a J i.succ).image h := by
    ext k
    simp only [labels,mem_filter,block_iff,mem_image]
    constructor
    · rintro ⟨⟨v,rfl⟩,e⟩
      rw [slot_label] at e
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨v,rfl⟩,?_⟩
      rw [show h v = laterBefore a i + v.val from rfl,slot_label]
      exact (mem_filter.mp hv).2
  rw [he,card_image_of_injective _ hin,← card_deleted,Fintype.card_subtype]
  rfl

theorem price_split (J : Deleted a) :
    Iterated.price (a:=a) J =
      (removed (a:=a) J (first a):ℝ)*N a + Later.budget (n a) (labels a J) a.tail.length := by
  rw [price_eq,Later.budget,← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin (a.tail.length+1), (a.fittedPlan.ks.get i:ℝ) * removed (a:=a) J i) = _
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [mul_comm]; rfl
  · refine sum_congr rfl (fun i _ => ?_)
    rw [n,dif_pos i.isLt,card_labels,suffix_size]
    rfl

end Severe

namespace PreparedColumn
variable {R : ℝ} (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def bandActual : ℝ :=
  p.highActual U x * (Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x)
    f (standard a.M) * ∏ e ∈ p.selected U x, p.crossFactor U x e)

def bandReference : ℝ :=
  p.highReference U x * ((∏ e ∈ p.selected U x, p.radialFactor U x e) * p.savedTrace U x)

def gain : ℝ := ∑ e ∈ p.selected U x, p.angularGain U x e

theorem band_comparison (reg : Sweep.Regular (index a.u) a.M f) {q : ℝ}
    (h : p.highActual U x ≤ exp q * p.highReference U x) :
    p.bandActual U x ≤ exp (q + p.residualCost U x / 2 - p.gain U x) * p.bandReference U x := by
  have pos : 0 ≤ Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x)
    f (standard a.M) := prod_nonneg (fun _ _ => by positivity)
  refine (mul_le_mul h (p.trace_cross_product U x reg)
    (mul_nonneg pos (prod_nonneg (fun _ _ => norm_nonneg _)))
      (mul_nonneg (exp_pos q).le (p.highReference_nonneg U x))).trans_eq ?_
  rw [add_sub_assoc,Real.exp_add]
  unfold gain bandReference
  ring

theorem band_nonneg (reg : Sweep.Regular (index a.u) a.M f) :
    0 ≤ p.bandReference U x :=
  mul_nonneg (p.highReference_nonneg U x)
    (mul_nonneg (prod_pos (p.radialFactor_pos U x reg)).le (p.savedTrace_pos U x reg).le)

end PreparedColumn

theorem ae_band_comparison (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R,
      ∀ U : Fields a R, ∀ᵐ x : Circles a,
        p.bandActual U x ≤ exp (p.frameCost U x + p.residualCost U x / 2 - p.gain U x) *
          p.bandReference U x := by
  obtain ⟨m,H⟩ := frame_high R hR
  refine ⟨m,?_⟩
  intro b hm g hg reg p U
  filter_upwards [(p.safe.widths.geom U).ae_frameRegular] with x hx
  exact p.band_comparison U x reg (H b hm g hg reg p U x hx)

#print axioms Severe.price_split
#print axioms PreparedColumn.band_comparison
#print axioms ae_band_comparison
end OPAC038.Torus.Iterated.Fitted.Outside

