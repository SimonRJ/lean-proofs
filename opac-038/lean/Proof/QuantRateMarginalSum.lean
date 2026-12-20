import QuantRateMarginal
import QuantRateBilinearCont
import QuantRateBilinear
import QuantRateVariation

/-! Compare increments at two points before integrating in the
empirical measure. This avoids choosing a logarithm of a product. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Formula
open Spin.QuantLog
variable {R : ℝ} (s : Solution a f R) (i j : Index a)

abbrev RegularKernel (s : Solution a f R) :=
  ∀ i j, ContinuousOn (QuantLog.B f s.U i j) (QuantSeries.disk (4*R))

theorem marg_int (hr : 1 ≤ R) (H : RegularKernel s) :
    Integrable (marg s i j) (laws a R i) := by
  letI : ∀ l, IsProbabilityMeasure (laws a R l) := prob a hr
  exact (kernel_integrable hr (H i j) i j).integral_prod_left

theorem slice_int (hr : 1 ≤ R) (H : RegularKernel s) {x : ℂ} (hx : ‖x‖ ≤ R) :
    Integrable (fun y => QuantLog.B f s.U i j (x,y)) (laws a R j) := by
  apply ref_int hr (width_pos a j)
  refine (H i j).comp (continuousOn_const.prodMk continuousOn_id) ?_
  intro y hy
  exact ⟨mem_closedBall_zero_iff.mpr (by linarith : ‖x‖ ≤ 4*R),
    closedBall_subset_closedBall (by linarith : R ≤ 4*R) hy⟩

theorem marginal_difference (w : Widths a f R) (b : Controls a f R)
    (H : RegularKernel s) {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    (a.fittedPlan.ks.get i:ℂ) * ((∫ y, adjustment s i j x y ∂laws a R j) -
      (∫ y, adjustment s i j z y ∂laws a R j)) =
    mWeight a i j * (marg s i j x - marg s i j z) := by
  unfold marg
  rw [← integral_sub (adjustment_int s i j b hx).1 (adjustment_int s i j b hz).1,
    ← integral_sub (slice_int s i j w.one H hx) (slice_int s i j w.one H hz),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [support a w.one j] with y hy
  exact adjusted_difference s i j w hx hz hy

theorem body_difference (w : Widths a f R) {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    let b := fittedSource a f
    let φ := fun y => -Complex.I * b.height i * (b.width i : ℂ) *
      FiniteSource.node s.v i y / (b.size i:ℂ) + y^2/2
    (a.fittedPlan.ks.get i:ℂ) * (φ x - φ z) =
      oneBody f s.U i x - oneBody f s.U i z := by
  intro b φ
  have hn : (a.fittedPlan.ks.get i:ℂ) ≠ 0 := by exact_mod_cast (fitted_size_pos a i).ne'
  unfold φ oneBody
  rw [show b.size i = a.fittedPlan.ks.get i from rfl,shift_node s w i hx,shift_node s w i hz]
  dsimp only [b]
  generalize h : (a.fittedPlan.ks.get i:ℂ) = t at *
  field_simp
  <;> ring

theorem summed_adjustment (b : Controls a f R) {x : ℂ} (hx : ‖x‖ ≤ R) :
    let u := fittedSource a f
    s.nonPower i x =
      (-Complex.I * u.height i * (u.width i : ℂ) * FiniteSource.node s.v i x / u.size i + x^2/2) +
      (∑ j, ∫ y, adjustment s i j x y ∂laws a R j) := by
  simp_rw [(fun j => (adjustment_int s i j b hx).2)]
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ i)]
  simp only [Solution.nonPower,kData]
  ring

theorem nonPower_difference (w : Widths a f R) (b : Controls a f R)
    (H : RegularKernel s) {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    (a.fittedPlan.ks.get i:ℂ)*(s.nonPower i x - s.nonPower i z) =
      oneBody f s.U i x - oneBody f s.U i z +
      ∑ j, mWeight a i j * (marg s i j x - marg s i j z) := by
  rw [summed_adjustment s i b hx,summed_adjustment s i b hz,add_sub_add_comm,mul_add,
    body_difference s i w hx hz,← sum_sub_distrib,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => marginal_difference s i j w b H hx hz)

#print axioms marginal_difference
#print axioms body_difference
#print axioms nonPower_difference
end Formula
end OPAC038.Torus.Iterated.Fitted.Outside

