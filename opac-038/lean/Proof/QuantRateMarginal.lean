import QuantRateBody
import QuantRateBilinearBase
import QuantRateNonPower
import QuantRateControl

/-! Identify the pair part of the first variation at the uncentred
fixed point. Additive constants are retained until taking a difference.
The exceptional top product integrates to zero by the mean constraint. -/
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

def kData (x y : ℂ) :=
  (fittedSource a f).pairKernel i j (FiniteSource.node s.v i x) (FiniteSource.node s.v j y)

def mWeight (a : Sample) (i j : Index a) : ℂ :=
  (if i=j then 2 else 1 : ℂ) * (a.fittedPlan.ks.get j:ℂ)

def marg (x : ℂ) := ∫ y, B f s.U i j (x,y) ∂laws a R j

def logDD (x y : ℂ) := Complex.log (1 + TransportFix.dd (Coupled.ext (s.v i)) x y)

def dtop (x y : ℂ) : ℂ :=
  if i = j ∧ i = first a then FiniteSource.node s.v i x * FiniteSource.node s.v j y else 0

def dlog (x y : ℂ) : ℂ := if i = j then 2 * logDD s i x y else 0

def adjustment (x y : ℂ) := kData s i j x y + dlog s i j x y + dtop s i j x y

theorem adjusted_difference (w : Widths a f R) {x z y : ℂ}
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) (hy : ‖y‖ ≤ R) :
    (a.fittedPlan.ks.get i:ℂ)*(adjustment s i j x y - adjustment s i j z y) =
      mWeight a i j*(B f s.U i j (x,y) - B f s.U i j (z,y)) := by
  by_cases e : i = j
  · subst j
    simp only [QuantLog.B,if_true,true_and,shift_wall s w i hx hy,shift_wall s w i hz hy,
      mWeight,adjustment,kData,dtop,dlog,logDD,FiniteSource.pairKernel,
      show (fittedSource a f).top = first a from rfl]
    ring
  · simp only [QuantLog.B,e,if_false,shift_interaction s w i j hx hy,shift_interaction s w i j hz hy,
      mWeight,adjustment,kData,dtop,dlog,FiniteSource.pairKernel,false_and,add_zero]
    have hn : (a.fittedPlan.ks.get i:ℂ) ≠ 0 := by exact_mod_cast (fitted_size_pos a i).ne'
    have si : (fittedSource a f).size i = a.fittedPlan.ks.get i := rfl
    have sj : (fittedSource a f).size j = a.fittedPlan.ks.get j := rfl
    rw [si,sj]
    rw [← mul_sub,← mul_assoc,mul_div_cancel₀ _ hn]
    ring

theorem node_mean (hr : 1 ≤ R) :
    (∫ y, FiniteSource.node s.v (first a) y ∂laws a R (first a)) = 0 := by
  let j := first a
  letI : ∀ l, IsProbabilityMeasure (laws a R l) := prob a hr
  have hi : Integrable (fun y => y) (laws a R j) := by
    exact ref_int hr (width_pos a j) continuousOn_id
  have hv : Integrable (Coupled.ext (s.v j)) (laws a R j) :=
    ref_int hr (width_pos a j) ((Coupled.ext_cont _).mono
      (closedBall_subset_closedBall (by linarith : R ≤ 16*R)))
  unfold FiniteSource.node
  rw [integral_add hi hv,s.mean,add_zero]
  exact mean_zero (width a (first a)) hr

theorem adjustment_int (b : Controls a f R) {x : ℂ} (hx : ‖x‖ ≤ R) :
    Integrable (adjustment s i j x) (laws a R j) ∧
    (∫ y, adjustment s i j x y ∂laws a R j) =
      (∫ y, kData s i j x y ∂laws a R j) +
       (if i=j then 2*Coupled.J (laws a R i) (Coupled.ext (s.v i)) x else 0) := by
  have hr := b.radius
  letI : ∀ l, IsProbabilityMeasure (laws a R l) := prob a hr
  have hi : Integrable (kData s i j x) (laws a R j) := by
    have node : ‖FiniteSource.node s.v i x‖ ≤ 40*R :=
      (norm_add_le _ _).trans (by linarith only [hx,hr,Coupled.size s.small i x])
    exact (b.regular s.analytic s.small i node).intPair j
  have dl : Integrable (dlog s i j x) (laws a R j) ∧
      (∫ y, dlog s i j x y ∂laws a R j) =
      (if i=j then 2*Coupled.J (laws a R i) (Coupled.ext (s.v i)) x else 0) := by
    by_cases e : i = j
    · subst j
      have l : Integrable (logDD s i x) (laws a R i) :=
        Coupled.log_integrable hr (support a hr i) (s.analytic i)
          (fun z _ => Coupled.size s.small i z) (by linarith only [hx,hr])
      unfold dlog
      simp only [if_true,integral_const_mul]
      exact ⟨l.const_mul _,rfl⟩
    · unfold dlog
      simp [e]
  have dt : Integrable (dtop s i j x) (laws a R j) ∧
      (∫ y, dtop s i j x y ∂laws a R j) = 0 := by
    by_cases e : i = j ∧ i = first a
    · obtain ⟨e₁,e₂⟩ := e
      subst j
      subst i
      have hn : Integrable (FiniteSource.node s.v (first a)) (laws a R (first a)) :=
        FiniteSource.int_shift hr (support a hr _) s.v s.small _ (f:=id) continuousOn_id
      unfold dtop
      simp only [and_self,if_true,integral_const_mul,node_mean s hr,mul_zero,and_true]
      exact hn.const_mul _
    · unfold dtop
      simp [e]
  refine ⟨(hi.add dl.1).add dt.1,?_⟩
  unfold adjustment
  have hsum : Integrable (fun y => kData s i j x y + dlog s i j x y) (laws a R j) := hi.add dl.1
  rw [integral_add hsum dt.1,integral_add hi dl.1,dl.2,dt.2,add_zero]

#print axioms adjusted_difference
#print axioms adjustment_int
end Formula
end OPAC038.Torus.Iterated.Fitted.Outside

