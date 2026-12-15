import QuantLogReflect
import QuantExteriorIdentity

/-! Decompose the physical power product into its positive aligned factor,
the reference log, the exact linear contribution from the finite-source
gradient, and the empirical second variation. -/
noncomputable section
open MeasureTheory Finset Metric
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Outside (Fields fittedSource fittedNode PreparedColumn)

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem drift_weighted {κ : Type} [Fintype κ] (hR : 1 ≤ R)
    (i : Block a) (x : Coord a i) (w : κ → ℂ) (F : κ → ℂ → ℂ)
    (hc : ∀ p, ContinuousOn (F p) (closedBall 0 R)) :
    drift R i x (fun y => ∑ p, w p * F p y) = ∑ p, w p * drift R i x (F p) := by
  have h : ContinuousOn (fun y => ∑ p, w p * F p y) (closedBall 0 R) :=
    continuousOn_finset_sum _ (fun p _ => continuousOn_const.mul (hc p))
  have g (p : κ) (_ : p ∈ univ) : Integrable (fun y => w p * F p y) (laws a R i) :=
    (ref_int hR (width_pos a i) (hc p)).const_mul _
  rw [drift_eq hR _ _ h,integral_finset_sum _ g,sum_comm]
  simp_rw [fun p => drift_eq hR i x (hc p),integral_const_mul,mul_sub,mul_sum]
  rw [sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def powerGradient (f : ℕ → ℕ) (U : Fields a R) (i : Block a) (y : ℂ) : ℂ :=
  let s := fittedSource a f
  ∑ p, s.num p i (FiniteSource.node U.u i y) / s.P (laws a R) U.u p

def firstVariation (f : ℕ → ℕ) (U : Fields a R) : Functional a :=
  fun I z => ∑ i ∈ I, ((fittedSource a f).size i:ℂ) * drift R i (z i) (powerGradient f U i)

def baseline (f : ℕ → ℕ) (U : Fields a R) : ℂ :=
  ∑ p, count a f p * Complex.log (baseTrace f U p)

theorem linear_at (hR : 1 ≤ R) (U : Fields a R) (i : Block a) (x : Coord a i) :
    ((fittedSource a f).size i:ℂ) * drift R i x (powerGradient f U i) =
      ∑ p, count a f p * (drift R i x (amp f U i p) / baseTrace f U p) := by
  let n := (a.fittedPlan.ks.get i:ℂ)
  let w := fun p : Labels a f => count a f p / baseTrace f U p / n
  have hn : n ≠ 0 := by unfold n; exact_mod_cast (Outside.fitted_size_pos a i).ne'
  have e : powerGradient f U i = fun y => ∑ p, w p * amp f U i p y := by
    funext y
    simp only [powerGradient]
    apply sum_congr rfl
    intro p _
    unfold w n amp count baseTrace FiniteSource.num
    rw [show (fittedSource a f).size i = a.fittedPlan.ks.get i from rfl]
    ring
  rw [e,drift_weighted hR i x w _ (amp_cont hR U i),mul_sum]
  apply sum_congr rfl
  intro p _
  change n * (count a f p / baseTrace f U p / n * _) = _
  rw [←mul_assoc,mul_div_cancel₀ _ hn]
  ring

theorem log_split (hR : 1 ≤ R) (U : Fields a R) (I : Finset (Block a)) (z : Product a) :
    (∑ p, count a f p * Complex.log (traceAt R (baseTrace f U) (amp f U) I z p)) =
      baseline f U + firstVariation f U I z + fittedH f U I z := by
  unfold baseline firstVariation fittedH powers
  simp_rw [linear_at hR]
  rw [sum_comm (s:=I),←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [←mul_sum,←sum_div,remainder,traceAt]
  ring

theorem baseline_real (hR : 1 ≤ R) (U : Fields a R) (sym : Reality.Symmetric U.u)
    (prep : PreparedColumn a f R) : baseline f U = conj (baseline f U) := by
  unfold baseline
  rw [map_sum]
  apply sum_congr rfl
  intro p _
  have e : baseTrace f U p = conj (baseTrace f U p) :=
    (fittedSource a f).P_real hR (support a hR) (Outside.FittedReference.symm a hR) sym p
  have pb : baseTrace f U p ∈ Complex.slitPlane :=
    Or.inl ((by norm_num : (0:ℝ) < 99/100).trans_le ((fitted_safe hR U prep).base p))
  rw [count,map_mul,map_natCast,← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi pb),← e]

theorem power_identity (hR : 1 ≤ R) (U : Fields a R) (prep : PreparedColumn a f R)
    (z : Product a) :
    (∏ p : Labels a f, (∑ i, ∑ j, (fittedNode f U i (grid R i (z i) j))^p.val)^
      (fittedSource a f).multiplicity p) =
      (Outside.ExteriorProduct.traces a f:ℂ) *
      Complex.exp (baseline f U + firstVariation f U univ z + fittedH f U univ z) := by
  rw [← log_split hR]
  simp only [Outside.ExteriorProduct.traces,Complex.ofReal_prod,Complex.exp_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [trace_all hR]
  exact Outside.ExteriorProduct.power_restore
    (Outside.physical_trace_ne p U _ (fun i => grid_bound hR i (z i)) (prep.cost p))
    (Outside.physical_aligned_pos p) _

#print axioms linear_at
#print axioms log_split
#print axioms baseline_real
#print axioms power_identity
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
