import QuantRateExteriorGroup
import QuantRateTopBase
import QuantPairCancel
import QuantLaterIdeal
import QuantGap

/-! The low-band first radial coefficient, including the first block.
The high-frequency tail is estimated separately at later labels. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
open Tilt.Growth Coupled

def driftPower (a : Sample) (f : ℕ → ℕ) (i : Index a) :=
  ∑ k : ↥(powers a f), if standard a.M < k.val then (0:ℝ) else
    (Sweep.cycles f k.val : ℝ)*k.val * exp (-(k.val:ℝ)*(fittedSource a f).depth i) /
      (fittedSource a f).aligned k

namespace Drift

def allPower (a : Sample) (f : ℕ → ℕ) (i : Index a) :=
  ∑ k : ↥(powers a f), (Sweep.cycles f k.val : ℝ)*k.val *
    exp (-(k.val:ℝ)*(fittedSource a f).depth i) / (fittedSource a f).aligned k

theorem top (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    |driftPower a f (first a)| * (fittedSource a f).width (first a) ≤ N a := by
  have ht : 0 ≤ topTau a f := by unfold topTau; positivity
  have hn : 0 < (N a:ℝ) := by exact_mod_cast (fitted_size_pos a (first a))
  have small : step a.M^2 ≤ 1 := by
    obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
    exact (pow_le_pow_left₀ sp.le sm 2).trans (by norm_num)
  have nn : 0 ≤ driftPower a f (first a) := by
    apply sum_nonneg
    intro k _
    have h := physical_aligned_pos k
    split <;> positivity
  rw [abs_of_nonneg nn,width_first,driftPower,sum_mul]
  refine le_trans ?_ (mul_le_of_le_one_left hn.le ((TopKernel.first_low_rate hf reg).trans small))
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  have b : (N a:ℝ) ≤ (fittedSource a f).aligned k := (fittedSource a f).aligned_top k rfl
  split
  · simp
  rw [show (fittedSource a f).depth (first a) = 0 from rfl,mul_zero,Real.exp_zero,mul_one]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hn b) ht).trans_eq ?_
  rw [TopKernel.firstMass,TopKernel.phase]
  field_simp
  <;> ring

theorem all_moment (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) :
    allPower a f i.succ * laterDepth a i * laterDim a i = jetMoment a f i 1 := by
  rw [allPower,jetMoment,sum_mul,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [FiniteSource.realWeight,jet_later_size,depth_later,pow_one,
    show (fittedSource a f).multiplicity k = Sweep.cycles f k.val from rfl,
    show (fittedSource a f).frequency k = k.val from rfl]
  ring

theorem high_loss (hf : Profile a.n f) (i : Fin a.tail.length) :
    |allPower a f i.succ - driftPower a f i.succ| ≤ 2*(15:ℝ)^15 := by
  have mp : 1 ≤ (a.M:ℝ) := by exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling;omega)
  have dn : (a.n:ℝ) ≤ 2*(a.M:ℝ)^2 := by
    have w : (a.n:ℝ) ≤ (a.M:ℝ)*a.M+a.M := by exact_mod_cast a.S.toSampling.upperSquare
    nlinarith only [w,mp]
  have lo : 1 ≤ (N a:ℝ) := by exact_mod_cast (fitted_size_pos a (first a))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a.M:ℝ)^2)
  rw [allPower,driftPower,← sum_sub_distrib,depth_later]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  have u := mul_le_mul_of_nonneg_right ((active_degree hf).trans dn)
    (by positivity : (0:ℝ) ≤ 15^15)
  rw [sum_mul] at u
  refine le_trans ?_ (u.trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  split
  · rename_i hi
    have b : 1 ≤ (fittedSource a f).aligned k := lo.trans ((fittedSource a f).aligned_top k rfl)
    rw [sub_zero,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity) b) (sq_nonneg _)).trans
      ((le_of_eq (by ring : _ = (k.val:ℝ)*Sweep.cycles f k.val *
        ((a.M:ℝ)^2*exp (-(k.val:ℝ)*laterDepth a i)))).trans
        (mul_le_mul_of_nonneg_left (above_decay a i _ hi) (by positivity)))
  · rw [sub_self,abs_zero,zero_mul]; positivity

#print axioms top
#print axioms all_moment
#print axioms high_loss
end Drift
end OPAC038.Torus.Iterated.Fitted.Outside
