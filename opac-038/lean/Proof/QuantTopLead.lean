import QuantTopTaylor
import QuantTopPhase
import QuantTopMass

/-! Single-frequency comparison and exact summation of the retained
linear and quadratic terms. The correction from the aligned trace
is controlled even when the top frequency in scaled units is tiny. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.TopKernel
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R B e : ℝ}

def firstMass (p : ↥(powers a f)) :=
  (Sweep.cycles f p.val:ℝ)*phase p/(N a:ℝ)^2

def mainTerm (p : ↥(powers a f)) (z : ℂ) :=
  Complex.I * ((Sweep.cycles f p.val * p.val : ℕ):ℂ) *
    (topTau a f:ℂ) * z / (N a:ℂ)^2 - (topMass a f p:ℂ) * (z^2/2)

def gradientTerm (p : ↥(powers a f)) (z : ℂ) (R : ℝ) :=
  (fittedSource a f).num p (first a) z /
    (fittedSource a f).P (laws a R) (0 : Index a → Disk R) p

theorem grad_eq (p : ↥(powers a f)) (z : ℂ) (R : ℝ) :
    gradientTerm p z R =
      ((Sweep.cycles f p.val:ℂ)/(N a:ℂ)^2) *
      oneTerm (phase p) (ratio p) z
        ((fittedSource a f).P (laws a R) (0 : Index a → Disk R) p) := by
  rw [gradientTerm,FiniteSource.num,top_A,oneTerm,
    show (fittedSource a f).size (first a) = N a from rfl,
    show (fittedSource a f).multiplicity p = Sweep.cycles f p.val from rfl]
  ring

theorem main_eq (p : ↥(powers a f)) (z : ℂ) :
    mainTerm p z =
      ((Sweep.cycles f p.val:ℂ)/(N a:ℂ)^2) *
        (Complex.I * (phase p:ℂ) * z - (phase p:ℂ)^2*z^2/2) := by
  rw [mainTerm,phase,topMass]
  push_cast
  ring

theorem grad_high (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    {z : ℂ} (hb : 1 ≤ B) (hz : ‖z‖ ≤ B) (he : e ≤ 1/2)
    (p : ↥(powers a f)) (hs : phase p * B ≤ e) (hw : |ratio p - 1| ≤ e * phase p)
    (hp : ‖(fittedSource a f).P (laws a R) (0 : Index a → Disk R) p - 1‖ ≤ e * phase p) :
    ‖gradientTerm p z R - mainTerm p z‖ ≤ topMass a f p * (9*e*B^2) := by
  rw [grad_eq,main_eq,← mul_sub,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (oneTerm_close (phase_pos hf reg p) hb he hs hz hw hp) (by positivity)).trans_eq ?_
  rw [phase,topMass]
  ring

theorem grad_low (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    {z : ℂ} (hz : ‖z‖ ≤ B) (he : e ≤ 1/2)
    (p : ↥(powers a f)) (hs : phase p * B ≤ e)
    (hp : ‖(fittedSource a f).P (laws a R) (0 : Index a → Disk R) p - 1‖ ≤ e) :
    ‖gradientTerm p z R‖ ≤ firstMass p * (4*B) := by
  rw [grad_eq,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (oneTerm_bound (phase_pos hf reg p) (ratio_bounds p).1 (ratio_bounds p).2 he hs hz hp)
    (by positivity)).trans_eq ?_
  rw [firstMass]
  ring

theorem leading_sum (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (z : ℂ) :
    (∑ p : ↥(powers a f), if standard a.M < p.val then mainTerm p z else 0) =
      Complex.I * ((∑ p : ↥(powers a f), if standard a.M < p.val then
      Sweep.cycles f p.val * p.val else 0 : ℕ):ℂ) * (topTau a f:ℂ) * z /
        (N a:ℂ)^2 - z^2/2 := by
  have m := topMass_high hf reg
  let S := univ.filter (fun p : ↥(powers a f) => standard a.M < p.val)
  have mh : ∑ p ∈ S, (topMass a f p:ℂ) = 1 := by
    rw [← Complex.ofReal_sum,show ∑ p ∈ S, topMass a f p = 1 by unfold S; rw [sum_filter]; exact m]
    norm_num
  rw [← sum_filter,← sum_filter]
  simp only [mainTerm,sum_sub_distrib,← Finset.sum_div,← Finset.sum_mul,← Finset.mul_sum,
    Nat.cast_sum]
  change _ - (∑ p ∈ S, (topMass a f p:ℂ)) * (z^2/2) = _
  rw [mh,one_mul]

#print axioms grad_high
#print axioms grad_low
#print axioms leading_sum
end OPAC038.Torus.Iterated.Fitted.Outside.TopKernel

