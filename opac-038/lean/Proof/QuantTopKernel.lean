import QuantTopScalar
import PhysicalTrace
import FittedReference

/-! Identification of the genuine top diagonal power term with the
frequency mass times the product of two normalized exponentials. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

namespace TopKernel

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def ratio (p : ↥(powers a f)) := (N a:ℝ)/(fittedSource a f).aligned p
def phase (p : ↥(powers a f)) : ℝ := (p.val:ℝ)*topTau a f

theorem ratio_bounds (p : ↥(powers a f)) : 0 ≤ ratio p ∧ ratio p ≤ 1 := by
  have pos := physical_aligned_pos p
  exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,
    (div_le_one pos).mpr ((fittedSource a f).aligned_top p rfl)⟩

theorem phase_pos (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (p : ↥(powers a f)) : 0 < phase p := by
  have hp : 1 ≤ p.val := (mem_Icc.mp (mem_filter.mp p.property).1).1
  have hn : 0 < N a := fitted_size_pos a (first a)
  have hm := topMoment_pos hf reg
  unfold phase topTau
  positivity

theorem phase_short {B e : ℝ} (hb : 0 < B)
    (h : (Moments.cutoff (index a.u):ℝ) * (|topTau a f| * (B+1)) ≤ e)
    (p : ↥(powers a f)) : phase p * B ≤ e := by
  have hp : (p.val:ℝ) ≤ Moments.cutoff (index a.u) :=
    Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp p.property).1).2
  rw [phase,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (le_abs_self _) (by linarith only [hb] : B ≤ B+1) hb.le (abs_nonneg _))
    (Nat.cast_nonneg _)).trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans h)

theorem top_A (p : ↥(powers a f)) (z : ℂ) :
    (fittedSource a f).A p (first a) z =
      (ratio p:ℂ) * (Complex.exp (Complex.I * (phase p:ℂ) * z) - 1) := by
  have d : (fittedSource a f).depth (first a) = 0 := rfl
  have sz : (fittedSource a f).size (first a) = N a := rfl
  rw [FiniteSource.A,fitted_weight_sum,FiniteSource.weight,d,sz,width_first,ratio,phase,
    show (fittedSource a f).frequency p = p.val from rfl]
  push_cast
  rw [mul_zero,Complex.exp_zero,mul_one,← mul_assoc Complex.I]

def combined (p : ↥(powers a f)) (u v : Index a → Disk R) (z y : ℂ) :=
  quot (phase p) (ratio p) z ((fittedSource a f).P (laws a R) u p) *
  quot (phase p) (ratio p) y ((fittedSource a f).P (laws a R) v p)

theorem factor (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (p : ↥(powers a f)) (u v : Index a → Disk R) (z y : ℂ) :
    (fittedSource a f).coeff (laws a R) u v p (first a) z *
      (fittedSource a f).A p (first a) y =
      (((Sweep.cycles f p.val:ℝ) * (phase p)^2 / (N a:ℝ)^2 : ℝ):ℂ) *
         combined p u v z y := by
  rw [FiniteSource.coeff,FiniteSource.num,top_A,top_A,combined]
  push_cast
  exact recover (phase_pos hf reg p) (ratio p) z y _ _

#print axioms factor
#print axioms phase_short
end TopKernel
end OPAC038.Torus.Iterated.Fitted.Outside

