import QuantTopKernel

/-! The high second moment has mass one. The low second moment is
paid by its own small budget. Neither estimate uses a count of blocks. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.TopKernel
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

theorem weighted {ι : Type} [Fintype ι] (H : ι → Prop) [DecidablePred H]
    (m : ι → ℝ) (g : ι → ℂ) (r : ℂ) {e B : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hi : ∑ i, (if H i then m i else 0) = 1)
    (lo : ∑ i, (if H i then 0 else m i) ≤ e)
    (close : ∀ i, H i → ‖g i - r‖ ≤ 30*e*B^2)
    (small : ∀ i, ‖g i‖ ≤ 16*B^2) :
    ‖(∑ i, (m i:ℂ)*g i) - r‖ ≤ 46*e*B^2 := by
  let A := fun i => if H i then m i else 0
  let L := fun i => if H i then 0 else m i
  have E : ∑ i, (A i:ℂ)*r = r := by
    rw [← Finset.sum_mul,← Complex.ofReal_sum,show ∑ i, A i = 1 from hi,Complex.ofReal_one,one_mul]
  have C (i : ι) : ‖(m i:ℂ)*g i - (A i:ℂ)*r‖ ≤
        A i * (30*e*B^2) + L i * (16*B^2) := by
    by_cases h : H i
    · simp only [A,L,if_pos h,zero_mul,add_zero,← mul_sub,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left (close i h) (hm i)
    · simp only [A,L,if_neg h,Complex.ofReal_zero,zero_mul,sub_zero,zero_add,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left (small i) (hm i)
  calc
    _ = ‖∑ i, ((m i:ℂ)*g i - (A i:ℂ)*r)‖ := by rw [sum_sub_distrib,E]
    _ ≤ ∑ i, (A i * (30*e*B^2) + L i * (16*B^2)) :=
      (norm_sum_le _ _).trans (sum_le_sum (fun i _ => C i))
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,show ∑ i, A i = 1 from hi]
      have b : ∑ i, L i ≤ e := lo
      linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg B)]

theorem budget {a : Sample} {f : ℕ → ℕ} {R B e : ℝ}
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (m : ↥(powers a f) → ℝ) (hm : ∀ p, 0 ≤ m p)
    (hi : ∑ p : ↥(powers a f), (if standard a.M < p.val then m p else 0) = 1)
    (lo : ∑ p : ↥(powers a f), (if standard a.M < p.val then 0 else m p) ≤ e)
    (near : ∀ p : ↥(powers a f), standard a.M < p.val → |ratio p - 1| ≤ e)
    (hb : 0 < B) (he : e ≤ 1/2)
    (hphase : (Moments.cutoff (index a.u):ℝ) * (|topTau a f| * (B+1)) ≤ e)
    {u v : Index a → Disk R}
    (hu : ∀ p, ‖(fittedSource a f).P (laws a R) u p - 1‖ ≤ e)
    (hv : ∀ p, ‖(fittedSource a f).P (laws a R) v p - 1‖ ≤ e)
    {z y : ℂ} (hz : ‖z‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(∑ p, (m p:ℂ) * combined p u v z y) - z*y‖ ≤ 46*e*B^2 := by
  refine weighted (fun p : ↥(powers a f) => standard a.M < p.val) m
    (fun p => combined p u v z y) (z*y) hm hi lo ?_ ?_
  · intro p h
    exact pair_close (phase_pos hf reg p) (ratio_bounds p).1 (ratio_bounds p).2 (near p h)
      he (phase_short hb hphase p) hz hy (hu p) (hv p)
  · intro p
    exact pair_bound (phase_pos hf reg p) (ratio_bounds p).1 (ratio_bounds p).2
      he (phase_short hb hphase p) hz hy (hu p) (hv p)

#print axioms weighted
#print axioms budget
end OPAC038.Torus.Iterated.Fitted.Outside.TopKernel

