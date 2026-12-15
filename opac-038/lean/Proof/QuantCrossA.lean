import FittedPowers

/-!
# One active power on the full spatial disk

The prefix ratio is retained in the later-block estimate. The large
frequency bound uses the mean value theorem for the exponential on a
complex disk, so the factor in front of the prefix ratio is exactly one.
-/
noncomputable section
open Real Finset Metric
namespace OPAC038.Coupled.FiniteSource

theorem exp_delta {D : ℝ} {z : ℂ} (hz : ‖z‖ ≤ D) :
    ‖Complex.exp z - 1‖ ≤ Real.exp D * D := by
  have dp := (norm_nonneg _).trans hz
  have f : ∀ x ∈ closedBall (0:ℂ) D,
      HasDerivWithinAt Complex.exp (Complex.exp x) (closedBall 0 D) x :=
    fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt
  have h : ∀ x ∈ closedBall (0:ℂ) D, ‖Complex.exp x‖ ≤ Real.exp D := by
    intro x hx
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm x).trans (by simpa [mem_closedBall] using hx))
  have p := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le f h (convex_closedBall _ _)
    (mem_closedBall_self dp) (show z ∈ closedBall (0:ℂ) D by simpa [mem_closedBall] using hz)
  rw [Complex.exp_zero,sub_zero] at p
  exact p.trans (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le)

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] {s : FiniteSource ι κ} {B : ℝ}

omit [LinearOrder ι] in
theorem A_exp (s : FiniteSource ι κ) (p : κ) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖s.A p i z‖ ≤ s.realWeight p i / s.aligned p *
      (Real.exp ((s.frequency p:ℝ) * s.amplitude B i) * ((s.frequency p:ℝ) * s.amplitude B i)) := by
  have eq : (∑ j, s.weight p j) = (s.aligned p : ℂ) := by
    simp only [weight_real,aligned,Complex.ofReal_sum]
  rw [A,norm_mul,eq,weight_real,← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (s.weight_nonneg p i) (s.aligned_nonneg p))]
  refine mul_le_mul_of_nonneg_left (exp_delta ?_) (div_nonneg (s.weight_nonneg p i) (s.aligned_nonneg p))
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,amplitude,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hz])
    (abs_nonneg _)) (Nat.cast_nonneg _)

theorem Hierarchy.A_later (h : s.Hierarchy B) (p : κ) (i : ι) (hi : i ≠ s.top)
    {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖s.A p i z‖ ≤ ((s.size i:ℝ)/s.previous i) * (B+1) * |s.width i| *
      (s.frequency p:ℝ) * Real.exp (-(s.frequency p : ℝ)*s.depth i / 4) := by
  have hp := h.before i hi
  have fp := Nat.cast_nonneg (α:=ℝ) (s.frequency p)
  have ap := s.amplitude_nonneg h.nonneg i
  have bp := h.nonneg
  refine (s.A_exp p i hz).trans ?_
  refine (mul_le_mul_of_nonneg_right (s.ratio_earlier p i hp (h.separated i hi))
      (by positivity : 0 ≤ Real.exp ((s.frequency p:ℝ)*s.amplitude B i) *
       ((s.frequency p:ℝ)*s.amplitude B i))).trans ?_
  have e : -(s.frequency p:ℝ)*(s.depth i/2) + s.frequency p * s.amplitude B i ≤
      -(s.frequency p:ℝ)*s.depth i/4 := by
    linarith only [mul_le_mul_of_nonneg_left (h.widths i hi) fp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e)
    (by positivity : 0 ≤ ((s.size i:ℝ)/s.previous i) * (B+1) * |s.width i| * (s.frequency p:ℝ)))
  rw [Real.exp_add]
  unfold amplitude
  exact le_of_eq (by ring)

theorem Hierarchy.A_top (h : s.Hierarchy B) (p : κ) {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖s.A p s.top z‖ ≤ 2 * (B+1) * |s.width s.top| * (s.frequency p:ℝ) := by
  have pos : (0:ℝ) < s.aligned p :=
    lt_of_lt_of_le (by exact_mod_cast h.topPos) (s.aligned_top p h.topZero)
  have t := h.topWidth p
  have x := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (s.frequency p)) (s.amplitude_nonneg h.nonneg s.top)
  have r := (div_le_one pos).mpr (s.aligned_single p s.top)
  have e : Real.exp ((s.frequency p:ℝ) * s.amplitude B s.top) ≤ 2 := by
    linarith only [one_quarter x t]
  refine (s.A_exp p s.top hz).trans ?_
  refine (mul_le_mul r (mul_le_mul_of_nonneg_right e x) (mul_nonneg (Real.exp_pos _).le x)
    zero_le_one).trans_eq ?_
  unfold amplitude
  ring

#print axioms exp_delta
#print axioms Hierarchy.A_later
#print axioms Hierarchy.A_top
end OPAC038.Coupled.FiniteSource

