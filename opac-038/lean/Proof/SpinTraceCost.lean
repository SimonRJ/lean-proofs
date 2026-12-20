import CoupledTrace
import SpinMixed

/-!
# A common trace budget for the mixed power logarithm

The denominator is evaluated at the first family of laws. The second
family may change every block and may use a different displacement.
The same envelope controls all choices of intermediate blocks.
-/
noncomputable section
open MeasureTheory Finset Real

namespace OPAC038.Torus.Iterated.Fitted.Spin
variable {ι : Type} [Fintype ι] {w w' : ι → ℂ} {cost : ι → ℝ}

/-- The sum of the absolute *changes* must fit inside the half-disk.
    A bound on the sum after cancellation would not suffice. -/
theorem normalized_changes (hw : ∀ i, ‖w i‖ ≤ cost i) (hw' : ∀ i, ‖w' i‖ ≤ cost i)
    (hc : ∑ i, cost i ≤ 1/5) :
    4/5 ≤ ‖1 + ∑ i, w i‖ ∧
    ∑ i, ‖(w' i - w i) / (1 + ∑ j, w j)‖ ≤ 1/2 := by
  have u : ‖∑ i, w i‖ ≤ 1/5 :=
    (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hw i).trans hc)
  have h : 4/5 ≤ ‖1 + ∑ i, w i‖ := by
    have v := norm_sub_le (1 + ∑ i, w i) (∑ i, w i)
    rw [add_sub_cancel_right,norm_one] at v
    linarith only [u,v]
  have n : ∑ i, ‖w' i - w i‖ ≤ 2/5 := by
    calc
      _ ≤ ∑ i, (cost i + cost i) := sum_le_sum fun i _ =>
        (norm_sub_le _ _).trans (add_le_add (hw' i) (hw i))
      _ ≤ 2/5 := by rw [sum_add_distrib]; linarith only [hc]
  refine ⟨h,?_⟩
  simp only [norm_div,← Finset.sum_div]
  rw [div_le_iff₀ (by linarith only [h] : 0 < ‖1 + ∑ i, w i‖)]
  linarith only [n,h]

/-- No branch ambiguity arises when factoring a perturbed trace by
    its reference trace. This includes a change of several blocks. -/
theorem log_trace_add {P d : ℂ} (hp : ‖P - 1‖ ≤ 1/5) (hd : ‖d/P‖ ≤ 1/2) :
    Complex.log (P + d) - Complex.log P = Complex.log (1 + d/P) := by
  have nP : P ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at hp
    norm_num at hp
  have n : 1 + d/P ≠ 0 := by
    intro h
    rw [show d/P = -1 by linear_combination h,norm_neg,norm_one] at hd
    norm_num at hd
  let Z := Complex.log P + Complex.log (1 + d/P)
  have e : Complex.exp Z = P+d := by
    rw [show Z = _ from rfl,Complex.exp_add,Complex.exp_log nP,Complex.exp_log n,
      mul_add,mul_one,mul_div_cancel₀ _ nP]
  have u := Complex.norm_log_one_add_half_le_self
    (hp.trans (by norm_num : (1:ℝ)/5 ≤ 1/2))
  rw [add_sub_cancel] at u
  have b : ‖Z‖ ≤ 3/2 := by
    apply (norm_add_le _ _).trans
    linarith only [u,hp,hd,Complex.norm_log_one_add_half_le_self hd]
  have im := abs_le.mp ((Complex.abs_im_le_norm Z).trans b)
  rw [← e,Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
  exact add_sub_cancel_left _ _

end OPAC038.Torus.Iterated.Fitted.Spin

namespace OPAC038.Coupled.FiniteSource
open OPAC038.Torus.Iterated.Fitted.Spin
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] {R : ℝ}
variable (s : FiniteSource ι κ)

omit [LinearOrder ι] in
theorem trace_top_tenth (hr : 0 ≤ R) (p : κ) (hd : s.depth s.top = 0)
    (hp : 0 < s.size s.top)
    (width : (s.frequency p : ℝ) * s.amplitude R s.top ≤ 1/100) :
    s.traceCost R p s.top ≤ 1/10 := by
  rw [real_traceCost]
  let x := (s.frequency p : ℝ) * s.amplitude R s.top
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (s.amplitude_nonneg hr s.top)
  have hpos : (0:ℝ) < s.aligned p :=
    lt_of_lt_of_le (by exact_mod_cast hp) (s.aligned_top p hd)
  have ratio : s.realWeight p s.top / s.aligned p ≤ 1 :=
    (div_le_one hpos).mpr (s.aligned_single p s.top)
  have b : 0 ≤ 3 * (Real.exp x - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hx))
  apply (mul_le_mul_of_nonneg_right ratio b).trans
  rw [one_mul]
  change x ≤ 1/100 at width
  have t := Real.exp_bound_div_one_sub_of_interval hx (by linarith only [width])
  have r : (1:ℝ)/(1-x) ≤ 31/30 := by
    rw [div_le_iff₀ (by linarith only [width] : 0 < 1-x)]
    linarith only [width]
  linarith only [t,r]

structure TightHierarchy (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  topZero : s.depth s.top = 0
  topPos : 0 < s.size s.top
  topWidth : ∀ p, (s.frequency p : ℝ) * s.amplitude R s.top ≤ 1/100
  before : ∀ j, j ≠ s.top → 0 < s.previous j
  depth : ∀ j, j ≠ s.top → 0 < s.depth j
  separated : ∀ j, j ≠ s.top → ∀ g, g < j → s.depth g ≤ s.depth j/2
  widths : ∀ j, j ≠ s.top → s.amplitude R j ≤ s.depth j/4
  budget : ∑ j ∈ Finset.univ.erase s.top, s.allowed R j ≤ 1/10

variable {s}

theorem TightHierarchy.hierarchy (h : s.TightHierarchy R) : s.Hierarchy R :=
  ⟨h.nonneg,h.topZero,h.topPos, fun p => (h.topWidth p).trans (by norm_num),
    h.before,h.depth,h.separated,h.widths,h.budget.trans (by norm_num)⟩

theorem TightHierarchy.trace (h : s.TightHierarchy R) (p : κ) :
    ∑ j, s.traceCost R p j ≤ 1/5 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.top)]
  have a := s.trace_top_tenth h.nonneg p h.topZero h.topPos (h.topWidth p)
  have b : ∑ j ∈ Finset.univ.erase s.top, s.traceCost R p j ≤ 1/10 := by
    refine (Finset.sum_le_sum ?_).trans h.budget
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    exact s.trace_later h.nonneg p j (h.before j ne) (h.depth j ne) (h.separated j ne) (h.widths j ne)
  linarith only [a,b]

variable (s) (μ ν : ι → Measure ℂ)
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

def traceTerm (u : ι → Disk R) (p : κ) (j : ι) :=
  ∫ y, s.A p j (node u j y) ∂μ j

def traceChange (u v : ι → Disk R) (p : κ) (j : ι) :=
  (s.traceTerm ν v p j - s.traceTerm μ u p j) / s.P μ u p

omit [LinearOrder ι] in
theorem traceTerm_bound (supp : ∀ j, ∀ᵐ y ∂μ j, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (p : κ) (j : ι) :
    ‖s.traceTerm μ u p j‖ ≤ s.traceCost R p j := by
  have h : ∀ᵐ y ∂μ j, ‖s.A p j (node u j y)‖ ≤ s.traceCost R p j := by
    filter_upwards [supp j] with y hy
    have hy' : ‖node u j y‖ ≤ R+1 :=
      (norm_add_le _ _).trans (by linarith [OPAC038.Coupled.size bu j y])
    unfold A traceCost
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (OPAC038.Torus.Dominance.exp_difference _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))) le_rfl) (by norm_num)
  simpa [traceTerm] using norm_integral_le_of_norm_le_const (μ:=μ j)
    (f:=fun y => s.A p j (node u j y)) h

variable {s μ ν} {u v : ι → Disk R}

theorem TightHierarchy.changes (h : s.TightHierarchy R)
    (hμ : ∀ j, ∀ᵐ y ∂μ j, ‖y‖ ≤ R) (hν : ∀ j, ∀ᵐ y ∂ν j, ‖y‖ ≤ R)
    (bu : ‖u‖ ≤ 1/8) (bv : ‖v‖ ≤ 1/8) (p : κ) :
    4/5 ≤ ‖s.P μ u p‖ ∧ ∑ j, ‖s.traceChange μ ν u v p j‖ ≤ 1/2 :=
  normalized_changes (s.traceTerm_bound μ hμ u bu p) (s.traceTerm_bound ν hν v bv p) (h.trace p)

theorem TightHierarchy.mix (h : s.TightHierarchy R)
    (hμ : ∀ j, ∀ᵐ y ∂μ j, ‖y‖ ≤ R) (hν : ∀ j, ∀ᵐ y ∂ν j, ‖y‖ ≤ R)
    (bu : ‖u‖ ≤ 1/8) (bv : ‖v‖ ≤ 1/8) (p : κ) :
    ‖logMix univ (s.traceChange μ ν u v p)‖ ≤
      (3/2) * offMass univ (s.traceChange μ ν u v p) :=
  logMix_bound _ _ (h.changes hμ hν bu bv p).2

/-- The exact discrepancy between the full log change and the sum
    of single-block log changes is the mixed logarithm. In particular
    equality holds for the principal logarithms, not only modulo 2πi. -/
theorem TightHierarchy.log_discrepancy (h : s.TightHierarchy R)
    (hμ : ∀ j, ∀ᵐ y ∂μ j, ‖y‖ ≤ R) (hν : ∀ j, ∀ᵐ y ∂ν j, ‖y‖ ≤ R)
    (bu : ‖u‖ ≤ 1/8) (bv : ‖v‖ ≤ 1/8) (p : κ) :
    Complex.log (s.P ν v p) - Complex.log (s.P μ u p) -
      (∑ j, (Complex.log (s.P μ u p + (s.traceTerm ν v p j - s.traceTerm μ u p j)) -
          Complex.log (s.P μ u p))) = logMix univ (s.traceChange μ ν u v p) := by
  have hp := (s.trace_bound μ hμ u bu p).trans (h.trace p)
  have step := (h.changes hμ hν bu bv p).2
  have hs (j : ι) : ‖s.traceChange μ ν u v p j‖ ≤ 1/2 :=
    (single_le_sum (f:=fun j => ‖s.traceChange μ ν u v p j‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)).trans step
  have eq : (s.P ν v p - s.P μ u p) / s.P μ u p = ∑ j, s.traceChange μ ν u v p j := by
    simp only [traceChange,traceTerm,← sum_div,sum_sub_distrib,P,add_sub_add_left_eq_sub]
  have norm : ‖(s.P ν v p - s.P μ u p) / s.P μ u p‖ ≤ 1/2 := by
    rw [eq]
    exact (norm_sum_le _ _).trans step
  have full := log_trace_add hp norm
  rw [add_sub_cancel,eq] at full
  rw [full,logMix]
  congr 1
  exact sum_congr rfl fun j _ => log_trace_add hp (d:=s.traceTerm ν v p j - s.traceTerm μ u p j)
    (hs j)

#print axioms normalized_changes
#print axioms TightHierarchy.trace
#print axioms TightHierarchy.changes
#print axioms TightHierarchy.mix
#print axioms TightHierarchy.log_discrepancy
end OPAC038.Coupled.FiniteSource
