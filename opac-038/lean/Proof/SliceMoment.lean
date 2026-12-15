import SlicePower
import SliceSym
import SliceWeight

/-!
# Squared exponential moment after subtracting the sample mean

Under the full compact law, the clipped statistic and the normalized
trace may be dependent. The two marginal moment bounds suffice because
the pointwise exponential of the new square is bounded by their average.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Compact.Powers
open Ensemble ExpTilt
variable {N p : ℕ} {R D : ℝ} {μ : Measure ℝ}

theorem exp_half_add (a b : ℝ) : exp ((a+b)/2) ≤ (exp a + exp b)/2 := by
  have v := sq_nonneg (exp (a/2) - exp (b/2))
  rw [sub_sq,← exp_nat_mul,← exp_nat_mul,mul_assoc,← exp_add] at v
  push_cast at v
  rw [show 2*(a/2) = a by ring,show 2*(b/2) = b by ring,
    show a/2 + b/2 = (a+b)/2 by ring] at v
  linarith only [v]

theorem centering_bound {x y z : ℝ} (w : |z-x| ≤ 6*|y|) :
    exp (z^2/1152) ≤ (exp (x^2/288)+exp (y^2/8))/2 := by
  have sq := pow_le_pow_left₀ (abs_nonneg _) w 2
  rw [sq_abs,mul_pow,sq_abs] at sq
  apply le_trans _ (exp_half_add _ _)
  exact exp_le_exp.mpr (by linarith only [sq,sq_nonneg (z-2*x)])

theorem two_marginals {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X Y W : Ω → ℝ} (mw : Measurable W) (w : ∀ x, |W x-X x| ≤ 6*|Y x|)
    (a : Integrable (fun x => exp ((X x)^2/288)) ν)
    (b : (∫ x, exp ((X x)^2/288) ∂ν) ≤ 30)
    (c : Integrable (fun x => exp ((Y x)^2/8)) ν)
    (d : (∫ x, exp ((Y x)^2/8) ∂ν) ≤ 30) :
    Integrable (fun x => exp ((W x)^2/1152)) ν ∧
      (∫ x, exp ((W x)^2/1152) ∂ν) ≤ 30 := by
  have m : Measurable (fun x => exp ((W x)^2/1152)) :=
    ((mw.pow_const (2:ℕ)).div_const 1152).exp
  have hi : Integrable (fun x => (exp ((X x)^2/288)+exp ((Y x)^2/8))/2) ν :=
    (a.add'' c).div_const _
  have i : Integrable (fun x => exp ((W x)^2/1152)) ν := by
    apply hi.mono' m.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact centering_bound (w x)
  refine ⟨i,(integral_mono i hi (fun x => centering_bound (w x))).trans ?_⟩
  rw [integral_div,integral_add a c]
  linarith only [b,d]

theorem trace_moment_of_center [IsFiniteMeasure μ] [NoAtoms μ]
    (nz : μ ≠ 0) (pd : 0 < D) (supp : ∀ᵐ x ∂μ, |x| ≤ D)
    (hp : 0 < p) (zero : average μ p (fun t => t) = 0) :
    Integrable (fun x : Fin p → ℝ => exp (((∑ i, x i)/D)^2/8)) (law μ p) ∧
      (∫ x, exp (((∑ i, x i)/D)^2/8) ∂law μ p) ≤ 30 := by
  cases p with
  | zero => omega
  | succ n =>
    have z := mass_pos nz pd.le supp n
    obtain ⟨B,_⟩ := density nz pd.le supp n
    constructor
    · apply law_integrable z
      have c : Continuous (fun x : Fin (n+1) → ℝ => ∑ i, x i) :=
        continuous_finset_sum _ fun i _ => continuous_apply _
      exact box_integrable B ((delta_cont.pow 2).mul ((((c.div_const D).pow 2).div_const 8).rexp))
    · rw [law_integral z]
      have a := square_moment nz pd supp n (f:=fun x => x) (L:=1)
        continuous_id' (fun x y => by simp) one_pos
      simpa only [standard,S,zero,sub_zero,one_mul] using a

theorem centered_marginal [IsFiniteMeasure μ] [NoAtoms μ]
    (nz : μ ≠ 0) (rp : 0 < R) (supp : ∀ᵐ x ∂μ, |x| ≤ 3*R)
    (hp : 0 < p) (zero : average μ p (fun t => t) = 0)
    (shift : ∀ x : Fin p → ℝ,
      |clipped μ p R (fun i => x i - (∑ j, x j)/(p:ℝ)) - clipped μ p R x| ≤ 2*|∑ j, x j|/R) :
    Integrable (fun x : Fin p → ℝ =>
      exp ((clipped μ p R (fun i => x i - (∑ j, x j)/(p:ℝ)))^2/1152)) (law μ p) ∧
    (∫ x, exp ((clipped μ p R (fun i => x i - (∑ j, x j)/(p:ℝ)))^2/1152)
      ∂law μ p) ≤ 30 := by
  obtain ⟨c,d⟩ := trace_moment_of_center nz (by positivity : 0 < 3*R) supp hp zero
  cases p with
  | zero => omega
  | succ n =>
    obtain ⟨a,b⟩ := clipped_moment nz rp supp n
    have w := (clipped_measurable μ (n+1) rp).comp (Slice.center_cont (n+1)).measurable
    apply two_marginals w _ a b c d
    intro x
    apply (shift x).trans
    rw [abs_div,abs_of_pos (by positivity : 0 < 3*R)]
    exact le_of_eq (by field_simp;ring)

theorem centered_moment (pn : 1 ≤ N) (hr : 1 ≤ R) (hp : 0 < p) :
    let μ := gaussian N (3*R)
    Integrable (fun x => exp ((clipped μ p R (Slice.center x))^2/1152)) (law μ p) ∧
      (∫ x, exp ((clipped μ p R (Slice.center x))^2/1152) ∂law μ p) ≤ 30 := by
  have hd : 1 ≤ 3*R := by linarith
  have rp : 0 < R := by linarith
  exact centered_marginal (gaussian_ne_zero pn hd) rp (gaussian_support _ _) hp
    (trace_center pn hd p) (clipped_center _ rp hp)

theorem centered_pushforward (pn : 1 ≤ N) (hr : 1 ≤ R) (hp : 0 < p) :
    let μ := gaussian N (3*R)
    let ν := Measure.map Slice.center (law μ p)
    Integrable (fun x => exp ((clipped μ p R x)^2/1152)) ν ∧
      (∫ x, exp ((clipped μ p R x)^2/1152) ∂ν) ≤ 30 := by
  intro μ ν
  have m : Measurable (fun x => exp ((clipped μ p R x)^2/1152)) :=
    (((clipped_measurable μ p (by linarith : 0 < R)).pow_const (2:ℕ)).div_const 1152).exp
  have c := (Slice.center_cont p).measurable
  obtain ⟨i,b⟩ := centered_moment pn hr hp
  refine ⟨(integrable_map_measure m.aestronglyMeasurable c.aemeasurable).mpr i,?_⟩
  exact (integral_map c.aemeasurable m.aestronglyMeasurable).le.trans b

theorem centered_trace (hp : 0 < p) (ν : Measure (Fin p → ℝ)) :
    ∀ᵐ x ∂Measure.map Slice.center ν, ∑ i, x i = 0 := by
  have m : MeasurableSet {x : Fin p → ℝ | ∑ i, x i = 0} :=
    (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i)
      continuous_const).measurableSet
  exact (ae_map_iff (Slice.center_cont p).measurable.aemeasurable m).mpr
    (ae_of_all _ (Slice.center_trace hp))

theorem centered_box_inclusion (hp : 0 < p) (R : ℝ) :
    (escaped p (R/64))ᶜ ⊆ Slice.center ⁻¹' (escaped p (R/32))ᶜ := by
  intro x hx
  have small (i : Fin p) : |x i| < R/64 :=
    lt_of_not_ge (fun h => hx (show x ∈ escaped p (R/64) from ⟨i,h⟩))
  have mean : |(∑ j, x j)/(p:ℝ)| ≤ R/64 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (p:ℝ)),div_le_iff₀ (by positivity),mul_comm]
    exact Slice.trace_bound (fun i => (small i).le)
  change ¬ ∃ i, R/32 ≤ |Slice.center x i|
  rintro ⟨i,hi⟩
  have h := abs_sub (x i) ((∑ j, x j)/(p:ℝ))
  rw [Slice.center] at hi
  linarith only [h,mean,small i,hi]

theorem centered_box_mass {d : ℕ} (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    1 - exp (-(N:ℝ)) ≤
      (Measure.map Slice.center (referenceLaw N d R)).real (escaped (d+1) (R/32))ᶜ := by
  haveI := reference_probability big dn
  rw [measureReal_def,Measure.map_apply (Slice.center_cont _).measurable
    (escaped_measurable _ _).compl]
  exact (box_mass big dn).trans (measureReal_mono (centered_box_inclusion (by omega) R))

end OPAC038.Compact.Powers
