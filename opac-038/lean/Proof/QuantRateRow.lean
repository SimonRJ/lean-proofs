import QuantVerified

/-! A row-specific fixed point estimate. A small forcing at one label
and a small sum of off-diagonal Lipschitz constants suffice, with no
uniform improvement of the diagonal required for that label. -/
noncomputable section
open MeasureTheory Metric Finset
namespace OPAC038.Coupled
variable {ι : Type} [Fintype ι] {R : ℝ} {laws : ι → Measure ℂ}
  [∀ i, IsProbabilityMeasure (laws i)] {G : Gradient ι R}
  {a q : ι → ℝ} {u : ι → Disk R}

theorem fixed_row (d : Data laws G a q) (top i : ι)
    (hu : u ∈ analyticSet ι R) (bu : ‖u‖ ≤ 1/8)
    (fix : iterate laws top G u = u) {B : ℝ}
    (base : ∀ z, ‖z‖ ≤ 16*R → ‖G 0 i z‖ ≤ B) :
    ‖u i‖ ≤ B + q i := by
  classical
  let c : ι → ℝ := Function.update a i (B/4)
  have d' : Data laws G c q := by
    refine ⟨d.radius,d.supp,d.gap,?_,d.analytic,d.kernel⟩
    intro j z hz
    by_cases e : j = i
    · subst j
      rw [show c i = B/4 from Function.update_self ..]
      linarith only [base z hz]
    · rw [show c j = a j from Function.update_of_ne e ..]
      exact d.base j z hz
  have h := iter_lip d top hu bu (zero_analytic ι R) (by simp) i
  rw [fix,Pi.zero_apply,sub_zero,sub_zero] at h
  have b := iter_size d' top i
  rw [show c i = B/4 from Function.update_self ..] at b
  have nn : 0 ≤ B := by
    have hr := d.radius
    exact (norm_nonneg _).trans (base 0 (by rw [norm_zero];linarith))
  linarith only [h,b,nn,(d.gap i).1,mul_le_mul_of_nonneg_left bu (d.gap i).1,
    norm_sub_norm_le (u i) (iterate laws top G 0 i)]

#print axioms fixed_row
end OPAC038.Coupled

open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

variable {R : ℝ}

theorem Solution.centre_norm (s : Solution a f R) (w : Widths a f R) (i : Index a) :
    ‖s.U.u i‖ ≤ ‖s.v i‖ + ‖s.v (first a)‖ := by
  have hp : 0 < (fittedSource a f).width (first a) := w.rad_pos
  have hi := hp.trans_le (w.rad_le i)
  rw [s.shift]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [← Coupled.ext_apply,Reality.centred_eq _ _ s.analytic _
    (by simpa only [mem_closedBall,dist_zero_right] using x.property)]
  refine (norm_sub_le _ _).trans (add_le_add (ext_norm _ _) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hp hi)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hi).mpr (w.rad_le i))).trans
    (ext_norm _ _)

theorem step_range (a : Sample) : 0 < step a.M ∧ step a.M ≤ 1 := by
  have b := step_small (Saddle.initial a.h) a.S.toSampling
  exact ⟨b.1,by linarith only [b.2]⟩

theorem step_sq_le (a : Sample) : step a.M ^ 2 ≤ step a.M := by
  simpa only [sq] using mul_le_of_le_one_right (step_range a).1.le (step_range a).2

def rateQ (a : Sample) : Index a → ℝ := fun _ => step a.M ^ 2 / 8

def rateCell (a : Sample) (D : ℝ) (i j : Index a) :=
  min (cellCap a i j) (if i = j then
      if i = first a then 1 else D * step a.M
      else step a.M^2 / (8*(blocks a:ℝ)))

theorem rateCell_nonneg {D : ℝ} (hD : 0 ≤ D) (i j : Index a) :
    0 ≤ rateCell a D i j := by
  have hs := (step_range a).1
  apply le_min (cellCap_nonneg a i j)
  split
  · split <;> positivity
  · positivity

theorem rateCell_off (D : ℝ) (i : Index a) :
    ∑ j ∈ @Finset.erase (Index a) (fun x y => Classical.propDecidable (x=y)) univ i,
      rateCell a D i j ≤ 8 * rateQ a i := by
  let S := @Finset.erase (Index a) (fun x y => Classical.propDecidable (x=y)) univ i
  let c := step a.M^2 / (8*(blocks a:ℝ))
  have h (j : Index a) (hj : j ∈ S) : rateCell a D i j ≤ c := by
    have ne : i ≠ j := Ne.symm ((@mem_erase (Index a)
      (fun x y => Classical.propDecidable (x=y)) _ _ _).mp hj).1
    unfold rateCell
    rw [if_neg ne]
    exact min_le_right _ _
  refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (f:=fun _ => c)
    (show S ⊆ univ from subset_univ S) (fun _ _ _ => by unfold c;positivity)).trans ?_)
  have hp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (blocks a:ℝ) * (step a.M^2 / (8*(blocks a:ℝ))) ≤ 8*(step a.M^2/8)
  rw [show (blocks a:ℝ) * (step a.M^2 / (8*(blocks a:ℝ))) = step a.M^2/8 by field_simp;ring]
  linarith only [sq_nonneg (step a.M)]

#print axioms Solution.centre_norm
#print axioms rateCell_off
end OPAC038.Torus.Iterated.Fitted.Outside

