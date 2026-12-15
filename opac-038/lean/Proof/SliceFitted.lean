import SliceHeights
import SliceRelative
import ShiftLabels

/-!
A single choice of the fitted integer row precedes the choice of the
cycle profile. These are estimates for its height residuals and compact
reference integrals. Identification with the actual torus density and
the global sign comparison are separate tasks.
-/
noncomputable section
open MeasureTheory Real
namespace OPAC038.Shift.Sample
open Tilt Tilt.Sweep Tilt.Growth Tilt.Layout Singletons
open Compact.Slice
variable (a : Sample)

theorem all_large {k : ℕ} (hk : k ∈ a.fittedPlan.ks) : 16 ≤ k := by
  have t := Labels.fitted_lower a.h a.S.toSampling a.g
    (Saddle.analyticHeights a.h a.S.toSampling a.g) k hk
  have u : (16:ℝ) ≤ k := by
    linarith only [t,show (10:ℝ)^11 ≤ log (a.M:ℝ) from a.large]
  exact_mod_cast u

theorem block_box {k p m : ℕ} (hk : k ∈ a.fittedPlan.ks)
    (eq : p+m = k) (pos : 1 ≤ m) {R t : ℝ} (big : 10^6 ≤ R)
    (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    (∫ x in Compact.Slice.cube p R, Compact.Slice.weight k x *
      exp (t*(padded k m R x)^2)) ≤ exp (4*(k:ℝ)*m) *
      (∫ x in Compact.Slice.cube k (R/64), Compact.Slice.weight k x) :=
  box_relative (a.all_large hk) eq pos big lo hi

theorem top_slice {d m : ℕ} (eq : d+1+m = Saddle.startBlock a.M) (pos : 1 ≤ m)
    (near : 9*Saddle.startBlock a.M ≤ 10*(d+1))
    {R s t : ℝ} (big : 10^6 ≤ R) (hs : |s| ≤ R*m) (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    let N := Saddle.startBlock a.M
    exp (s^2/2) * (∫ v in level d s R, Compact.Slice.weight N (restorePair (s,v)) *
       exp (t*(padded N m R (restorePair (s,v)))^2)) ≤
      exp (4*(N:ℝ)*m) * (∫ v in sectionBox (N-1) (R/32),
        Compact.Slice.weight N (restorePair (0,v))) := by
  have z : Saddle.startBlock a.M ∈ a.fittedPlan.ks := List.mem_cons_self
  exact trace_relative (a.all_large z) eq pos near big hs lo hi

theorem uniform_heights (f : ℕ → ℕ) (hf : Profile a.n f)
    (g : Sweep.Regular (index a.u) a.M f) :
    |(scale (index a.u):ℝ) - a.M/Saddle.alpha| < ScaleSum.errorBound (index a.u) a.M ∧
    Saddle.calibratedList (index a.u) a.M (a.L.length+1) 1 (Saddle.startBlock a.M)
      ((a.fittedPlan.b,a.y)::a.fittedPlan.rest) :=
  ⟨ScaleSum.fitted_calibration a.S.toSampling hf g.estimates,
    Saddle.calibrated_row a.h a.S.toSampling a.g a.fit hf g.estimates⟩

theorem cofinal_calibration (B : ℕ) :
    ∃ b : Sample, B ≤ b.n ∧ Reduction.Valid b.n b.row ∧
      534*p b.n ≤ 1000*b.profiles.length ∧
      ScaleSum.errorBound (index b.u) b.M * 2^(index b.u) ≤ 2*(scale (index b.u):ℝ) ∧
      ∀ f ∈ columns b.n, b.selected f = true →
        |(scale (index b.u):ℝ) - b.M/Saddle.alpha| < ScaleSum.errorBound (index b.u) b.M ∧
        Saddle.calibratedList (index b.u) b.M (b.L.length+1) 1 (Saddle.startBlock b.M)
          ((b.fittedPlan.b,b.y)::b.fittedPlan.rest) ∧
        b.comparison f < ⊤ ∧ b.mass f (b.core f)ᶜ ≤ b.expense f := by
  obtain ⟨b,hb⟩ := unbounded B
  refine ⟨b,hb,b.fit.valid,eligible_mass b.S,ScaleSum.error_rate b.S.toSampling,?_⟩
  intro f mem ok
  have prof := (mem_columns _ _).mp mem
  have h : 64 ≤ b.u := by have h := b.h;unfold Saddle.threshold at h;omega
  have g := regular h b.S.toSampling prof ok
  have v := b.uniform_heights f prof g
  exact ⟨v.1,v.2,b.tail_bound prof ok⟩

end OPAC038.Shift.Sample
