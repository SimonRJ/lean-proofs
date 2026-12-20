import QuantRateWall
import QuantRateWallAdd
import QuantLogMixed

/-! Combine the power and pair terms as coefficient representations.
Mixed terms are uniform over all fields and masks. The top estimate
uses only the top field's norm. The later estimate can use a corrected
wall kernel, since its input concerns only the empirical contrast. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Spin.Empirical Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

theorem top_power_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (C : ℝ), ‖U.u (first a)‖ ≤ C * step a.M^2 →
      ∀ (D : Angles a) (t : ℝ), 0 < t → D.b = t*R → ∀ z, active D R t z →
        Paired R (2*(40*R+C)^2 * step a.M^2) (first a) (first a) (z (first a)) (z (first a))
          (QuantLog.fittedH f U {first a} (single (first a) (z (first a))) -
            QuantLog.fittedH f U ∅ 0) := by
  obtain ⟨m,hm⟩ := QuantLog.top_uniform R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg U C hu
  refine hm a am bd f hf reg U C ?_
  intro x _
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have cp : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans hu) (by positivity)
  refine ((Coupled.ext_norm (U.u (first a)) x).trans hu).trans
    (mul_le_mul_of_nonneg_left ?_ cp)
  rw [sq]
  exact mul_le_of_le_one_right sp.le (by linarith only [sm])

theorem top_joint_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (C : ℝ), ‖U.u (first a)‖ ≤ C * step a.M^2 →
      ∀ (D : Angles a) (t : ℝ), 0 < t → D.b = t*R → ∀ z, active D R t z →
        Represented R ((2*(40*R+C)^2+C+1)*step a.M^2) (first a) (first a)
          (z (first a)) (z (first a))
          (QuantLog.fittedH f U {first a} (single (first a) (z (first a))) -
            QuantLog.fittedH f U ∅ 0 +
            QuantSeries.pairing R (logDisk f U (first a)) (first a) (first a)
              (z (first a)) (z (first a))) := by
  obtain ⟨m,hm⟩ := top_power_uniform R hR
  obtain ⟨n,hn⟩ := top_wall_uniform R hR
  refine ⟨m+n,?_⟩
  intro a am bd f hf reg U C hu D t ht hb z hz
  have hr : 1 ≤ R := by linarith
  have p := (hm a (by omega) bd f hf reg U C hu D t ht hb z hz).represented hr
  have w := hn a (by omega) bd f hf reg U C hu (z (first a))
  exact (p.add w hr).mono hr (by apply le_of_eq; ring)

theorem later_joint_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (i : Index a), i ≠ first a → ∀ (x : Coord a i) (C : ℝ),
        Represented R (C*step a.M) i i x x (QuantSeries.pairing R (logDisk f U i) i i x x) →
        Represented R ((20000*(40*R+1)^2+C)*step a.M) i i x x
          (QuantLog.fittedH f U {i} (single i x) - QuantLog.fittedH f U ∅ 0 +
            QuantSeries.pairing R (logDisk f U i) i i x x) := by
  obtain ⟨m,hm⟩ := QuantLog.later_uniform R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg U i hi x C w
  have hr : 1 ≤ R := by linarith
  have p := (hm a am bd f hf reg U i hi x).represented hr
  exact (p.add w hr).mono hr (by rw [add_mul])

theorem mixed_joint_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (z : Product a) (i j : Index a) (I : Finset (Index a)),
      i ≠ j → i ∉ I → j ∉ I →
        Represented R (2*step a.M^2 / (blocks a:ℝ)) i j (z i) (z j)
          (Rectangle.inc (masked (QuantLog.fittedH f U) z) i (insert j I) -
           Rectangle.inc (masked (QuantLog.fittedH f U) z) i I +
           QuantSeries.pairing R (rawInteraction f U i j) i j (z i) (z j)) := by
  obtain ⟨m,hm⟩ := QuantLog.mixed_uniform R hR
  obtain ⟨n,hn⟩ := fitted_pair_paired R hR
  refine ⟨m+n,?_⟩
  intro a am bd f hf reg U z i j I hne hi hj
  have hr : 1 ≤ R := by linarith
  have p := (hm a (by omega) bd f hf reg U z i j I hne hi hj).represented hr
  have w := (hn a (by omega) bd f hf reg U i j hne (z i) (z j)).represented hr
  refine (p.add w hr).mono hr ?_
  rw [mul_comm (128:ℝ),← div_div,mul_div_assoc]
  linarith only [p.nonneg hr]

theorem mixed_joint_rate (a : Sample) :
    ((blocks a:ℝ)-1) * (2*step a.M^2 / (blocks a:ℝ)) / 2 ≤ step a.M^2 := by
  have bp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ bp]
  linarith only [sq_nonneg (step a.M)]

#print axioms top_joint_uniform
#print axioms later_joint_uniform
#print axioms mixed_joint_uniform
#print axioms mixed_joint_rate
end OPAC038.Torus.Iterated.Fitted.Outside
