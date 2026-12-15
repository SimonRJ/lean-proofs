import QuantRateRadialPoint
import QuantRateRadialBudget
import QuantRateRadialMoment
import QuantRateRadialPref

/-! The prefactor error and Taylor remainder are summable on the same
block. Neither bound needs a stronger estimate for the later displacement. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Arc Comparison Chord
variable {R : ℝ}
namespace Radial

theorem later (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (U : Fields a R)
      (x : Circles a) (i : Fin a.tail.length) (u : Fin (a.fittedPlan.ks.get i.succ)),
      ∑ k : ↥(powers a f), (if standard a.M < k.val then (0:ℝ)
        else |p.radialTerm U x ⟨i.succ,u⟩ k|) ≤ 10^7*((fittedSource a f).size i.succ:ℝ) := by
  obtain ⟨m,H⟩ := row_uniform R hR
  refine ⟨m,?_⟩
  intro a hm f hf reg p U x i u
  let s := fittedSource a f
  let n := (s.size i.succ:ℝ)
  let t (k : ↥(powers a f)) := ∑ j, s.traceCost R k j
  let b (k : ↥(powers a f)) := (s.multiplicity k:ℝ)
  let r (k : ↥(powers a f)) := s.realWeight k i.succ / s.aligned k
  let h (k : ↥(powers a f)) := (k.val:ℝ)*s.width i.succ
  have np : 0 < n := dim_pos a f i.succ
  have err (k : ↥(powers a f)) :
      (if standard a.M < k.val then (0:ℝ) else |p.radialTerm U x ⟨i.succ,u⟩ k|) * n ≤
        4*(b k * r k * ((h k)^2 * exp (h k))) + 40*(b k * s.traceCost R k i.succ * t k) := by
    have z : (if standard a.M < k.val then (0:ℝ) else |p.radialTerm U x ⟨i.succ,u⟩ k|) ≤
        |p.radialTerm U x ⟨i.succ,u⟩ k| := by split <;> simp
    have v := (mul_le_mul_of_nonneg_right z np.le).trans
      (point p U x (p.ratioPref_bound U x) ⟨i.succ,u⟩ k)
    refine v.trans ?_
    change b k * r k * (4*(h k)^2*exp (h k) + 40*h k*t k) ≤ _
    have a₁ : r k * h k ≤ s.traceCost R k i.succ := trace_linear p k i.succ
    have b₁ : 0 ≤ b k := Nat.cast_nonneg _
    have t₁ : 0 ≤ t k := sum_nonneg fun j _ => positive p k j
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a₁ b₁) t₁]
  have q := sum_le_sum (s:=univ) (fun k _ => err k)
  rw [←sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at q
  apply le_of_mul_le_mul_right _ np
  refine q.trans ?_
  have v : ∑ k, b k * r k * ((h k)^2*exp (h k)) ≤ 20000*n^2 := second reg i
  have w : ∑ k, b k * s.traceCost R k i.succ * t k ≤ 18*n^2 := H a hm f hf reg p i
  change _ ≤ 10^7 * n * n
  linarith only [v,w,sq_nonneg n]

#print axioms later
end Radial
end OPAC038.Torus.Iterated.Fitted.Outside

