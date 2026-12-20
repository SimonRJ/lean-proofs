import QuantRateExteriorDriftBase
import QuantRatePaddedPower
import QuantScalarDamp
import QuantMixedPower
import QuantRateRestoreBase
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

/-- On a purely imaginary argument, the complex source displacement is
exactly the positive exponential majorant used in the trace estimate. -/
def probe (R : ℝ) : ℂ := -Complex.I * (↑(R+1:ℝ) : ℂ)

theorem probe_bound (hR : 10^6 ≤ R) : ‖probe R‖ ≤ 40*R := by
  rw [probe,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < R+1)]
  linarith

theorem probe_value (p : PreparedColumn a f R) (k : ↥(powers a f)) (i : Index a) :
    let s := fittedSource a f
    s.A k i (probe R) = (↑(s.traceCost R k i / 3 : ℝ):ℂ) := by
  let s := fittedSource a f
  have wp : 0 < s.width i := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i)
  change s.A k i (probe R) = _
  have e : Complex.I * (s.frequency k:ℂ) * (s.width i:ℂ) * probe R =
      (↑((s.frequency k:ℝ) * s.amplitude R i):ℂ) := by
    unfold FiniteSource.amplitude probe
    rw [abs_of_pos wp]
    push_cast
    linear_combination -((s.frequency k:ℂ)*(s.width i:ℂ)*((R:ℂ)+1)) * Complex.I_sq
  rw [FiniteSource.A,e,show ∑ j, s.weight k j = (s.aligned k : ℂ) from fitted_weight_sum k,
    FiniteSource.weight_real,← Complex.ofReal_exp]
  change _ = (↑(s.traceCost R k i / 3:ℝ):ℂ)
  rw [s.real_traceCost]
  push_cast
  ring

def entry (R : ℝ) (a : Sample) (f : ℕ → ℕ) (i j : Index a) :=
  let s := fittedSource a f
  ∑ k, (s.multiplicity k:ℝ) * s.traceCost R k i * s.traceCost R k j

theorem positive (p : PreparedColumn a f R) (k : ↥(powers a f)) (i : Index a) :
    0 ≤ (fittedSource a f).traceCost R k i := by
  have r := p.safe.widths.one
  rw [FiniteSource.real_traceCost]
  have h := (fittedSource a f).weight_nonneg k i
  exact mul_nonneg (div_nonneg h (physical_aligned_pos k).le) (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by unfold FiniteSource.amplitude; positivity))))

theorem entry_eq (p : PreparedColumn a f R) (i j : Index a) :
    let s := fittedSource a f
    entry R a f i j = 9*((s.size i:ℝ)*s.size j) *
      ‖s.mixedPower (fun _ => 1) i (probe R) j (probe R)‖ := by
  let s := fittedSource a f
  have t : 0 ≤ entry R a f i j := sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (positive p k i)) (positive p k j)
  have ni : 0 < (s.size i:ℝ) := by exact_mod_cast (show 0 < s.size i from fitted_size_pos a i)
  have nj : 0 < (s.size j:ℝ) := by exact_mod_cast (show 0 < s.size j from fitted_size_pos a j)
  have e : s.mixedPower (fun _ => 1) i (probe R) j (probe R) =
      (↑(entry R a f i j / (9*((s.size i:ℝ)*s.size j)) : ℝ) : ℂ) := by
    unfold FiniteSource.mixedPower entry
    simp only [sum_div,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k _
    rw [show s.A k i (probe R) = _ from probe_value p k i,
        show s.A k j (probe R) = _ from probe_value p k j]
    unfold s
    push_cast
    ring
  change _ = 9*((s.size i:ℝ)*s.size j)*‖s.mixedPower (fun _ => 1) i (probe R) j (probe R)‖
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_div_cancel₀ _ (by positivity)]

theorem diagonal (p : PreparedColumn a f R) (h40 : (fittedSource a f).Hierarchy (40*R))
    (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length) :
    let s := fittedSource a f
    ‖s.mixedPower (fun _ => 1) i.succ (probe R) i.succ (probe R)‖ ≤
      80000*(40*R+1)^2 * step a.M := by
  let s := fittedSource a f
  have sn : i.succ ≠ s.top := Fin.succ_ne_zero i
  have ss : 0 < s.size i.succ := fitted_size_pos a i.succ
  have z := probe_bound p.safe.widths.large
  dsimp only [FiniteSource.mixedPower]
  simp_rw [show ∀ b u v t : ℂ, b*u*v/(t*t) = b*(u/t)*(v/t) by intros; simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ =>
    Spin.QuantLog.later_term h40 k i.succ sn ss z z (show ‖(1:ℂ)‖ ≤ 4 by norm_num)).trans ?_)
  · rw [← Finset.mul_sum, width_later, depth_later]
    have eq : (fittedSource a f).previous i.succ = (laterBefore a i:ℝ) := fitted_previous a i
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (LaterAbel.second reg i) (by positivity)).trans
      (LaterAbel.absorb (later_pos a i) (by exact_mod_cast (laterRank a i).1)
        (LaterAbel.sigma_over_prefix a i (Bands.sharp_rank a)))

#print axioms entry_eq
#print axioms diagonal
end Radial
end OPAC038.Torus.Iterated.Fitted.Outside

