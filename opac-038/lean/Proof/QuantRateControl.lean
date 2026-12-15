import QuantRateRow
import QuantRateCross
import QuantRateCrossPair

/-! Refine the row budget inside the same transport equation. The old
radius and analyticity data are preserved. Small off-diagonal entries
are used only after summing over all possible source blocks. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

def diagCost (R : ℝ) : ℝ := 80000*(40*R+1)^2 + 1

theorem diagCost_pos (R : ℝ) : 0 < diagCost R := by
  unfold diagCost
  positivity

theorem later_secant_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → PreparedColumn a f R →
        ∀ u v : Index a → Disk R, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
        ∀ i : Index a, i ≠ first a → ∀ z y, ‖z‖ ≤ 40*R → ‖y‖ ≤ 40*R →
          ‖(fittedSource a f).secant (laws a R) u v i z i y‖ ≤ diagCost R * step a.M := by
  obtain ⟨m,H⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨n,G⟩ := fitted_pair_rest_rate R hR
  refine ⟨m+n,?_⟩
  intro b hm g hg reg p u v hu hv i hi z y hz hy
  let s := fittedSource b g
  have bd := Bands.sharp_rank b
  have w := G b (by omega) bd g hg reg i z hz i
  have h := w y hy
  have k := w 0 (by rw [norm_zero];linarith)
  rw [if_pos rfl] at h k
  have e : s.pairKernel i i z y - s.pairKernel i i z 0 =
      s.pairRest i i z y - s.pairRest i i z 0 := by
    have nn : i ≠ s.top := hi
    simp only [FiniteSource.pairRest,nn,and_false,if_false,add_zero]
    ring
  have pow : ‖∑ l, s.coeff (laws b R) u v l i z * s.A l i y‖ ≤
      80000*(40*R+1)^2 * step b.M := by
    change Fin (b.tail.length+1) at i
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j => exact later_power_step bd reg p.safe (H b (by omega) bd g hg reg) u v hu hv j hz hy
  change ‖s.secant (laws b R) u v i z i y‖ ≤ _
  rw [FiniteSource.secant,e]
  refine (norm_add_le _ _).trans ((add_le_add pow ((norm_sub_le _ _).trans (add_le_add h k))).trans ?_)
  unfold diagCost
  linarith only [step_sq_le b,(step_range b).1]

abbrev Controls (a : Sample) (f : ℕ → ℕ) (R : ℝ) :=
  (fittedSource a f).Bounds (laws a R) R (fun _ => 1/16) (rateQ a) (rateCell a (diagCost R))

theorem controls_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → PreparedColumn a f R → Controls a f R := by
  obtain ⟨m,H⟩ := numerical R hR
  obtain ⟨n,G⟩ := numerical_kernel_cross R hR
  obtain ⟨l,J⟩ := later_secant_rate R hR
  refine ⟨m+n+l,?_⟩
  intro b hm g hg reg p
  have num := H b (by omega) g hg reg
  have old := p.safe.bounds p.domain num
  refine ⟨old.radius,old.supp,?_,old.small,rateCell_nonneg (diagCost_pos R).le,
    ?_,rateCell_off _,old.base,old.trace,old.analytic,?_⟩
  · intro i
    unfold rateQ
    exact ⟨by positivity,by linarith only [step_sq_le b,(step_range b).2]⟩
  · intro i
    exact (sum_le_sum (fun j _ => min_le_left _ _)).trans (old.rows i)
  · intro u hu bu v hv bv i z hz j
    obtain ⟨d,t⟩ := old.kernels u hu bu v hv bv i z hz j
    refine ⟨d,?_⟩
    intro y hy
    refine le_min (t y hy) ?_
    by_cases e : i = j
    · subst j
      rw [if_pos rfl]
      split
      · exact (t y hy).trans ((single_le_sum (f:=cellCap b i) (fun j _ => cellCap_nonneg b i j)
          (mem_univ i)).trans ((cellCap_row b i).trans (by norm_num)))
      · rename_i hi
        exact J b (by omega) g hg reg p u v bu bv i hi z y hz hy
    · rw [if_neg e]
      exact G b (by omega) (Bands.sharp_rank b) g hg reg u v bu bv i z hz j y hy e

theorem Solution.row_bound {R : ℝ} (s : Solution a f R) (b : Controls a f R)
    (i : Index a) {B : ℝ} (h : ∀ z, ‖z‖ ≤ 16*R →
        ‖(fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) i z‖ ≤ B) :
    ‖s.v i‖ ≤ B + step a.M^2/8 := by
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a b.radius
  exact fixed_row b.toKernels.toData (first a) i s.analytic s.small s.fixed h

#print axioms later_secant_rate
#print axioms controls_uniform
#print axioms Solution.row_bound
end OPAC038.Torus.Iterated.Fitted.Outside

