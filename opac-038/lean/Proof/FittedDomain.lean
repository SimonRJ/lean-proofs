import FittedSafe
import KernelHolomorphic
import FittedTight

/-! Quantitative analytic domain and the two remaining sup-norm tests. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem fitted_domain (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        (fittedSource a f).Domain R := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m₀,H₀⟩ := widths_uniform (100*(4*R)) (by linarith)
  obtain ⟨m₁,H₁⟩ := fitted_hierarchy (100*(4*R)) (by linarith)
  refine ⟨max m₀ m₁,?_⟩
  intro b hm bd p hp reg
  obtain ⟨h,k⟩ := max_le_iff.mp hm
  have w := H₀ b h bd p hp reg
  have g := H₁ b k bd p hp reg
  refine ⟨hr,first_le b,w.rad_pos,w.rad_le,?_,?_,?_,depth_order b p⟩
  · change (2*π*topTurns b p)*(16*(4*R)+1) ≤ 1/100
    have ht := w.ht
    have hn : 0 ≤ topTurns b p * (16*(4*R)+1) := by
      have : 0 < R := by linarith
      positivity
    linarith only [w.small,mul_le_mul_of_nonneg_left hr ht.le,
      mul_le_mul_of_nonneg_right Real.pi_le_four hn]
  · intro i hi
    have hw := g.widths i hi
    unfold FiniteSource.amplitude at hw
    have wn := w.rad_pos.trans_le (w.rad_le i)
    rw [abs_of_pos wn] at hw
    linarith only [hw, mul_le_mul_of_nonneg_left hr wn.le,wn]
  · intro i hi
    change Fin (b.tail.length+1) at i
    induction i using Fin.cases with
    | zero => exact False.elim (hi rfl)
    | succ i =>
      rw [depth_later]
      exact (laterDepth_bounds b i).2

/-- Holomorphy at all fitted profiles past one common threshold, with
    arbitrary disk fields even in the two different secant slots. -/
theorem uniform_holomorphic (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        (∀ (u : Index a → Disk R), ‖u‖ ≤ 1/8 → ∀ i,
          DiffContOnCl ℂ (s.gradient (laws a R) u i) (ball 0 (40*R))) ∧
        (∀ (u v : Index a → Disk R) i z, ‖z‖ ≤ 40*R → ∀ j,
          DiffContOnCl ℂ (s.secant (laws a R) u v i z j) (ball 0 (40*R))) := by
  obtain ⟨m,H⟩ := fitted_domain R hR
  refine ⟨m,?_⟩
  intro b hm bd p hp reg
  have d := H b hm bd p hp reg
  letI : ∀ i, IsProbabilityMeasure (laws b R i) := prob b d.hr
  exact ⟨d.gradient (support b d.hr),d.secant (laws b R)⟩

/-- A diagonal allowance and an off-diagonal allowance whose total
    is at most 1/4, for the entire fitted row. -/
def cellCap (a : Sample) (i j : Index a) : ℝ :=
  (if i = j then 1/8 else 0) + 1/(8 * (blocks a:ℝ))

theorem cellCap_nonneg (a : Sample) (i j : Index a) : 0 ≤ cellCap a i j := by
  unfold cellCap
  split <;> positivity

theorem cellCap_row (a : Sample) (i : Index a) : ∑ j, cellCap a i j ≤ 1/4 := by
  have b : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  simp only [cellCap, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 1/8 + (blocks a:ℝ) * (1/(8 * (blocks a:ℝ))) ≤ 1/4
  rw [show (blocks a:ℝ) * (1/(8 * (blocks a:ℝ))) = 1/8 by field_simp; ring]
  norm_num

/-- Pure magnitude bounds, with no assumption of branch validity,
    holomorphy, trace control or convergence of transport. -/
def Numerical (a : Sample) (f : ℕ → ℕ) (R : ℝ) : Prop :=
  let s := fittedSource a f
  (∀ i z, ‖z‖ ≤ 40*R → ‖s.gradient (laws a R) (0 : Index a → Disk R) i z‖ ≤ 1/4) ∧
  ∀ u ∈ analyticSet (Index a) R, ‖u‖ ≤ 1/8 →
    ∀ v ∈ analyticSet (Index a) R, ‖v‖ ≤ 1/8 → ∀ i z, ‖z‖ ≤ 40*R → ∀ j y,
      ‖y‖ ≤ 40*R → ‖s.secant (laws a R) u v i z j y‖ ≤ cellCap a i j

theorem Safe.bounds (h : Safe a f R) (d : (fittedSource a f).Domain R)
    (n : Numerical a f R) :
    (fittedSource a f).Bounds (laws a R) R (fun _ => 1/16) (fun _ => 1/4) (cellCap a) := by
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a d.hr
  obtain ⟨base,sec⟩ := n
  refine FiniteSource.Hierarchy.toBounds (laws a R) h.hierarchy d.hr (support a d.hr)
    (fun _ => ⟨by norm_num,le_rfl⟩) (fun _ => le_rfl) (cellCap_nonneg a) (cellCap_row a)
    ?_ ?_ (fun u _ bu i => d.gradient (support a d.hr) u bu i) ?_
  · intro i
    have z := sum_le_sum_of_subset_of_nonneg (f:=fun j => cellCap a i j)
      (@Finset.erase_subset (Index a) (fun a b => Classical.propDecidable (a=b)) i univ)
      (fun j _ _ => cellCap_nonneg _ _ _)
    exact z.trans ((cellCap_row a i).trans (by norm_num))
  · intro i z hz
    exact (base i z hz).trans (by norm_num)
  · intro u hu bu v hv bv i z hz j
    exact ⟨d.secant _ _ _ _ _ hz _,sec u hu bu v hv bv i z hz j⟩

#print axioms fitted_domain
#print axioms uniform_holomorphic
#print axioms cellCap_row
#print axioms Safe.bounds
end OPAC038.Torus.Iterated.Fitted.Outside

