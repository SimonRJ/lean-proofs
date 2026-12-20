import FittedPowers
import SpinCross

/-! Uniform small relative errors for actual fitted powers. Enlarging
the disk once before choosing the threshold controls both the sum of
the individual perturbations and the full trace, without cancellation. -/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled

section
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] {s : FiniteSource ι κ} {R : ℝ}

/-- On the smaller disk all amplitude and width costs shrink linearly.
Bernoulli's inequality gives the same reduction for the exponential
costs even at the high frequencies. -/
theorem shrink_hierarchy (hR : 1 ≤ R) (h : s.Hierarchy (100*R)) :
    s.TightHierarchy R ∧ ∀ p, ∑ j, s.traceCost R p j ≤ 1/100 := by
  have nonneg : 0 ≤ R := by linarith
  have amp (j : ι) : 50*s.amplitude R j ≤ s.amplitude (100*R) j := by
    rw [FiniteSource.amplitude,FiniteSource.amplitude]
    linarith only [mul_le_mul_of_nonneg_left
      (show 50*(R+1) ≤ 100*R+1 by linarith only [hR]) (abs_nonneg (s.width j))]
  have aux (p : κ) (j : ι) :
      50*((s.frequency p:ℝ)*s.amplitude R j) ≤
        (s.frequency p:ℝ)*s.amplitude (100*R) j := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (amp j) (Nat.cast_nonneg _)
  constructor
  · refine ⟨nonneg,h.topZero,h.topPos,?_,h.before,h.depth,h.separated,?_,?_⟩
    · intro p
      linarith only [aux p s.top,h.topWidth p]
    · intro j hj
      linarith only [h.widths j hj,amp j,s.amplitude_nonneg nonneg j]
    · have b : 50*(∑ j ∈ univ.erase s.top, s.allowed R j) ≤
          ∑ j ∈ univ.erase s.top, s.allowed (100*R) j := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro j hj
        have neq := (mem_erase.mp hj).1
        rw [FiniteSource.allowed,FiniteSource.allowed]
        rw [← mul_assoc,← mul_div_assoc (50:ℝ) (12*s.amplitude R j), mul_left_comm (50:ℝ) 12]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (amp j) (by norm_num))
            (h.depth j neq).le)
          (div_nonneg (Nat.cast_nonneg _) (h.before j neq).le)
      linarith only [b,h.budget]
  · intro p
    have b : 50*(∑ j, s.traceCost R p j) ≤ ∑ j, s.traceCost (100*R) p j := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j _
      let x := (s.frequency p:ℝ)*s.amplitude R j
      let y := (s.frequency p:ℝ)*s.amplitude (100*R) j
      have q : (50:ℝ)*x ≤ y := aux p j
      have z := one_add_mul_le_pow (show (-2:ℝ) ≤ exp x-1 by linarith [exp_pos x]) 50
      rw [add_sub_cancel,← Real.exp_nat_mul] at z
      norm_num only [Nat.cast_ofNat] at z
      have e : 50*(exp x - 1) ≤ exp y - 1 := by
        linarith only [z,Real.exp_le_exp.mpr q]
      rw [s.real_traceCost,s.real_traceCost,mul_left_comm (50:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (s.weight_nonneg p j) (s.aligned_nonneg p))
      change 50*(3*(exp x-1)) ≤ 3*(exp y-1)
      linarith only [e]
    linarith only [b,h.trace p]
end

theorem fitted_tight (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        (fittedSource a f).TightHierarchy R := by
  obtain ⟨m,hm⟩ := fitted_hierarchy (100*R) (by linarith)
  exact ⟨m,fun a h bd f hf reg => (shrink_hierarchy hR (hm a h bd f hf reg)).1⟩

theorem fitted_trace_cost (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ p, ∑ j, (fittedSource a f).traceCost R p j ≤ 1/100 := by
  obtain ⟨m,hm⟩ := fitted_hierarchy (100*R) (by linarith)
  exact ⟨m,fun a h bd f hf reg => (shrink_hierarchy hR (hm a h bd f hf reg)).2⟩

theorem fitted_injective (a : Sample) (f : ℕ → ℕ) :
    Function.Injective (fittedSource a f).frequency :=
  fun _ _ h => Subtype.ext h

theorem fitted_column_cap {a : Sample} {f : ℕ → ℕ} (reg : Sweep.Regular (index a.u) a.M f)
    (p : ↥(powers a f)) : ((fittedSource a f).frequency p : ℝ) *
      (fittedSource a f).multiplicity p ≤ (cutoff (index a.u):ℝ) := by
  have v : Sweep.cycles f p.val ≤ f p.val := by
    unfold Sweep.cycles
    split <;> omega
  have b := reg.estimates.cap p.val
  have h : (p.val:ℝ) * Sweep.cycles f p.val ≤ (p.val:ℝ) * f p.val :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) (Nat.cast_nonneg _)
  refine (h.trans b).trans_eq ?_
  unfold cutoff factor
  push_cast
  ring

/-- The bounds hold uniformly for every pair of laws and every pair of
disk fields. In particular, the denominator is always in the right
half-plane, including for mixed lists and coincident support points. -/
theorem fitted_traces (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (μ ν : Index a → Measure ℂ) [∀ j, IsProbabilityMeasure (μ j)]
       [∀ j, IsProbabilityMeasure (ν j)] (u v : Index a → Disk R),
       (∀ j, ∀ᵐ y ∂μ j, ‖y‖ ≤ R) → (∀ j, ∀ᵐ y ∂ν j, ‖y‖ ≤ R) →
       ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 → ∀ p,
       ‖(fittedSource a f).P μ u p - 1‖ ≤ 1/100 ∧
       99/100 ≤ ‖(fittedSource a f).P μ u p‖ ∧
       ∑ j, ‖(fittedSource a f).traceChange μ ν u v p j‖ ≤ 2/99 := by
  obtain ⟨m,hm⟩ := fitted_trace_cost R hR
  refine ⟨m,?_⟩
  intro a h bd f hf reg μ ν _ _ u v hμ hν bu bv p
  let s := fittedSource a f
  have c : ∑ j, s.traceCost R p j ≤ 1/100 := hm a h bd f hf reg p
  have e := (s.trace_bound μ hμ u bu p).trans c
  have r : 99/100 ≤ ‖s.P μ u p‖ := by
    have t := norm_sub_le (s.P μ u p) (s.P μ u p - 1)
    rw [sub_sub_cancel,norm_one] at t
    linarith only [t,e]
  refine ⟨e,r,?_⟩
  have b : (∑ j, ‖s.traceTerm ν v p j - s.traceTerm μ u p j‖) ≤ 2/100 := by
    refine (sum_le_sum fun j _ => (norm_sub_le _ _).trans
      (add_le_add (s.traceTerm_bound ν hν v bv p j) (s.traceTerm_bound μ hμ u bu p j))).trans ?_
    rw [sum_add_distrib]
    linarith only [c]
  change (∑ j, ‖s.traceChange μ ν u v p j‖) ≤ _
  simp only [FiniteSource.traceChange,norm_div,← sum_div]
  rw [div_le_iff₀ (by linarith only [r] : 0 < ‖s.P μ u p‖)]
  linarith only [b,r]

/- Frequency injectivity, the weighted cap, and positivity of the later
depths are discharged for the genuine active powers. The two local
hypotheses left are the single-trace fluctuation and its scale product. -/
set_option maxHeartbeats 900000 in
theorem fitted_crossPower (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (μ ν : Index a → Measure ℂ) [∀ j, IsProbabilityMeasure (μ j)]
       [∀ j, IsProbabilityMeasure (ν j)] (u v : Index a → Disk R),
       (∀ j, ∀ᵐ y ∂μ j, ‖y‖ ≤ R) → (∀ j, ∀ᵐ y ∂ν j, ‖y‖ ≤ R) →
       ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 → ∀ (Y U : Index a → ℝ) (δ : ℝ),
       0 ≤ δ → (∀ j, 0 ≤ Y j) → (∀ j, 0 ≤ U j) →
       (∀ (p : ↥(powers a f)) j, ‖(fittedSource a f).traceTerm ν v p j -
          (fittedSource a f).traceTerm μ u p j‖ ≤
          (4/5) * (U j * Y j * p.val * exp (-(p.val:ℝ) * (fittedSource a f).depth j / 2))) →
       (∀ i j, i < j → 16*(cutoff (index a.u) : ℝ)*U i*U j ≤
          δ*((fittedSource a f).depth j)^2) →
       ‖(fittedSource a f).crossPower μ ν u v‖ ≤
          (3/2) * (Fintype.card (Index a) * δ) * ∑ j, (Y j)^2 := by
  obtain ⟨m,hm⟩ := fitted_tight R hR
  refine ⟨m,?_⟩
  intro a h bd f hf reg μ ν _ _ u v hμ hν bu bv Y U δ hd hy hu single sep
  have t := hm a h bd f hf reg
  refine t.crossPower_bound hμ hν bu bv (fitted_injective a f) (Nat.cast_nonneg _)
    hd hy hu (fitted_column_cap reg) single ?_
  intro i j hij
  exact ⟨t.depth j (ne_of_gt (lt_of_le_of_lt (first_le a i) hij)),sep i j hij⟩

#print axioms fitted_traces
#print axioms fitted_crossPower
#print axioms fitted_tight
#print axioms fitted_trace_cost
#print axioms fitted_injective
#print axioms fitted_column_cap
end OPAC038.Torus.Iterated.Fitted.Outside

