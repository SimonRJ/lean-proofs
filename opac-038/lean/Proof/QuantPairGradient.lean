import QuantPairFitted

/-! Contributions of all pair logarithms to the first gradient.
The mean term from the first block cancels against the symmetric law.
All earlier blocks contribute to a single logarithm in a later variable. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
open Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def fittedPairMain (a : Sample) (i : Index a) (z : ℂ) : ℂ :=
  Fin.cases (motive:=fun _ : Fin (a.tail.length+1) => ℂ) 0
    (fun j => (laterBefore a j : ℂ)/(laterDim a j : ℂ) *
      Complex.log (1 - Complex.I * (laterSigma a widthJ j : ℂ) * z)) i

theorem fittedPairMain_first (a : Sample) (z : ℂ) :
    fittedPairMain a (first a) z = 0 := rfl

theorem fittedPairMain_later (a : Sample) (i : Fin a.tail.length) (z : ℂ) :
    fittedPairMain a i.succ z = (laterBefore a i : ℂ)/(laterDim a i : ℂ) *
      Complex.log (1 - Complex.I * (laterSigma a widthJ i : ℂ) * z) := rfl

theorem fitted_pair_lead (a : Sample) (f : ℕ → ℕ) (i : Index a) (z : ℂ) :
    ∑ j, (fittedSource a f).pairLead i j z = fittedPairMain a i z := by
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    change ∑ j, (fittedSource a f).pairLead (first a) j z = _
    simp only [FiniteSource.pairLead,if_neg (not_lt.mpr (first_le a _)),sum_const_zero]
    rfl
  | succ i =>
    rw [fittedPairMain_later]
    simp only [FiniteSource.pairLead,← Finset.sum_filter,← Finset.sum_mul,← Finset.sum_div]
    have p : (∑ j ∈ Finset.univ.filter (fun j : Index a => j < i.succ),
        ((fittedSource a f).size j:ℂ)) = (laterBefore a i : ℂ) := by
      have h := congrArg Complex.ofReal (fitted_previous a i)
      push_cast at h
      exact h
    have e : (fittedSource a f).size i.succ = laterDim a i := by
      change a.fittedPlan.ks.get i.succ = _
      change _ = a.fittedPlan.ks.get i.succ - if i.succ = first a then 1 else 0
      rw [if_neg (show i.succ ≠ first a from Fin.succ_ne_zero i),Nat.sub_zero]
    have nz : (laterDepth a i:ℂ) ≠ 0 := by exact_mod_cast (later_pos a i).ne'
    rw [p,e,FiniteSource.logLead,width_later,depth_later,Complex.ofReal_mul,
      show Complex.I * ((laterDepth a i:ℂ) * (laterSigma a widthJ i:ℂ) * z) /
        (laterDepth a i:ℂ) = Complex.I * (laterSigma a widthJ i:ℂ) * z by field_simp; ring]

theorem fitted_pair_mean (d : (fittedSource a f).Domain R) (i j : Index a)
    {z : ℂ} (hz : ‖z‖ ≤ 40*R) :
    let s := fittedSource a f
    (∫ y, s.pairKernel i j z (FiniteSource.node (0 : Index a → Disk R) j y) ∂laws a R j) -
       s.pairLead i j z = ∫ y, s.pairRest i j z y ∂laws a R j := by
  intro s
  have hr := d.hr
  letI : ∀ l, IsProbabilityMeasure (laws a R l) := prob a hr
  have eq (y : ℂ) : FiniteSource.node (0 : Index a → Disk R) j y = y := by
    simp [FiniteSource.node,Coupled.ext_zero]
  have pi : Integrable (s.pairKernel i j z) (laws a R j) := by
    have id := FiniteSource.int_shift hr (support a hr j) (0 : Index a → Disk R)
      (by simp) j (f:=s.pairKernel i j z)
    simp_rw [eq] at id
    apply id
    intro y hy
    have h : ‖y‖ ≤ 40*R := by simpa [mem_closedBall] using hy
    exact (d.pair_at i j (differentiableAt_const _) differentiableAt_id' hz h).continuousAt.continuousWithinAt
  have yi : Integrable (fun y => y) (laws a R j) := by
    have h := FiniteSource.int_shift hr (support a hr j) (0 : Index a → Disk R)
      (by simp) j (f:=fun x => x) continuousOn_id
    simpa only [eq] using h
  have yz : (∫ y, y ∂laws a R j) = 0 := mean_zero (width a j) hr
  simp only [eq,FiniteSource.pairRest]
  by_cases e : i=j ∧ i=s.top
  · simp only [if_pos e]
    have su : Integrable (fun y => s.pairKernel i j z y + z*y) (laws a R j) := pi.add (yi.const_mul z)
    rw [integral_sub su (integrable_const _),
      integral_add pi (yi.const_mul z),integral_const_mul,yz]
    simp
  · simp only [if_neg e,add_zero]
    rw [integral_sub pi (integrable_const _)]
    simp

theorem fitted_pair_gradient (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Index a) (z : ℂ), ‖z‖ ≤ 40*R →
          let s := fittedSource a f
          ‖(∑ j, ∫ y, s.pairKernel i j z (FiniteSource.node (0 : Index a → Disk R) j y)
            ∂laws a R j) - fittedPairMain a i z‖ ≤ 1/32 := by
  obtain ⟨m₀,H₀⟩ := fitted_domain R hR
  obtain ⟨m₁,H₁⟩ := fitted_pair_rest R hR
  refine ⟨max m₀ m₁,?_⟩
  intro a ha bd p hp reg i z hz s
  obtain ⟨h,k⟩ := max_le_iff.mp ha
  have d := H₀ a h bd p hp reg
  have hr := d.hr
  letI : ∀ l, IsProbabilityMeasure (laws a R l) := prob a hr
  rw [← fitted_pair_lead a p i z,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have b (j : Index a) :
      ‖(∫ y, s.pairKernel i j z (FiniteSource.node (0 : Index a → Disk R) j y) ∂laws a R j)
        - s.pairLead i j z‖ ≤ (if i=j then 1/64 else 0) + 1/(64*(blocks a:ℝ)) := by
    rw [fitted_pair_mean d i j hz]
    have pt : ∀ᵐ y ∂laws a R j, ‖s.pairRest i j z y‖ ≤
        (if i=j then 1/64 else 0) + 1/(64*(blocks a:ℝ)) := by
      filter_upwards [support a hr j] with y hy
      refine (H₁ a k bd p hp reg i z hz j y (by linarith)).trans ?_
      split <;> simp
    simpa using norm_integral_le_of_norm_le_const (μ:=laws a R j)
      (f:=fun y => s.pairRest i j z y) pt
  refine (Finset.sum_le_sum (fun j _ => b j)).trans ?_
  have bp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 1/64 + (blocks a:ℝ) * (1/(64 * (blocks a:ℝ))) ≤ 1/32
  rw [show (blocks a:ℝ)*(1/(64*(blocks a:ℝ)))=1/64 by field_simp;ring]
  norm_num

#print axioms fitted_pair_lead
#print axioms fitted_pair_mean
#print axioms fitted_pair_gradient
end OPAC038.Torus.Iterated.Fitted.Outside

