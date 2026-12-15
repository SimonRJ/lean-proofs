import QuantRateExteriorDriftGap

/-! After summing the saved gaps, the difference between the tangent
coefficient and the low-band coefficient costs a fixed multiple of each
changed block size. This bound holds for every admissible field. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Tilt.Growth Coupled
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn

theorem earlier_names (a : Sample) (i : Fin a.tail.length) :
    ((univ.filter (fun l : NameAt a => l.1 < i.succ)).card:ℝ) = laterBefore a i := by
  have h : (∑ _k ∈ univ.filter (fun l : NameAt a => l.1 < i.succ), (1:ℝ)) = laterBefore a i := by
    rw [sum_filter,Fintype.sum_sigma,← fitted_previous,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases v : j < i.succ <;> simp [v]
  simpa using h

theorem drift_rank (a : Sample) (f : ℕ → ℕ) (i : Index a) :
    (WindowLaw.rank a.row:ℝ)*driftStep a ≤ (fittedSource a f).size i := by
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  rw [driftStep,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact gap_rank a f i

variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem later_sum (sp : DriftSpacing a f) (k : NameAt a) :
    |∑ l, p.gapResponse U x l k| * (fittedSource a f).width k.1 ≤
      2*(fittedSource a f).size k.1 := by
  have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le k.1)
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) wp.le).trans ?_
  rw [sum_mul]
  apply (sum_le_sum fun l _ => p.later_response U x sp k l).trans
  rw [sum_const,card_univ,← Fintype.card_congr (physicalEquiv a),Fintype.card_fin,nsmul_eq_mul]
  linarith only [drift_rank a f k.1]

theorem earlier_sum (sp : DriftSpacing a f) (i : Fin a.tail.length)
    (u : Fin (a.fittedPlan.ks.get i.succ)) :
    |(∑ l, p.gapResponse U x ⟨i.succ,u⟩ l) - (laterBefore a i:ℝ)/laterDepth a i| *
      (fittedSource a f).width i.succ ≤ 108*laterDim a i := by
  let A := univ.filter fun l : NameAt a => l.1 < i.succ
  have count : (A.card:ℝ) = laterBefore a i := earlier_names a i
  have e : (∑ l, p.gapResponse U x ⟨i.succ,u⟩ l) =
      ∑ l ∈ A, p.gapResponse U x ⟨i.succ,u⟩ l := by
    symm
    apply sum_subset (subset_univ _)
    exact fun l _ h => if_neg (show ¬ l.1 < i.succ from fun v => h (mem_filter.mpr ⟨mem_univ _,v⟩))
  have q : (laterBefore a i:ℝ)/laterDepth a i = ∑ _l ∈ A, (laterDepth a i)⁻¹ := by
    rw [sum_const,nsmul_eq_mul,count,div_eq_mul_inv]
  have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i.succ)
  rw [e,q,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) wp.le).trans ?_
  rw [sum_mul]
  apply (sum_le_sum fun l h => p.earlier_response U x sp i u l (mem_filter.mp h).2).trans
  rw [sum_const,nsmul_eq_mul,count]
  have hp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have cap : (laterBefore a i:ℝ) ≤ WindowLaw.rank a.row := by
    exact_mod_cast (Nat.le_add_right _ _).trans (laterRank a i).2.2
  have r := (mul_le_mul_of_nonneg_right cap (driftStep_pos a).le).trans (drift_rank a f i.succ)
  rw [jet_later_size] at r
  have ls := (le_div_iff₀ hp).mp (laterRatio_bounds a i).1
  linarith only [r,ls,mul_le_mul_of_nonneg_left (laterSigma_step a i).2 hp.le]

theorem response_error (sp : DriftSpacing a f)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (main : ∀ i : Fin a.tail.length,
      |((fittedSource a f).height i.succ:ℝ) + (laterBefore a i:ℝ)/laterDepth a i -
          driftPower a f i.succ| * (fittedSource a f).width i.succ ≤ 4*laterDim a i)
    (k : NameAt a) :
    |p.coefficientAt U x k - driftPower a f k.1| * (fittedSource a f).width k.1 ≤
      114*(fittedSource a f).size k.1 := by
  rcases k with ⟨i,u⟩
  have l := p.later_sum U x sp ⟨i,u⟩
  have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i)
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    change |p.coefficientAt U x ⟨first a,u⟩ - driftPower a f (first a)| *
      (fittedSource a f).width (first a) ≤ 114*N a
    have z : (∑ k, p.gapResponse U x ⟨first a,u⟩ k) = 0 := by
      apply sum_eq_zero
      intro k _
      exact if_neg (not_lt.mpr (first_le a k.1))
    rw [coefficientAt,z,chargedHeight,if_pos rfl,zero_add,zero_sub]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) wp.le).trans ?_
    rw [abs_neg,add_mul]
    change |∑ k, p.gapResponse U x k ⟨first a,u⟩| * (fittedSource a f).width (first a) ≤ 2*N a at l
    exact (add_le_add l (Drift.top hf reg)).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) (N a)])
  | succ i =>
    let T := ∑ k, p.gapResponse U x k ⟨i.succ,u⟩
    let S := ∑ k, p.gapResponse U x ⟨i.succ,u⟩ k
    let H := ((fittedSource a f).height i.succ:ℝ)
    let B := driftPower a f i.succ
    let A := (laterBefore a i:ℝ)/laterDepth a i
    let w := (fittedSource a f).width i.succ
    have id : p.coefficientAt U x ⟨i.succ,u⟩ - B = ((H+A-B)+(S-A))-T := by
      rw [coefficientAt,chargedHeight,if_neg (show i.succ ≠ first a from Fin.succ_ne_zero i)]
      change H + (S-T) - B = _
      ring
    have t : |((H+A-B)+(S-A))-T| * w ≤
        (|H+A-B| + |S-A| + |T|) * w :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) wp.le
    change |p.coefficientAt U x ⟨i.succ,u⟩ - B| * w ≤ 114*(fittedSource a f).size i.succ
    rw [id,jet_later_size]
    refine t.trans ?_
    change |T| * w ≤ 2*(fittedSource a f).size i.succ at l
    rw [jet_later_size] at l
    have h₁ : |H+A-B| * w ≤ 4*laterDim a i := main i
    have h₂ : |S-A| * w ≤ 108*laterDim a i := p.earlier_sum U x sp i u
    linarith only [l,h₁,h₂]

#print axioms later_sum
#print axioms earlier_sum
#print axioms response_error
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

/-! On every deletion pattern the net height and cross-factor tangent
cost agrees with the low radial first moment up to 57 times the actual
deletion price. No condition on the solution's decay is needed. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Tilt.Growth Coupled
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem drift_uniform :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ {R : ℝ} (p : PreparedColumn a f R)
        (U : Fields a R) (x : Circles a),
      let g := p.safe.widths.geom U
      |p.heightCost U x + p.tangentCost U x -
        ∑ k ∈ g.deleted x, p.radialShift U x k * driftPower a f k.1| ≤
        57 * Iterated.price (a:=a) (g.deleted x) := by
  obtain ⟨m,H⟩ := PreparedColumn.drift_spacing
  obtain ⟨n,G⟩ := Drift.later_main
  refine ⟨m+n,?_⟩
  intro a hm f hf reg R p U x g
  have sp := H a (by omega) f hf reg
  have main := G a (by omega) f hf reg
  rw [p.height_tangent_group,← sum_sub_distrib,Iterated.price,mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← mul_sub,abs_mul]
  have b := p.response_error U x sp hf reg main k
  refine (mul_le_mul_of_nonneg_right (p.radialShift_bound U x k) (abs_nonneg _)).trans ?_
  change _ ≤ 57*((fittedSource a f).size k.1:ℝ)
  linarith only [b]

#print axioms drift_uniform
end OPAC038.Torus.Iterated.Fitted.Outside
