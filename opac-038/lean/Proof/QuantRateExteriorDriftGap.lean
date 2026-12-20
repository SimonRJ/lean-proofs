import QuantRateExteriorDriftBase

/-! Compare a saved gap with its leading inverse depth. In the main
direction the cost is quadratic in the scaled width. In the opposite
direction it is small by separation of consecutive depths. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Tilt.Growth Coupled
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace Drift

theorem inv_gap {u : ℝ} (hu : 0 < u) :
    |(exp u-1)⁻¹ - u⁻¹| ≤ 1 := by
  have hp : 0 < exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have le : (exp u-1)⁻¹ ≤ u⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le hu (by linarith only [Real.add_one_le_exp u])
  rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub,← one_div,← one_div,div_sub_div _ _ hu.ne' hp.ne',
      div_le_iff₀ (mul_pos hu hp)]
  have h := Real.add_one_le_exp (-u)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

theorem inner_error {u d σ t : ℝ} (hd : 0 < d) (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (h₂ : d/2 ≤ u) (dt : d ≤ t) (h : |u-d| ≤ d*(σ/4+2*t)) :
    |(exp u-1)⁻¹ - d⁻¹| * (d*σ) ≤ σ^2 + 8*t := by
  have hu : 0 < u := by linarith only [hd,h₂]
  have tp := hd.trans_le dt
  have h₁ : |u⁻¹-d⁻¹| * d ≤ σ/2 + 4*t := by
    rw [← one_div,← one_div,div_sub_div _ _ hu.ne' hd.ne',one_mul,mul_one,
      abs_div,abs_sub_comm,abs_of_pos (mul_pos hu hd),div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos hu hd)]
    have z := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ σ/2+4*t)
    linarith only [mul_le_mul_of_nonneg_right z hd.le,mul_le_mul_of_nonneg_right h hd.le]
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _ u⁻¹ _) (mul_nonneg hd.le hs)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (inv_gap hu) (mul_nonneg hd.le hs),
    mul_le_mul_of_nonneg_right h₁ hs,mul_le_mul_of_nonneg_left hs' tp.le,
    mul_le_mul_of_nonneg_right dt hs,sq_nonneg σ,tp]

theorem outer_error {u d w t : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (h₂ : d/2 ≤ u)
    (wd : w ≤ d*t) :
    |(exp u-1)⁻¹| * w ≤ 2*t := by
  have hu : 0 < u := by linarith only [hd,h₂]
  have b : d/2 ≤ exp u-1 := by linarith only [Real.add_one_le_exp u,h₂]
  have hp : 0 < exp u-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have tp : 0 ≤ t := nonneg_of_mul_nonneg_right (hw.trans wd) hd
  rw [abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_le_iff₀ hp]
  linarith only [wd,mul_le_mul_of_nonneg_left b tp]


theorem sigma_one (a : Sample) (i : Fin a.tail.length) : laterSigma a widthJ i ≤ 1 := by
  obtain ⟨_,h⟩ := laterSigma_step a i
  have u := (step_small (Saddle.initial a.h) a.S.toSampling).2
  exact le_of_sq_le_sq (by linarith only [h,u]) one_pos.le

theorem later_main :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ i : Fin a.tail.length,
        |((fittedSource a f).height i.succ:ℝ) + (laterBefore a i:ℝ)/laterDepth a i -
          driftPower a f i.succ| * (fittedSource a f).width i.succ ≤ 4*laterDim a i := by
  obtain ⟨m₁,H₁⟩ := scalar_moments (by norm_num : (0:ℝ) < 1) 12
  obtain ⟨m₂,H₂⟩ := gap_depth (by norm_num : (0:ℝ) < 1) 6
  obtain ⟨m₃,H₃⟩ := gap_depth (by positivity : (0:ℝ) < 2*15^15) 0
  refine ⟨m₁+m₂+m₃,?_⟩
  intro a hm f hf reg i
  let d := laterDepth a i
  let n := (laterDim a i:ℝ)
  let A := (laterBefore a i:ℝ)
  let σ := laterSigma a widthJ i
  let H := Saddle.rawHeight a.M a.tail.length (i.val+1) (laterBefore a i) (laterDim a i)
  let F := allPower a f i.succ
  let P := driftPower a f i.succ
  let h := ((fittedSource a f).height i.succ:ℝ)
  have dp : 0 < d := later_pos a i
  have nn : 1 ≤ n := by unfold n;exact_mod_cast (laterRank a i).2.1
  have np : 0 < n := by linarith only [nn]
  have sp : 0 < σ := (laterSigma_step a i).1
  have su : σ ≤ 1 := sigma_one a i
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have ne : √(a.M:ℝ) ≤ n * Saddle.T a.M ^ 6 := by
    simpa only [jet_later_size] using gap_size a f i.succ
  have B : (a.M:ℝ)/(1*Saddle.T a.M^12) ≤ n^2 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    have z := pow_le_pow_left₀ (Real.sqrt_nonneg _) ne 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,← pow_mul] at z
  have est : |jetMoment a f i 1 - (a.M:ℝ)/Saddle.alpha * log (1+laterRatio a i)| ≤ n^2 :=
    (H₁ a (by omega) f hf reg i 1 (Or.inl rfl)).trans B
  have jet : |H + A/d - F| * d ≤ n := by
    apply le_of_mul_le_mul_right _ np
    rw [show |H+A/d-F| * d * n = |(H+A/d-F)*d*n| by rw [abs_mul,abs_mul,abs_of_pos dp,abs_of_pos np]]
    rw [show (H+A/d-F)*d*n = -(F*d*n-(H*d*n+A*n)) by field_simp;ring,abs_neg,← sq]
    rw [← all_moment,← fitted_linear_identity] at est
    exact est
  have rnd : |h-H| * d ≤ 2*n := by
    have hi := H₂ a (by omega) f i.succ
    rw [depth_later,one_mul] at hi
    have ns := gap_size_ratio a f (first a) i.succ
    rw [jet_later_size] at ns
    have n₀ : 1 ≤ (N a:ℝ) := by exact_mod_cast (fitted_size_pos a (first a))
    have l : |h-H| ≤ 2*(n*Saddle.T a.M^6) :=
      (fitted_height_later a f i).trans (by
        change (N a:ℝ) ≤ n*Saddle.T a.M^6 at ns
        linarith only [n₀,ns])
    exact (mul_le_mul_of_nonneg_right l dp.le).trans (by
      rw [mul_assoc,mul_assoc]
      linarith only [mul_le_mul_of_nonneg_left hi np.le])
  have trunc : |F-P| * d ≤ n := by
    have hi := H₃ a (by omega) f i.succ
    rw [depth_later,pow_zero,mul_one] at hi
    exact (mul_le_mul_of_nonneg_right (high_loss hf i) dp.le).trans (hi.trans nn)
  rw [width_later,← mul_assoc]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) dp.le) su).trans ?_
  change |h+A/d-P| * d ≤ 4*n
  have tri : |h+A/d-P| ≤ |h-H| + |H+A/d-F| + |F-P| := by
    rw [show h+A/d-P = h-H+(H+A/d-F)+(F-P) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [mul_le_mul_of_nonneg_right tri dp.le,rnd,jet,trunc]

#print axioms sigma_one
#print axioms later_main
end Drift


namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem saved_half_gap (l k : NameAt a) (h : k.1 < l.1) :
    (fittedSource a f).depth l.1 / 2 ≤ p.savedExponent U x l - p.savedExponent U x k := by
  rcases l with ⟨i,u⟩
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim ((not_lt.mpr (first_le a k.1)) h)
  | succ i =>
    have hl := (abs_le.mp ((p.saved_depth_close U x ⟨i.succ,u⟩).trans
      (scale_tiny p i i.succ le_rfl))).1
    have hk := (abs_le.mp ((p.saved_depth_close U x k).trans
      (scale_tiny p i k.1 h.le))).2
    dsimp only at hl ⊢
    rw [depth_later] at hl ⊢
    linarith only [hl,hk,(separation_all a f i k.1 h).2,later_pos a i]

def driftStep (a : Sample) := 1 / (Saddle.T a.M)^6

def DriftSpacing (a : Sample) (f : ℕ → ℕ) : Prop :=
    (∀ j, (fittedSource a f).depth j ≤ driftStep a) ∧
    ∀ i j, i < j → (fittedSource a f).width i ≤ (fittedSource a f).depth j * driftStep a ∧
      (fittedSource a f).depth i ≤ (fittedSource a f).depth j * driftStep a

theorem drift_spacing :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → DriftSpacing a f := by
  obtain ⟨m,H⟩ := fitted_gap (by norm_num : (0:ℝ) < 1) 6
  obtain ⟨n,G⟩ := gap_depth (by norm_num : (0:ℝ) < 1) 6
  refine ⟨m+n,?_⟩
  intro a hm f hf reg
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  constructor
  · intro j
    rw [driftStep,le_div_iff₀ (by positivity)]
    linarith only [G a (by omega) f j]
  · intro i j h
    obtain ⟨b,c⟩ := H a (by omega) f hf reg i j h
    rw [driftStep,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    constructor
    · linarith only [b,mul_le_mul_of_nonneg_right (le_abs_self ((fittedSource a f).width i))
        (pow_nonneg tp.le 6)]
    · linarith only [c]

theorem driftStep_pos (a : Sample) : 0 < driftStep a := by
  have ht : 0 < Saddle.T a.M := by linarith only [a.large]
  unfold driftStep;positivity

theorem later_response (sp : DriftSpacing a f) (k l : NameAt a) :
    |p.gapResponse U x l k| * (fittedSource a f).width k.1 ≤ 2*driftStep a := by
  by_cases h : k.1 < l.1
  · rw [gapResponse,if_pos h]
    have d := p.safe.hierarchy.depth l.1 (ne_of_gt ((first_le a k.1).trans_lt h))
    exact Drift.outer_error d (p.safe.widths.rad_pos.trans_le
      (p.safe.widths.rad_le k.1)).le (p.saved_half_gap U x l k h) (sp.2 k.1 l.1 h).1
  · simp only [gapResponse,if_neg h,abs_zero,zero_mul]
    exact mul_nonneg (by norm_num) (driftStep_pos a).le

theorem earlier_response (sp : DriftSpacing a f) (i : Fin a.tail.length)
    (u : Fin (a.fittedPlan.ks.get i.succ)) (l : NameAt a) (h : l.1 < i.succ) :
    |p.gapResponse U x ⟨i.succ,u⟩ l - (laterDepth a i)⁻¹| * (fittedSource a f).width i.succ ≤
      (laterSigma a widthJ i)^2 + 8*driftStep a := by
  have dl := (sp.2 _ _ h).2
  have wl := (sp.2 _ _ h).1
  have dt := sp.1 i.succ
  have b := p.saved_half_gap U x ⟨i.succ,u⟩ l h
  have di := abs_le.mp (p.saved_depth_close U x ⟨i.succ,u⟩)
  have dj := abs_le.mp (p.saved_depth_close U x l)
  dsimp only at di b
  rw [depth_later] at dl wl dt b di
  rw [width_later] at di
  rw [gapResponse,if_pos h,width_later]
  refine Drift.inner_error (later_pos a i) (laterSigma_step a i).1.le
    (Drift.sigma_one a i) b dt ?_
  have nn := (separation_all a f i l.1 h).1
  rw [abs_le]
  constructor <;> linarith only [di.1,di.2,dj.1,dj.2,nn,dl,wl]

#print axioms drift_spacing
#print axioms later_response
#print axioms earlier_response
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
