import QuantCross

/-! The exact off-diagonal power kernel at arbitrary bounded weights.
    Both differentiated block dimensions appear in its denominator.
    The fitted depth gap absorbs every prescribed fixed power of T². -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Coupled.FiniteSource
open OPAC038.Torus.Iterated.Fitted.Spin
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
variable (s : FiniteSource ι κ)

def mixedPower (W : κ → ℂ) (i : ι) (z : ℂ) (j : ι) (y : ℂ) : ℂ :=
  ∑ p, (s.multiplicity p:ℂ) * W p * s.A p i z * s.A p j y /
    ((s.size i:ℂ) * (s.size j:ℂ))

omit [LinearOrder ι] [Fintype κ] in
theorem mixed_term (W : κ → ℂ) (p : κ) (i : ι) (z : ℂ) (j : ι) (y : ℂ)
    (ni : 0 < (s.size i:ℝ)) (nj : 0 < (s.size j:ℝ)) (hw : ‖W p‖ ≤ 4) :
    ((s.size i:ℝ)*(s.size j:ℝ)) * ‖(s.multiplicity p:ℂ) * W p * s.A p i z * s.A p j y /
      ((s.size i:ℂ) * (s.size j:ℂ))‖ ≤
      4 * (s.multiplicity p:ℝ) * (‖s.A p i z‖ * ‖s.A p j y‖) := by
  simp only [norm_div,norm_mul,Complex.norm_natCast,mul_div_cancel₀ _ (mul_pos ni nj).ne']
  have h := mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ (s.multiplicity p:ℝ) * ‖s.A p i z‖ * ‖s.A p j y‖)
  convert h using 1 <;> ring

omit [LinearOrder ι] in
theorem mixed_sum (W : κ → ℂ) {d H C : ℝ} (hd : 0 < d) (hh : 0 ≤ H)
    (inj : Function.Injective s.frequency)
    (cap : ∀ p, (s.frequency p:ℝ)*s.multiplicity p ≤ H)
    (i : ι) (z : ℂ) (j : ι) (y : ℂ) (ni : 0 < (s.size i:ℝ))
    (nj : 0 < (s.size j:ℝ)) (hw : ∀ p, ‖W p‖ ≤ 4)
    (pair : ∀ p, ‖s.A p i z‖ * ‖s.A p j y‖ ≤
      C^2 * |s.width i| * |s.width j| * (s.frequency p:ℝ)^2 *
        exp (-(s.frequency p:ℝ)*d/4)) :
    ((s.size i:ℝ)*(s.size j:ℝ)) * ‖s.mixedPower W i z j y‖ ≤
      256 * H * C^2 * |s.width i| * |s.width j| / d^2 := by
  let Q := 4 * H * C^2 * |s.width i| * |s.width j|
  have hp : 0 ≤ Q := by unfold Q; positivity
  have pt (p : κ) :
      ((s.size i:ℝ)*(s.size j:ℝ)) * ‖(s.multiplicity p:ℂ) * W p * s.A p i z * s.A p j y / ((s.size i:ℂ) * (s.size j:ℂ))‖ ≤
        Q * ((s.frequency p:ℝ) * exp (-(s.frequency p:ℝ)*(d/2)/2)) := by
    refine (s.mixed_term W p i z j y ni nj (hw p)).trans ?_
    refine (mul_le_mul_of_nonneg_left (pair p)
      (by positivity : 0 ≤ 4 * (s.multiplicity p:ℝ))).trans ?_
    rw [show -(s.frequency p:ℝ)*(d/2)/2 = -(s.frequency p:ℝ)*d/4 by ring]
    have h := mul_le_mul_of_nonneg_right (cap p)
      (by positivity : 0 ≤ 4*C^2*|s.width i| * |s.width j| * (s.frequency p:ℝ)*
        exp (-(s.frequency p:ℝ)*d/4))
    unfold Q
    convert h using 1 <;> ring
  have decay := decay_series (univ.image s.frequency) (by positivity : 0 < d/2)
  rw [sum_image inj.injOn] at decay
  unfold mixedPower
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_pos ni nj).le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun p _ => pt p)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left decay hp).trans_eq ?_
  unfold Q
  field_simp
  ring

end OPAC038.Coupled.FiniteSource

namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin FittedReference

set_option maxHeartbeats 900000 in
theorem fitted_mixed_poly (d : ℕ) (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (W : ↥(powers a f) → ℂ), (∀ k, ‖W k‖ ≤ 4) →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j y, ‖y‖ ≤ 40*R → i ≠ j →
        ‖s.mixedPower W i z j y‖ * (Saddle.T a.M ^ d)^2 ≤ 1/(16*(blocks a:ℝ)) := by
  let C := 2*(40*R+1)
  have cp : 0 < C := by unfold C; linarith
  obtain ⟨m₂,H₂⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨m₃,H₃⟩ := fitted_gap (by positivity : 0 < 4096*650*C^2) (14+2*d)
  refine ⟨m₂+m₃,?_⟩
  intro a am bd f hf reg s W hw i z hz j y hy ne
  have h₂ : s.Hierarchy (40*R) := H₂ a (by omega) bd f hf reg
  have lt : min i j < max i j := by
    rcases lt_or_gt_of_ne ne with l|l
    · rwa [min_eq_left l.le,max_eq_right l.le]
    rwa [min_eq_right l.le,max_eq_left l.le]
  have gt : max i j ≠ s.top := ne_of_gt ((first_le a (min i j)).trans_lt lt)
  have dp := h₂.depth (max i j) gt
  have wb : |s.width (max i j)| ≤ s.depth (max i j) := by
    have ha := h₂.widths (max i j) gt
    unfold FiniteSource.amplitude at ha
    linarith only [ha,dp,mul_nonneg (abs_nonneg (s.width (max i j))) h₂.nonneg]
  have nk (k : Index a) : 0 < (s.size k:ℝ) := by
    have l : 16 ≤ s.size k := a.all_large (List.get_mem a.ks k)
    exact_mod_cast (show 0 < s.size k by omega)
  have bp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  have b := s.mixed_sum W dp (Nat.cast_nonneg (α:=ℝ) (cutoff (index a.u)))
    (fitted_injective a f) (fitted_column_cap reg) i z j y (nk i) (nk j) hw
    (fitted_A_pair h₂ i z hz j y hy)
  let n := min (s.size i:ℝ) (s.size j:ℝ)
  let T := Saddle.T a.M
  have gap : 4096*650*(C*T^d)^2*T^14*|s.width (min i j)| ≤ s.depth (max i j) := by
    have e : 4096*650*C^2*T^(14+2*d)*|s.width (min i j)| ≤ s.depth (max i j) :=
      (H₃ a (by omega) f hf reg (min i j) (max i j) lt).1
    rw [pow_add,mul_comm 2 d,pow_mul] at e
    exact le_trans (le_of_eq (by ring)) e
  have np : 0 < n := lt_min (nk i) (nk j)
  have sn : √(a.M:ℝ) ≤ n*T^6 := by
    rcases le_total (s.size i:ℝ) (s.size j:ℝ) with l|l
    · rw [show n = _ from min_eq_left l]
      exact gap_size a f i
    rw [show n = _ from min_eq_right l]
    exact gap_size a f j
  refine sec_price (Nat.cast_nonneg (α:=ℝ) a.M) (by linarith only [a.large])
    np bp dp (abs_nonneg _) (abs_nonneg _) (gap_cutoff a) (gap_blocks a) sn gap wb ?_
  have eq : |s.width (min i j)| * |s.width (max i j)| = |s.width i| * |s.width j| := by
    rcases le_total i j with l|l
    · rw [min_eq_left l,max_eq_right l]
    rw [min_eq_right l,max_eq_left l,mul_comm]
  have n2 : n^2 ≤ (s.size i:ℝ)*(s.size j:ℝ) := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) np.le (nk i).le
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right n2 (norm_nonneg _)).trans b)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_assoc _ |s.width i|,mul_assoc _ |s.width (min i j)|,eq]
  unfold C T
  ring

theorem fitted_mixed_power (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (W : ↥(powers a f) → ℂ), (∀ k, ‖W k‖ ≤ 4) →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j y, ‖y‖ ≤ 40*R → i ≠ j →
        ‖s.mixedPower W i z j y‖ ≤ step a.M ^ 2 / (16*(blocks a:ℝ)) := by
  obtain ⟨m,h⟩ := fitted_mixed_poly 1 R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg s W hw i z hz j y hy ne
  have b := h a am bd f hf reg W hw i z hz j y hy ne
  obtain ⟨hc,he,hw'⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have cp : 0 ≤ Saddle.cube a.M := by linarith only [hc]
  have cl : (Saddle.cube a.M)^2 ≤ (Saddle.T a.M ^ 1)^2 := by
    rw [← he,pow_one]
    apply pow_le_pow_left₀ cp _ 2
    simpa using pow_le_pow_right₀ (by linarith only [hc] : 1 ≤ Saddle.cube a.M) (by decide : 1 ≤ 3)
  have k := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left cl (norm_nonneg _)).trans b) (sq_nonneg (step a.M))
  rw [mul_assoc _ ((Saddle.cube a.M)^2),← mul_pow,mul_comm (Saddle.cube a.M),hw',one_pow,
    mul_one,div_mul_eq_mul_div,one_mul] at k
  exact k

#print axioms OPAC038.Coupled.FiniteSource.mixed_sum
#print axioms fitted_mixed_poly
#print axioms fitted_mixed_power
end OPAC038.Torus.Iterated.Fitted.Outside

