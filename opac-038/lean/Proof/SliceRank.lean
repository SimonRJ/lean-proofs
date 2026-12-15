import SlicePower

/-!
The reference centre in the logarithmic expansion uses the original
rank even when some coordinates have been deleted. One orthogonal
family works at every smaller rank with the Gaussian scale held fixed.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Powers
open Ensemble ExpTilt
variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NoAtoms μ]
variable {D R : ℝ} {p n : ℕ}

theorem common_diagonal (nz : μ ≠ 0) (hd : 0 ≤ D) (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (n : ℕ) {f : ℝ → ℝ} (hc : Continuous f) {U : ℝ} (hU : ∀ x, |f x| ≤ U) :
    ∃ a : ℕ → ℝ, (∀ i < n, |a i| ≤ U) ∧
      ∀ p ≤ n, average μ p f = ∑ i ∈ range p, a i := by
  have cm (i : ℕ) : Continuous (mon i) := continuous_id'.pow _
  obtain ⟨Q,h⟩ := build_initial hs cm (k:=n+1) (fun i _ => mon_free nz i)
  let a := fun i => ∫ x, f x * (Q i x * Q i x) ∂μ
  refine ⟨a,?_,?_⟩
  · intro i hi
    have t := h.orth i i (by omega) (by omega)
    rw [if_pos rfl] at t
    have q := (Frame.compact_integrable ((h.cont i).mul (h.cont i)) hs).const_mul U
    have v : (∫ x, U * (Q i x * Q i x) ∂μ) = U := by
      rw [integral_const_mul,t,mul_one]
    unfold a
    rw [← Real.norm_eq_abs]
    apply le_trans _ v.le
    apply norm_integral_le_of_norm_le q
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_self_nonneg (Q i x))]
    exact mul_le_mul_of_nonneg_right (hU x) (mul_self_nonneg _)
  · rintro (_|k) hk
    · simp [average,S]
    have step (i : ℕ) (hi : i ≤ k) : Span Q (i+2) (fun x => x * Q i x) := by
      have eq (j : ℕ) (hj : j < i+1) : Span mon (i+2) (fun x => x * mon j x) := by
        rw [show (fun x => x * mon j x) = mon (j+1) by funext x; simp only [mon,pow_succ']]
        exact Span.basis mon (by omega)
      have v := (h.forward i (by omega)).times (fun x => x)
      have w : Span mon (i+2) (fun x => x * Q i x) := v.transport eq
      exact w.transport (fun j hj => (h.reverse j (by omega)).weaken hj)
    let B : Frame μ D k := ⟨hd,hs,Q,h.cont,fun i j hi hj =>
      h.orth i j (by omega) (by omega),step⟩
    have inc : ∀ i < k+1, Span Q (k+1) (mon i) :=
      fun i hi => (h.reverse i (by omega)).weaken hi
    obtain ⟨c,e⟩ := linear_det inc
    have eq (x : Fin (k+1) → ℝ) : delta x^2 = c^2 * (alt B.table x)^2 := by
      rw [← mon_det,e,mul_pow]
      rfl
    rw [identify nz hd hs B hc eq, ← Fin.sum_univ_eq_sum_range a]
    rfl

theorem average_rank (nz : μ ≠ 0) (hd : 0 ≤ D) (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (hp : p ≤ n) {f : ℝ → ℝ} (hc : Continuous f) {U : ℝ} (hU : ∀ x, |f x| ≤ U) :
    |average μ n f - average μ p f| ≤ ((n-p:ℕ):ℝ) * U := by
  obtain ⟨a,b,e⟩ := common_diagonal nz hd hs n hc hU
  rw [e n le_rfl,e p hp,← Finset.sum_sdiff (range_mono hp),add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=range n \ range p) (fun i hi =>
    b i (mem_range.mp (mem_sdiff.mp hi).1))).trans
  rw [sum_const,nsmul_eq_mul,card_sdiff (range_mono hp),card_range,card_range]

theorem clipped_rank (nz : μ ≠ 0) (hd : 0 ≤ D) (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (hp : p ≤ n) (rp : 0 < R) (j : ℕ) :
    |average μ n (clippedPower R j) - average μ p (clippedPower R j)| ≤
      ((n-p:ℕ):ℝ) * R^(j+1) := by
  apply average_rank nz hd hs hp (power_cont _ _)
  intro x
  rw [clippedPower,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (clip_limit rp x) _

end OPAC038.Compact.Powers
