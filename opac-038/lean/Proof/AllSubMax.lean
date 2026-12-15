import AllMax

/-! A family along any unbounded sequence of degrees transfers its
limiting negative density to both upper limits. Vanishing zero density
also gives convergence of the nonzero-normalized fraction on the
original rows, even after arbitrary cofinal reindexing. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction SignCharacter

theorem nonzero_subsequence {N : ℕ → ℕ} {e : ℕ → List ℕ} {L : ℝ}
    (neg : Tendsto (fun k => rawShare (N k) (e k)) atTop (𝓝 L))
    (zero : Tendsto (fun k => (vanishing (N k) (e k):ℝ) / Nat.card (Classes (N k)))
      atTop (𝓝 0)) :
    Tendsto (fun k => nonzeroShare (N k) (e k)) atTop (𝓝 L) := by
  have h := neg.div (zero.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
  rw [sub_zero,div_one] at h
  apply h.congr'
  filter_upwards with k
  have b : vanishing (N k) (e k) ≤ Nat.card (Classes (N k)) :=
    (Nat.le_add_left _ _).trans (counts_le _ _)
  have pos : 0 < (Nat.card (Classes (N k)):ℝ) := by rw [total_eq]; exact positive_p _
  change (negatives (N k) (e k):ℝ)/Nat.card (Classes (N k)) /
    (1 - (vanishing (N k) (e k):ℝ) / Nat.card (Classes (N k))) = _
  rw [← div_self pos.ne',← sub_div,div_div_div_cancel_right₀ pos.ne',nonzeroShare,Nat.cast_sub b]

theorem nonzero_reindex {N : ℕ → ℕ} {e : ℕ → List ℕ} {L : ℝ}
    (neg : Tendsto (fun k => rawShare (N k) (e k)) atTop (𝓝 L))
    (zero : Tendsto (fun k => (vanishing (N k) (e k):ℝ) / Nat.card (Classes (N k)))
      atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k => nonzeroShare (N (φ k)) (e (φ k))) atTop (𝓝 L) :=
  (nonzero_subsequence neg zero).comp hφ

theorem both_limsup_of_rows {N : ℕ → ℕ} {e : ℕ → List ℕ} {L : ℝ}
    (hN : Tendsto N atTop atTop) (hV : ∀ k, Valid (N k) (e k))
    (neg : Tendsto (fun k => rawShare (N k) (e k)) atTop (𝓝 L)) :
    L ≤ limsup rawMax atTop ∧ L ≤ limsup nonzeroMax atTop := by
  have h : L ≤ limsup rawMax atTop := by
    by_contra! bad
    obtain ⟨r,u,v⟩ := exists_between bad
    have freq : ∃ᶠ n in atTop, r ≤ rawMax n := by
      rw [frequently_atTop]
      intro b
      obtain ⟨k,hb,hr⟩ := ((hN.eventually (eventually_ge_atTop b)).and
        (neg.eventually (lt_mem_nhds v))).exists
      exact ⟨N k,hb,hr.le.trans (raw_le_max (hV k))⟩
    exact (not_le_of_gt u) (le_limsup_of_frequently_le freq rawMax_below)
  exact ⟨h,h.trans (limsup_le_limsup (Eventually.of_forall rawMax_le_nonzeroMax)
    rawMax_above.isCoboundedUnder_le nonzeroMax_below)⟩

theorem both_limsup_subsequence
    (h : ∃ N : ℕ → ℕ, ∃ e : ℕ → List ℕ, Tendsto N atTop atTop ∧
      (∀ k, Valid (N k) (e k)) ∧
      Tendsto (fun k => rawShare (N k) (e k)) atTop (𝓝 (predicted (16/25))) ∧
      Tendsto (fun k => (vanishing (N k) (e k):ℝ) / Nat.card (Classes (N k)))
        atTop (𝓝 0)) :
    predicted (16/25) ≤ limsup rawMax atTop ∧
    predicted (16/25) ≤ limsup nonzeroMax atTop := by
  obtain ⟨N,e,hN,v,neg,_⟩ := h
  exact both_limsup_of_rows hN v neg

#print axioms nonzero_subsequence
#print axioms nonzero_reindex
#print axioms both_limsup_of_rows
#print axioms both_limsup_subsequence
end OPAC038.Limit
