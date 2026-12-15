import AllComparison

/-! Transfer a shrinking comparison along an increasing sequence of
degrees. Only the window endpoints are interpolated between the degrees.
No row, profile or contour at an omitted degree is asserted. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

variable {N : ℕ → ℕ} {x : ℝ}

theorem complete_scale (hs : StrictMono N) (y : ℕ → ℝ)
    (h : Tendsto (fun k => y k / √(N k:ℝ)) atTop (𝓝 x)) :
    ∃ Y : ℕ → ℝ, (∀ k, Y (N k) = y k) ∧
      Tendsto (fun n => Y n / √(n:ℝ)) atTop (𝓝 x) := by
  classical
  let Y (n : ℕ) := if q : ∃ k, N k = n then y q.choose else x * √(n:ℝ)
  have e (k : ℕ) : Y (N k) = y k := by
    have q : ∃ j, N j = N k := ⟨k,rfl⟩
    rw [show Y (N k) = _ from dif_pos q,hs.injective q.choose_spec]
  refine ⟨Y,e,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h ε hp)
  filter_upwards [eventually_ge_atTop (N b),eventually_gt_atTop 0] with n hn np
  by_cases q : ∃ k, N k = n
  · obtain ⟨k,rfl⟩ := q
    rw [e]
    exact hb k (hs.le_iff_le.mp hn)
  · rw [show Y n = _ from dif_neg q,mul_div_cancel_right₀ _ (by positivity),dist_self]
    exact hp

def missed (N : ℕ → ℕ) (bad : ℕ → P → Bool) (k : ℕ) :=
  pct (N k) ((columns (N k)).filter (bad k)).length

theorem subseq_squeeze (hN : Tendsto N atTop atTop)
    {e : ℕ → List ℕ} {bad : ℕ → P → Bool} {l u : ℕ → ℕ}
    (hl : Tendsto (fun n => (l n:ℝ)/√n) atTop (𝓝 x))
    (hu : Tendsto (fun n => (u n:ℝ)/√n) atTop (𝓝 x))
    (hb : Tendsto (missed N bad) atTop (𝓝 0))
    (hg : ∀ᶠ k in atTop, (e k).getLast?=some 1 ∧
       ∀ f, Profile (N k) f → bad k f = false → good (N k) (e k) (l (N k)) (u (N k)) f) :
    Tendsto (fun k => rawShare (N k) (e k)) atTop (𝓝 (predicted x)) ∧
    Tendsto (fun k => (vanishing (N k) (e k):ℝ) / Nat.card (Classes (N k))) atTop (𝓝 0) := by
  let win := fun (r : ℕ → ℕ) k => pct (N k) ((columns (N k)).filter (window (r (N k)))).length
  let neg := fun k => pct (N k) (negCount (N k) (e k))
  let z := fun k => pct (N k) (zeros (N k) (e k))
  have b : ∀ᶠ k in atTop, win l k - missed N bad k ≤ neg k ∧
      neg k + z k ≤ missed N bad k + win u k := by
    filter_upwards [hN.eventually (shift_growth hl).2.1,hN.eventually (shift_growth hu).2.1,hg]
      with k hn hm h
    obtain ⟨a,c⟩ := WindowLaw.bounds (N k) (e k) _ _ (bad k) h.1 hn hm h.2
    rw [← window_count (N k) (l (N k)) hn] at a
    rw [← window_count (N k) (u (N k)) hm] at c
    unfold win missed neg z pct
    constructor
    · rw [sub_le_iff_le_add',← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)
    · rw [← add_div,← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity)
  have left := ((window_limit cumulative_law hl).comp hN).sub hb
  rw [sub_zero] at left
  have right := hb.add ((window_limit cumulative_law hu).comp hN)
  rw [zero_add] at right
  have pos (k) : 0 ≤ z k := by unfold z pct; positivity
  have hn : Tendsto neg atTop (𝓝 (predicted x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
     (b.mono fun _ h => h.1) (b.mono fun k h => (le_add_of_nonneg_right (pos k)).trans h.2)
  have t := right.sub hn
  rw [sub_self] at t
  simp only [rawShare,negative_eq,vanish_eq,total_eq]
  exact ⟨hn,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall pos) (b.mono fun _ h => le_sub_iff_add_le'.mpr h.2)⟩

#print axioms complete_scale
#print axioms subseq_squeeze
end OPAC038.Limit
