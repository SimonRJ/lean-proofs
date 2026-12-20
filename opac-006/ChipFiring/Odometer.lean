module

public import ChipFiring.Basic

@[expose] public section

/-!
# The odometer function and unlabeled stabilisation

For `4k + 3 = 4m - 1` chips (`m = k + 1`) starting at the origin, the
number of firings at site `i` in any legal sequence is at most
`odometer k i = (m - |i|) ^ 2` for `|i| ≤ m`, and `0` otherwise
(least-action principle), with equality for terminal sequences, whose
chip counts are `finalCount k i`: one chip at each of `-m, 0, m`, two
chips at every other site in `[-m, m]`, and none outside.  A configuration
is terminal when every site has at most two chips, since a move needs
three chips at a common site.
-/

namespace ChipFiring

/-- The odometer function: total number of firings at site `i` in a
complete process.  With `m = k + 1` this is `(m - |i|) ^ 2` for
`|i| ≤ m` and `0` for `|i| ≥ m` (truncated subtraction gives `0` at
`|i| = m` as well). -/
def odometer (k : ℕ) (i : ℤ) : ℕ := (k + 1 - i.natAbs) ^ 2

/-- Terminal chip count at site `i`: one chip at `-m, 0, m` (where
`m = k + 1`), two chips at the other sites of `[-m, m]`, none outside. -/
def finalCount (k : ℕ) (i : ℤ) : ℤ :=
  if i.natAbs ≤ k + 1 then
    (if i = 0 ∨ i.natAbs = k + 1 then 1 else 2)
  else 0

theorem finalCount_le_two (k : ℕ) (i : ℤ) : finalCount k i ≤ 2 := by
  unfold finalCount
  split
  · split <;> norm_num
  · norm_num

theorem finalCount_nonneg (k : ℕ) (i : ℤ) : 0 ≤ finalCount k i := by
  unfold finalCount
  split
  · split <;> norm_num
  · norm_num

theorem odometer_eq_zero_of_le_natAbs {k : ℕ} {i : ℤ}
    (h : k + 1 ≤ i.natAbs) : odometer k i = 0 := by
  unfold odometer
  rw [Nat.sub_eq_zero_of_le h]
  norm_num

theorem natAbs_lt_of_odometer_pos {k : ℕ} {i : ℤ}
    (h : 0 < odometer k i) : i.natAbs < k + 1 := by
  by_contra hle
  push Not at hle
  rw [odometer_eq_zero_of_le_natAbs hle] at h
  exact lt_irrefl 0 h

theorem natAbs_gt_of_not_mem_Icc {k : ℕ} {j : ℤ}
    (h : j ∉ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1)) :
    k + 1 < j.natAbs := by
  simp only [Finset.mem_Icc, not_and, not_le] at h
  have hcast : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  by_cases hj : 0 ≤ j
  · have := h (by omega)
    omega
  · omega

/-- The odometer identity: firing `odometer k i` times at every site `i`
turns the initial configuration (`4k + 3` chips at `0`) into the final
counts.  Each firing removes two chips from its site and adds one to
each neighbour. -/
theorem odometer_identity (k : ℕ) (i : ℤ) :
    (if i = 0 then (4 * k + 3 : ℤ) else 0)
      - 2 * odometer k i + odometer k (i - 1) + odometer k (i + 1)
      = finalCount k i := by
  set n := i.natAbs with hn
  have hsign : i = n ∨ i = -(n : ℤ) := by
    by_cases h : 0 ≤ i
    · left; rw [hn, Int.natAbs_of_nonneg h]
    · right
      have hcast : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
      rw [hn]
      omega
  -- Neighbour odometer values in terms of `n`.
  have hneigh : (odometer k (i - 1) : ℤ) + odometer k (i + 1) =
      if n = 0 then (2 * (k : ℤ) ^ 2)
      else (((k + 1 - (n - 1)) ^ 2 : ℕ) : ℤ) +
        (((k + 1 - (n + 1)) ^ 2 : ℕ) : ℤ) := by
    rcases hsign with hi | hi
    · rw [hi]
      by_cases hn0 : n = 0
      · rw [hn0]; simp [odometer]; ring
      · have h1 : ((n : ℤ) - 1).natAbs = n - 1 := by
          rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega]
          exact Int.natAbs_natCast _
        have h2 : ((n : ℤ) + 1).natAbs = n + 1 := by
          rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
          exact Int.natAbs_natCast _
        simp [odometer, h1, h2, hn0]
    · rw [hi]
      by_cases hn0 : n = 0
      · rw [hn0]; simp [odometer]; ring
      · have h1 : (-(n : ℤ) - 1).natAbs = n + 1 := by
          rw [show -(n : ℤ) - 1 = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring,
            Int.natAbs_neg]
          exact Int.natAbs_natCast _
        have h2 : (-(n : ℤ) + 1).natAbs = n - 1 := by
          rw [show -(n : ℤ) + 1 = -(((n - 1 : ℕ) : ℤ)) by omega,
            Int.natAbs_neg]
          exact Int.natAbs_natCast _
        simp [odometer, h1, h2, hn0, add_comm]
  have hu : odometer k i = (k + 1 - n) ^ 2 := rfl
  by_cases hn0 : n = 0
  · have hi : i = 0 := by
      rcases hsign with h | h <;> rw [hn0] at h <;> simpa using h
    subst hi
    simp only [hn0, ite_true] at hneigh
    have hfc : finalCount k 0 = 1 := by simp [finalCount]
    rw [hu, hn0, hfc]
    simp only [ite_true, zero_sub, zero_add] at hneigh ⊢
    push_cast
    linear_combination hneigh
  · have hi : i ≠ 0 := by
      intro h; apply hn0; rw [hn, h]; rfl
    simp only [hn0, ite_false] at hneigh
    simp only [hi, ite_false]
    by_cases hnk : n < k + 1
    · -- `1 ≤ n ≤ k`: final count `2`, neighbours `(k + 2 - n) ^ 2` and
      -- `(k - n) ^ 2`.
      have hfc : finalCount k i = 2 := by
        unfold finalCount
        simp [show i.natAbs ≤ k + 1 by omega, hi,
          show i.natAbs ≠ k + 1 by omega]
      rw [hu, hfc]
      have e1 : k + 1 - (n - 1) = k + 2 - n := by omega
      have e2 : k + 1 - (n + 1) = k - n := by omega
      rw [e1, e2] at hneigh
      have c1 : (((k + 1 - n) ^ 2 : ℕ) : ℤ) = ((k : ℤ) + 1 - n) ^ 2 := by
        rw [Nat.cast_pow, show ((k + 1 - n : ℕ) : ℤ) = (k : ℤ) + 1 - n by omega]
      have c2 : (((k + 2 - n) ^ 2 : ℕ) : ℤ) = ((k : ℤ) + 2 - n) ^ 2 := by
        rw [Nat.cast_pow, show ((k + 2 - n : ℕ) : ℤ) = (k : ℤ) + 2 - n by omega]
      have c3 : (((k - n) ^ 2 : ℕ) : ℤ) = ((k : ℤ) - n) ^ 2 := by
        rw [Nat.cast_pow, show ((k - n : ℕ) : ℤ) = (k : ℤ) - n by omega]
      rw [c2, c3] at hneigh
      rw [c1]
      linear_combination hneigh
    · by_cases hneq : n = k + 1
      · -- `n = m`: final count `1`, odometer `0`, one neighbour fires once.
        have hfc : finalCount k i = 1 := by
          unfold finalCount
          simp [show i.natAbs = k + 1 by omega]
        rw [hu, hfc]
        have e0 : k + 1 - n = 0 := by omega
        have e1 : k + 1 - (n - 1) = 1 := by omega
        have e2 : k + 1 - (n + 1) = 0 := by omega
        rw [e1, e2] at hneigh
        rw [e0]
        norm_num at hneigh ⊢
        linear_combination hneigh
      · -- `n > m`: everything is `0`.
        have hfc : finalCount k i = 0 := by
          unfold finalCount
          simp [show ¬ i.natAbs ≤ k + 1 by omega]
        rw [hu, hfc]
        have e0 : k + 1 - n = 0 := by omega
        have e1 : k + 1 - (n - 1) = 0 := by omega
        have e2 : k + 1 - (n + 1) = 0 := by omega
        rw [e1, e2] at hneigh
        rw [e0]
        norm_num at hneigh ⊢
        linear_combination hneigh

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k)

/-- Chip-count equation in terms of firing counts. -/
theorem count_eq_of_firings {t : ℕ} (ht : t ≤ S.T) (i : ℤ) :
    count (S.pos t) i = (if i = 0 then (4 * k + 3 : ℤ) else 0)
      - 2 * S.firings t i + S.firings t (i - 1) + S.firings t (i + 1) := by
  induction t with
  | zero =>
    have hcount : count (S.pos 0) i =
        if i = 0 then (4 * k + 3 : ℤ) else 0 := by
      unfold count
      by_cases hi : i = 0
      · subst hi
        simp [S.start]
      · simp only [hi, ite_false]
        exact Finset.sum_eq_zero fun x _ => by
          simp [S.start, show (0 : ℤ) ≠ i from fun h => hi h.symm]
    rw [hcount]
    simp [S.firings_zero]
  | succ t ih =>
    have htT : t < S.T := by omega
    rw [S.count_succ htT i, ih (by omega),
      S.firings_succ t i, S.firings_succ t (i - 1), S.firings_succ t (i + 1)]
    by_cases h1 : S.site t = i <;> by_cases h2 : S.site t = i - 1 <;>
      by_cases h3 : S.site t = i + 1 <;>
      simp [h1, h2, h3, show (i = S.site t - 1) ↔ S.site t = i + 1 by omega,
        show (i = S.site t + 1) ↔ S.site t = i - 1 by omega,
        show (i = S.site t) ↔ S.site t = i by omega] <;> omega

/-- Chip-count equation measured against the final configuration. -/
theorem count_eq_final_add {t : ℕ} (ht : t ≤ S.T) (i : ℤ) :
    count (S.pos t) i = finalCount k i
      + 2 * ((odometer k i : ℤ) - S.firings t i)
      - ((odometer k (i - 1) : ℤ) - S.firings t (i - 1))
      - ((odometer k (i + 1) : ℤ) - S.firings t (i + 1)) := by
  have h1 := S.count_eq_of_firings ht i
  have h2 := odometer_identity k i
  omega

/-- Least-action principle: no site fires more often than the odometer
function allows. -/
theorem firings_le_odometer {t : ℕ} (ht : t ≤ S.T) (i : ℤ) :
    S.firings t i ≤ odometer k i := by
  induction t generalizing i with
  | zero => simp [S.firings_zero]
  | succ t ih =>
    have htT : t < S.T := by omega
    rw [S.firings_succ]
    by_cases hsite : S.site t = i
    · simp only [hsite, ite_true]
      by_contra hle
      push Not at hle
      have hfi : S.firings t i = odometer k i := by
        have := ih (by omega) i
        omega
      have hcount := S.count_eq_final_add (t := t) (by omega) i
      have hge := S.three_le_count_site htT
      rw [hsite] at hge
      have h1 := ih (by omega) (i - 1)
      have h2 := ih (by omega) (i + 1)
      have hfc := finalCount_le_two k i
      omega
    · simp only [hsite, ite_false]
      exact ih (by omega) i

/-- Every legal sequence has length at most the total odometer sum over
`[-m, m]` (`m = k + 1`): the process always terminates. -/
theorem length_le :
    S.T ≤ ∑ i ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1), odometer k i := by
  have hsite : ∀ s, s < S.T →
      S.site s ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1) := by
    intro s hs
    by_contra hmem
    have hlt : k + 1 < (S.site s).natAbs := natAbs_gt_of_not_mem_Icc hmem
    have hle := S.firings_le_odometer (le_refl S.T) (S.site s)
    rw [odometer_eq_zero_of_le_natAbs (by omega)] at hle
    have hpos : 0 < S.firings S.T (S.site s) := by
      have h1 := S.firings_lt_of_site_eq (i := S.site s) rfl hs
      have h2 := S.firings_mono (t₁ := 0) (t₂ := s) (Nat.zero_le s) (S.site s)
      rw [S.firings_zero] at h2
      omega
    omega
  have hsum : ∑ i ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1),
      S.firings S.T i = S.T := by
    unfold firings
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [Finset.sum_ite_eq _ (S.site s) (fun _ => 1)]
      simp [hsite s hs]
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => S.firings_le_odometer (le_refl S.T) i

/-- A terminal sequence (at most two chips at every site) fires each
site exactly the odometer number of times. -/
theorem firings_terminal_eq_odometer
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) (i : ℤ) :
    S.firings S.T i = odometer k i := by
  by_contra hne
  -- The deficit `g i = odometer k i - firings T i` is somewhere positive.
  set g : ℤ → ℕ := fun j => odometer k j - S.firings S.T j with hg
  have hgpos : ∃ j, 0 < g j := by
    refine ⟨i, ?_⟩
    have hle := S.firings_le_odometer (le_refl S.T) i
    unfold g
    omega
  -- Choose a site maximising the deficit, outermost among those.
  obtain ⟨i₀, hi₀mem, hi₀max⟩ :=
    Finset.exists_max_image (Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1)) g
      ⟨0, by simp only [Finset.mem_Icc]; constructor <;> omega⟩
  have hg0 : 0 < g i₀ := by
    obtain ⟨j, hj⟩ := hgpos
    by_cases hjmem : j ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1)
    · exact hj.trans_le (hi₀max j hjmem)
    · -- `g j = 0` outside the interval, contradiction.
      exfalso
      have hlt : k + 1 < j.natAbs := natAbs_gt_of_not_mem_Icc hjmem
      have : g j = 0 := by
        unfold g
        rw [odometer_eq_zero_of_le_natAbs (by omega)]
        exact Nat.zero_sub _
      omega
  -- Among maximisers choose one with largest `natAbs`.
  set A := (Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1)).filter
    (fun j => g j = g i₀) with hA
  obtain ⟨j₀, hj₀mem, hj₀max⟩ :=
    Finset.exists_max_image A (fun j => j.natAbs)
      ⟨i₀, by simp [hA, hi₀mem]⟩
  simp only [hA, Finset.mem_filter] at hj₀mem
  obtain ⟨hj₀Icc, hj₀g⟩ := hj₀mem
  have hgj : 0 < g j₀ := by rw [hj₀g]; exact hg0
  have hjabs : j₀.natAbs < k + 1 := by
    have hpos : 0 < odometer k j₀ := by
      unfold g at hgj
      omega
    exact natAbs_lt_of_odometer_pos hpos
  have hg_le : ∀ j, g j ≤ g j₀ := by
    intro j
    by_cases hjmem : j ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1)
    · rw [hj₀g]
      exact hi₀max j hjmem
    · have hlt : k + 1 < j.natAbs := natAbs_gt_of_not_mem_Icc hjmem
      have : g j = 0 := by
        unfold g
        rw [odometer_eq_zero_of_le_natAbs (by omega)]
        exact Nat.zero_sub _
      omega
  have hg_strict_out : ∀ j : ℤ, j.natAbs = j₀.natAbs + 1 →
      j ∈ Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) + 1) → g j < g j₀ := by
    intro j hjabs' hjmem
    rcases eq_or_lt_of_le (hg_le j) with h | h
    · exfalso
      have hjA : j ∈ A := by
        simp only [hA, Finset.mem_filter]
        exact ⟨hjmem, by rw [h, hj₀g]⟩
      have := hj₀max j hjA
      omega
    · exact h
  -- The count at `j₀` is at least three, contradicting terminality.
  have hcount := S.count_eq_final_add (le_refl S.T) j₀
  have hle2 := hterm j₀
  have hgle1 := hg_le (j₀ - 1)
  have hgle2 := hg_le (j₀ + 1)
  -- Rewrite the equation in terms of `g`.
  have hg_eq : ∀ j, ((odometer k j : ℤ) - S.firings S.T j) = g j := by
    intro j
    unfold g
    have hle := S.firings_le_odometer (le_refl S.T) j
    rw [Nat.cast_sub hle]
  rw [hg_eq, hg_eq, hg_eq] at hcount
  have hfc_of_ne : j₀ ≠ 0 → finalCount k j₀ = 2 := by
    intro hj
    unfold finalCount
    simp [show j₀.natAbs ≤ k + 1 by omega, hj,
      show j₀.natAbs ≠ k + 1 by omega]
  rcases lt_trichotomy j₀ 0 with hj | hj | hj
  · have hstrict : g (j₀ - 1) < g j₀ := by
      apply hg_strict_out
      · have e1 : ((j₀ - 1).natAbs : ℤ) = |j₀ - 1| := Int.natCast_natAbs _
        have e2 : (j₀.natAbs : ℤ) = |j₀| := Int.natCast_natAbs _
        omega
      · simp only [Finset.mem_Icc]
        have e2 : (j₀.natAbs : ℤ) = |j₀| := Int.natCast_natAbs _
        constructor <;> omega
    rw [hfc_of_ne (ne_of_lt hj)] at hcount
    omega
  · subst hj
    have hstrict1 : g (0 - 1) < g 0 := by
      apply hg_strict_out
      · simp
      · simp only [Finset.mem_Icc]
        constructor <;> omega
    have hstrict2 : g (0 + 1) < g 0 := by
      apply hg_strict_out
      · simp
      · simp only [Finset.mem_Icc]
        constructor <;> omega
    have hfc : finalCount k 0 = 1 := by simp [finalCount]
    rw [hfc] at hcount
    omega
  · have hstrict : g (j₀ + 1) < g j₀ := by
      apply hg_strict_out
      · have e1 : ((j₀ + 1).natAbs : ℤ) = |j₀ + 1| := Int.natCast_natAbs _
        have e2 : (j₀.natAbs : ℤ) = |j₀| := Int.natCast_natAbs _
        omega
      · simp only [Finset.mem_Icc]
        have e2 : (j₀.natAbs : ℤ) = |j₀| := Int.natCast_natAbs _
        constructor <;> omega
    rw [hfc_of_ne (ne_of_gt hj)] at hcount
    omega

/-- Terminal chip counts: one chip at `-m, 0, m`, two at the other sites
of `[-m, m]`, none elsewhere. -/
theorem count_terminal_eq_finalCount
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) (i : ℤ) :
    count (S.pos S.T) i = finalCount k i := by
  have h := S.count_eq_final_add (le_refl S.T) i
  rw [S.firings_terminal_eq_odometer hterm i,
    S.firings_terminal_eq_odometer hterm (i - 1),
    S.firings_terminal_eq_odometer hterm (i + 1)] at h
  simpa using h

end MoveSeq

end ChipFiring
