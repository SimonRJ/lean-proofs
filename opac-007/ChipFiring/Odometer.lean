module

public import ChipFiring.Basic

@[expose] public section

/-!
# The odometer function and unlabeled stabilisation

For `4m` chips starting at the origin, the number of firings at site `i`
in any legal sequence is at most `odometer m i = C(m + 1 - |i|, 2)`
(least-action principle), with equality for terminal sequences, whose
chip counts are `finalCount m i` (two chips at each site `±1, …, ±m`).
This is the unlabeled part of Klivans–Liscio Theorem 3.2 (cf. their
Theorems 2.4–2.5 for the `r = 1` case).
-/

namespace ChipFiring

/-- The odometer function: total number of firings at site `i` in a
complete process. -/
def odometer (m : ℕ) (i : ℤ) : ℕ := Nat.choose (m + 1 - i.natAbs) 2

/-- Terminal chip count at site `i`: two chips at each of `±1, …, ±m`. -/
def finalCount (m : ℕ) (i : ℤ) : ℤ :=
  if 1 ≤ i.natAbs ∧ i.natAbs ≤ m then 2 else 0

theorem finalCount_le_two (m : ℕ) (i : ℤ) : finalCount m i ≤ 2 := by
  unfold finalCount; split <;> norm_num

theorem finalCount_nonneg (m : ℕ) (i : ℤ) : 0 ≤ finalCount m i := by
  unfold finalCount; split <;> norm_num

theorem odometer_eq_zero_of_le_natAbs {m : ℕ} {i : ℤ} (h : m ≤ i.natAbs) :
    odometer m i = 0 := by
  unfold odometer
  apply Nat.choose_eq_zero_of_lt
  omega

theorem natAbs_lt_of_odometer_pos {m : ℕ} {i : ℤ} (h : 0 < odometer m i) :
    i.natAbs < m := by
  by_contra hle
  push Not at hle
  rw [odometer_eq_zero_of_le_natAbs hle] at h
  exact lt_irrefl 0 h

theorem natAbs_gt_of_not_mem_Icc {m : ℕ} {j : ℤ}
    (h : j ∉ Finset.Icc (-(m : ℤ)) m) : m < j.natAbs := by
  simp only [Finset.mem_Icc, not_and, not_le] at h
  have hcast : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  by_cases hj : 0 ≤ j
  · have := h (by omega)
    omega
  · omega

private theorem choose_two_add (j : ℕ) :
    (Nat.choose (j + 2) 2 : ℤ) + Nat.choose j 2 =
      2 * Nat.choose (j + 1) 2 + 1 := by
  have h1 : Nat.choose (j + 2) 2 = Nat.choose (j + 1) 1 + Nat.choose (j + 1) 2 :=
    Nat.choose_succ_succ (j + 1) 1
  have h2 : Nat.choose (j + 1) 2 = Nat.choose j 1 + Nat.choose j 2 :=
    Nat.choose_succ_succ j 1
  simp [Nat.choose_one_right] at h1 h2
  omega

private theorem choose_succ_two (j : ℕ) :
    (Nat.choose (j + 1) 2 : ℤ) = Nat.choose j 2 + j := by
  have h2 : Nat.choose (j + 1) 2 = Nat.choose j 1 + Nat.choose j 2 :=
    Nat.choose_succ_succ j 1
  simp [Nat.choose_one_right] at h2
  omega

/-- The odometer identity: firing `odometer m i` times at every site `i`
turns the initial configuration into the final counts. -/
theorem odometer_identity (m : ℕ) (i : ℤ) :
    (if i = 0 then (4 * m : ℤ) else 0)
      - 4 * odometer m i + 2 * odometer m (i - 1) + 2 * odometer m (i + 1)
      = finalCount m i := by
  set k := i.natAbs with hk
  have hsign : i = k ∨ i = -(k : ℤ) := by
    by_cases h : 0 ≤ i
    · left; rw [hk, Int.natAbs_of_nonneg h]
    · right
      have hcast : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
      rw [hk]
      omega
  -- Neighbour odometer values in terms of `k`.
  have hneigh : (odometer m (i - 1) : ℤ) + odometer m (i + 1) =
      if k = 0 then (2 * Nat.choose m 2 : ℤ)
      else (Nat.choose (m + 1 - (k - 1)) 2 : ℤ) + Nat.choose (m + 1 - (k + 1)) 2 := by
    rcases hsign with hi | hi
    · rw [hi]
      by_cases hk0 : k = 0
      · rw [hk0]; simp [odometer]; ring
      · have h1 : ((k : ℤ) - 1).natAbs = k - 1 := by
          rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]
          exact Int.natAbs_natCast _
        have h2 : ((k : ℤ) + 1).natAbs = k + 1 := by
          rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
          exact Int.natAbs_natCast _
        simp [odometer, h1, h2, hk0]
    · rw [hi]
      by_cases hk0 : k = 0
      · rw [hk0]; simp [odometer]; ring
      · have h1 : (-(k : ℤ) - 1).natAbs = k + 1 := by
          rw [show -(k : ℤ) - 1 = -(((k + 1 : ℕ) : ℤ)) by push_cast; ring,
            Int.natAbs_neg]
          exact Int.natAbs_natCast _
        have h2 : (-(k : ℤ) + 1).natAbs = k - 1 := by
          rw [show -(k : ℤ) + 1 = -(((k - 1 : ℕ) : ℤ)) by omega,
            Int.natAbs_neg]
          exact Int.natAbs_natCast _
        simp [odometer, h1, h2, hk0, add_comm]
  by_cases hk0 : k = 0
  · have hi : i = 0 := by
      rcases hsign with h | h <;> rw [hk0] at h <;> simpa using h
    subst hi
    simp only [hk0, ite_true] at hneigh ⊢
    have hu : odometer m 0 = Nat.choose (m + 1) 2 := by simp [odometer]
    have hfc : finalCount m 0 = 0 := by simp [finalCount]
    rw [hu, hfc]
    have := choose_succ_two m
    omega
  · have hi : i ≠ 0 := by
      intro h; apply hk0; rw [hk, h]; rfl
    simp only [hk0, ite_false] at hneigh
    simp only [hi, ite_false]
    have hu : odometer m i = Nat.choose (m + 1 - k) 2 := rfl
    rw [hu]
    by_cases hkm : k < m
    · have hfc : finalCount m i = 2 := by
        unfold finalCount
        simp [show 1 ≤ i.natAbs from by omega, show i.natAbs ≤ m from by omega]
      rw [hfc]
      have e1 : m + 1 - (k - 1) = (m - k) + 2 := by omega
      have e2 : m + 1 - (k + 1) = m - k := by omega
      have e3 : m + 1 - k = (m - k) + 1 := by omega
      rw [e1, e2] at hneigh
      rw [e3]
      have := choose_two_add (m - k)
      omega
    · by_cases hkeq : k = m
      · have hfc : finalCount m i = 2 := by
          unfold finalCount
          simp [show 1 ≤ i.natAbs from by omega, show i.natAbs ≤ m from by omega]
        rw [hfc]
        have e1 : m + 1 - (k - 1) = 2 := by omega
        have e2 : m + 1 - (k + 1) = 0 := by omega
        have e3 : m + 1 - k = 1 := by omega
        rw [e1, e2] at hneigh
        rw [e3]
        norm_num at hneigh ⊢
        omega
      · have hfc : finalCount m i = 0 := by
          unfold finalCount
          simp only [show ¬(1 ≤ i.natAbs ∧ i.natAbs ≤ m) from by omega, ite_false]
        rw [hfc]
        have e1 : m + 1 - (k - 1) ≤ 1 := by omega
        have e2 : m + 1 - (k + 1) = 0 := by omega
        have e3 : m + 1 - k = 0 := by omega
        have c1 : Nat.choose (m + 1 - (k - 1)) 2 = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [c1, e2] at hneigh
        rw [e3]
        norm_num at hneigh ⊢
        omega

namespace MoveSeq

variable {m : ℕ} (S : MoveSeq m)

/-- Chip-count equation in terms of firing counts. -/
theorem count_eq_of_firings {t : ℕ} (ht : t ≤ S.T) (i : ℤ) :
    count (S.pos t) i = (if i = 0 then (4 * m : ℤ) else 0)
      - 4 * S.firings t i + 2 * S.firings t (i - 1) + 2 * S.firings t (i + 1) := by
  induction t with
  | zero =>
    have hcount : count (S.pos 0) i = if i = 0 then (4 * m : ℤ) else 0 := by
      unfold count
      by_cases hi : i = 0
      · subst hi
        simp [S.start]
      · simp only [hi, ite_false]
        exact Finset.sum_eq_zero fun x _ => by simp [S.start, show (0 : ℤ) ≠ i from fun h => hi h.symm]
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
    count (S.pos t) i = finalCount m i
      + 4 * ((odometer m i : ℤ) - S.firings t i)
      - 2 * ((odometer m (i - 1) : ℤ) - S.firings t (i - 1))
      - 2 * ((odometer m (i + 1) : ℤ) - S.firings t (i + 1)) := by
  have h1 := S.count_eq_of_firings ht i
  have h2 := odometer_identity m i
  omega

/-- Least-action principle: no site fires more often than the odometer
function allows. -/
theorem firings_le_odometer {t : ℕ} (ht : t ≤ S.T) (i : ℤ) :
    S.firings t i ≤ odometer m i := by
  induction t generalizing i with
  | zero => simp [S.firings_zero]
  | succ t ih =>
    have htT : t < S.T := by omega
    rw [S.firings_succ]
    by_cases hsite : S.site t = i
    · simp only [hsite, ite_true]
      by_contra hle
      push Not at hle
      have hfi : S.firings t i = odometer m i := by
        have := ih (by omega) i
        omega
      have hcount := S.count_eq_final_add (t := t) (by omega) i
      have hge := S.four_le_count_site htT
      rw [hsite] at hge
      have h1 := ih (by omega) (i - 1)
      have h2 := ih (by omega) (i + 1)
      have hfc := finalCount_le_two m i
      omega
    · simp only [hsite, ite_false]
      exact ih (by omega) i

/-- Every legal sequence has length at most the total odometer sum:
the process always terminates. -/
theorem length_le :
    S.T ≤ ∑ i ∈ Finset.Icc (-(m : ℤ)) m, odometer m i := by
  have hsite : ∀ s, s < S.T → S.site s ∈ Finset.Icc (-(m : ℤ)) m := by
    intro s hs
    by_contra hmem
    have hlt : m < (S.site s).natAbs := natAbs_gt_of_not_mem_Icc hmem
    have hle := S.firings_le_odometer (le_refl S.T) (S.site s)
    rw [odometer_eq_zero_of_le_natAbs (by omega)] at hle
    have hpos : 0 < S.firings S.T (S.site s) := by
      have h1 := S.firings_lt_of_site_eq (i := S.site s) rfl hs
      have h2 := S.firings_mono (t₁ := 0) (t₂ := s) (Nat.zero_le s) (S.site s)
      rw [S.firings_zero] at h2
      omega
    omega
  have hsum : ∑ i ∈ Finset.Icc (-(m : ℤ)) m, S.firings S.T i = S.T := by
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

/-- In a terminal configuration every site has at most two chips
(counts are even and at most three). -/
theorem count_terminal_le_two
    (hterm : ∀ i, count (S.pos S.T) i ≤ 3) (i : ℤ) :
    count (S.pos S.T) i ≤ 2 := by
  have h := S.count_eq_final_add (le_refl S.T) i
  have heven : ∃ k : ℤ, count (S.pos S.T) i = 2 * k := by
    unfold finalCount at h
    split at h
    · exact ⟨1 + 2 * ((odometer m i : ℤ) - S.firings S.T i)
        - ((odometer m (i - 1) : ℤ) - S.firings S.T (i - 1))
        - ((odometer m (i + 1) : ℤ) - S.firings S.T (i + 1)), by omega⟩
    · exact ⟨2 * ((odometer m i : ℤ) - S.firings S.T i)
        - ((odometer m (i - 1) : ℤ) - S.firings S.T (i - 1))
        - ((odometer m (i + 1) : ℤ) - S.firings S.T (i + 1)), by omega⟩
  obtain ⟨k, hk⟩ := heven
  have h3 := hterm i
  omega

/-- A terminal sequence fires each site exactly the odometer number of
times. -/
theorem firings_terminal_eq_odometer
    (hterm : ∀ i, count (S.pos S.T) i ≤ 3) (i : ℤ) :
    S.firings S.T i = odometer m i := by
  by_contra hne
  -- The deficit `g i = odometer m i - firings T i` is somewhere positive.
  set g : ℤ → ℕ := fun j => odometer m j - S.firings S.T j with hg
  have hgpos : ∃ j, 0 < g j := by
    refine ⟨i, ?_⟩
    have hle := S.firings_le_odometer (le_refl S.T) i
    unfold g
    omega
  -- Choose a site maximising the deficit, outermost among those.
  obtain ⟨i₀, hi₀mem, hi₀max⟩ :=
    Finset.exists_max_image (Finset.Icc (-(m : ℤ)) m) g
      ⟨0, by simp⟩
  have hg0 : 0 < g i₀ := by
    obtain ⟨j, hj⟩ := hgpos
    by_cases hjmem : j ∈ Finset.Icc (-(m : ℤ)) m
    · exact hj.trans_le (hi₀max j hjmem)
    · -- `g j = 0` outside the interval, contradiction.
      exfalso
      have hlt : m < j.natAbs := natAbs_gt_of_not_mem_Icc hjmem
      have : g j = 0 := by
        unfold g
        rw [odometer_eq_zero_of_le_natAbs (by omega)]
        exact Nat.zero_sub _
      omega
  -- Among maximisers choose one with largest `natAbs`.
  set A := (Finset.Icc (-(m : ℤ)) m).filter (fun j => g j = g i₀) with hA
  obtain ⟨j₀, hj₀mem, hj₀max⟩ :=
    Finset.exists_max_image A (fun j => j.natAbs)
      ⟨i₀, by simp [hA, hi₀mem]⟩
  simp only [hA, Finset.mem_filter] at hj₀mem
  obtain ⟨hj₀Icc, hj₀g⟩ := hj₀mem
  have hgj : 0 < g j₀ := by rw [hj₀g]; exact hg0
  have hjabs : j₀.natAbs < m := by
    have hpos : 0 < odometer m j₀ := by
      unfold g at hgj
      omega
    exact natAbs_lt_of_odometer_pos hpos
  have hg_le : ∀ j, g j ≤ g j₀ := by
    intro j
    by_cases hjmem : j ∈ Finset.Icc (-(m : ℤ)) m
    · rw [hj₀g]
      exact hi₀max j hjmem
    · have hlt : m < j.natAbs := natAbs_gt_of_not_mem_Icc hjmem
      have : g j = 0 := by
        unfold g
        rw [odometer_eq_zero_of_le_natAbs (by omega)]
        exact Nat.zero_sub _
      omega
  have hg_strict_out : ∀ j : ℤ, j.natAbs = j₀.natAbs + 1 →
      j ∈ Finset.Icc (-(m : ℤ)) m → g j < g j₀ := by
    intro j hjabs' hjmem
    rcases eq_or_lt_of_le (hg_le j) with h | h
    · exfalso
      have hjA : j ∈ A := by
        simp only [hA, Finset.mem_filter]
        exact ⟨hjmem, by rw [h, hj₀g]⟩
      have := hj₀max j hjA
      omega
    · exact h
  -- The count at `j₀` is at least four, contradicting terminality.
  have hcount := S.count_eq_final_add (le_refl S.T) j₀
  have hle2 := S.count_terminal_le_two hterm j₀
  have hgle1 := hg_le (j₀ - 1)
  have hgle2 := hg_le (j₀ + 1)
  -- Rewrite the equation in terms of `g`.
  have hg_eq : ∀ j, ((odometer m j : ℤ) - S.firings S.T j) = g j := by
    intro j
    unfold g
    have hle := S.firings_le_odometer (le_refl S.T) j
    rw [Nat.cast_sub hle]
  rw [hg_eq, hg_eq, hg_eq] at hcount
  rcases lt_trichotomy j₀ 0 with hj | hj | hj
  · have hstrict : g (j₀ - 1) < g j₀ := by
      apply hg_strict_out
      · have e1 : ((j₀ - 1).natAbs : ℤ) = |j₀ - 1| := Int.natCast_natAbs _
        have e2 : (j₀.natAbs : ℤ) = |j₀| := Int.natCast_natAbs _
        omega
      · simp only [Finset.mem_Icc]
        constructor <;> omega
    have hfc : finalCount m j₀ = 2 := by
      unfold finalCount
      simp [show 1 ≤ j₀.natAbs from by omega, show j₀.natAbs ≤ m from by omega]
    rw [hfc] at hcount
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
    have hfc : finalCount m 0 = 0 := by simp [finalCount]
    rw [hfc] at hcount
    omega
  · have hstrict : g (j₀ + 1) < g j₀ := by
      apply hg_strict_out
      · have e1 : ((j₀ + 1).natAbs : ℤ) = |j₀ + 1| := Int.natCast_natAbs _
        have e2 : (j₀.natAbs : ℤ) = |j₀| := Int.natCast_natAbs _
        omega
      · simp only [Finset.mem_Icc]
        constructor <;> omega
    have hfc : finalCount m j₀ = 2 := by
      unfold finalCount
      simp [show 1 ≤ j₀.natAbs from by omega, show j₀.natAbs ≤ m from by omega]
    rw [hfc] at hcount
    omega

/-- Terminal chip counts: two chips at each site `±1, …, ±m`, none
elsewhere. -/
theorem count_terminal_eq_finalCount
    (hterm : ∀ i, count (S.pos S.T) i ≤ 3) (i : ℤ) :
    count (S.pos S.T) i = finalCount m i := by
  have h := S.count_eq_final_add (le_refl S.T) i
  rw [S.firings_terminal_eq_odometer hterm i,
    S.firings_terminal_eq_odometer hterm (i - 1),
    S.firings_terminal_eq_odometer hterm (i + 1)] at h
  simpa using h

end MoveSeq

end ChipFiring
