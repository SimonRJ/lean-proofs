module

public import Mathlib.Tactic

@[expose] public section

/-!
# OPAC-007: four-chip firing

Formalisation of Klivans–Liscio, *Confluence in labeled chip-firing*,
J. Combin. Theory Ser. A (2021), arXiv:2006.12324, Theorem 3.2 (the
`r = 2` case of multiple edges), which answers OPAC-007: with `4m` labelled
chips at the origin, a move chooses four chips at a common site and sends
the two smaller labels one step left and the two larger labels one step
right; every legal sequence terminates in the same weakly sorted
arrangement (two chips at each site `±1, …, ±m`, in label order).

See `README.md` for statement-fidelity notes.  Labels are `Fin (4 * m)`
(label `x.val + 1` in the paper's `1, …, 4m` numbering).  A legal move
sequence is recorded as data (`MoveSeq`): the configurations, the firing
site and the ordered quadruple of chips fired at each step.
-/

namespace ChipFiring

/-- Chips are labelled `0, …, 4m - 1` (the paper's `1, …, 4m`). -/
abbrev Label (m : ℕ) := Fin (4 * m)

/-- The pair index of a chip: chips `2p, 2p + 1` form pair `p`. -/
def pairIndex {m : ℕ} (x : Label m) : ℕ := x.val / 2

/-- The final site of pair `p`: pairs `0, …, m - 1` end at `-m, …, -1` and
pairs `m, …, 2m - 1` end at `1, …, m`. -/
def finalSite (m p : ℕ) : ℤ := if p < m then (p : ℤ) - m else (p : ℤ) - m + 1

/-- A legal sequence of four-chip moves starting with all chips at `0`.
`pos t x` is the site of chip `x` after `t` moves; the `t`-th move
(`t < T`) fires chips `a t < b t < c t < d t`, all at site `site t`,
sending `a t, b t` to `site t - 1` and `c t, d t` to `site t + 1`. -/
structure MoveSeq (m : ℕ) where
  /-- Number of moves. -/
  T : ℕ
  /-- `pos t x` = site of chip `x` after `t` moves. -/
  pos : ℕ → Label m → ℤ
  /-- Site of the `t`-th move. -/
  site : ℕ → ℤ
  /-- Smallest chip fired at step `t`. -/
  a : ℕ → Label m
  /-- Second chip fired at step `t`. -/
  b : ℕ → Label m
  /-- Third chip fired at step `t`. -/
  c : ℕ → Label m
  /-- Largest chip fired at step `t`. -/
  d : ℕ → Label m
  /-- All chips start at the origin. -/
  start : ∀ x, pos 0 x = 0
  /-- Each step is a legal four-chip move. -/
  step : ∀ t, t < T →
    a t < b t ∧ b t < c t ∧ c t < d t ∧
    pos t (a t) = site t ∧ pos t (b t) = site t ∧
    pos t (c t) = site t ∧ pos t (d t) = site t ∧
    ∀ x, pos (t + 1) x =
      if x = a t ∨ x = b t then site t - 1
      else if x = c t ∨ x = d t then site t + 1
      else pos t x

namespace MoveSeq

variable {m : ℕ} (S : MoveSeq m) {t : ℕ}

/-- Number of chips at site `i` in a configuration (as an integer, for
counting equations). -/
def count (pos : Label m → ℤ) (i : ℤ) : ℤ :=
  ∑ x, if pos x = i then 1 else 0

/-- Number of firings at site `i` among the first `t` moves. -/
def firings (t : ℕ) (i : ℤ) : ℕ :=
  ∑ s ∈ Finset.range t, if S.site s = i then 1 else 0

theorem count_nonneg (pos : Label m → ℤ) (i : ℤ) : 0 ≤ count pos i := by
  unfold count
  exact Finset.sum_nonneg fun x _ => by split <;> norm_num

theorem count_eq_card (pos : Label m → ℤ) (i : ℤ) :
    count pos i = (Finset.univ.filter (fun x => pos x = i)).card := by
  unfold count
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all

theorem one_le_count_of_pos_eq {pos : Label m → ℤ} {x : Label m} {i : ℤ}
    (h : pos x = i) : 1 ≤ count pos i := by
  rw [count_eq_card]
  have : x ∈ Finset.univ.filter (fun y => pos y = i) := by simp [h]
  exact_mod_cast Finset.card_pos.mpr ⟨x, this⟩

theorem count_eq_zero_of_forall_ne {pos : Label m → ℤ} {i : ℤ}
    (h : ∀ x, pos x ≠ i) : count pos i = 0 := by
  unfold count
  exact Finset.sum_eq_zero fun x _ => by simp [h x]

theorem pos_ne_of_count_eq_zero {pos : Label m → ℤ} {i : ℤ}
    (h : count pos i = 0) (x : Label m) : pos x ≠ i := by
  intro hx
  have := one_le_count_of_pos_eq hx
  omega

/-- The four chips fired at step `t` are distinct. -/
theorem quad_distinct (ht : t < S.T) :
    S.a t ≠ S.b t ∧ S.a t ≠ S.c t ∧ S.a t ≠ S.d t ∧
    S.b t ≠ S.c t ∧ S.b t ≠ S.d t ∧ S.c t ≠ S.d t := by
  obtain ⟨h1, h2, h3, -⟩ := S.step t ht
  exact ⟨ne_of_lt h1, ne_of_lt (h1.trans h2), ne_of_lt (h1.trans (h2.trans h3)),
    ne_of_lt h2, ne_of_lt (h2.trans h3), ne_of_lt h3⟩

theorem pos_succ_a (ht : t < S.T) : S.pos (t + 1) (S.a t) = S.site t - 1 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := S.step t ht
  rw [h]; simp

theorem pos_succ_b (ht : t < S.T) : S.pos (t + 1) (S.b t) = S.site t - 1 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := S.step t ht
  rw [h]; simp

theorem pos_succ_c (ht : t < S.T) : S.pos (t + 1) (S.c t) = S.site t + 1 := by
  obtain ⟨h1, h2, -, -, -, -, -, h⟩ := S.step t ht
  rw [h]
  simp [ne_of_gt (h1.trans h2), ne_of_gt h2]

theorem pos_succ_d (ht : t < S.T) : S.pos (t + 1) (S.d t) = S.site t + 1 := by
  obtain ⟨h1, h2, h3, -, -, -, -, h⟩ := S.step t ht
  rw [h]
  simp [ne_of_gt (h1.trans (h2.trans h3)), ne_of_gt (h2.trans h3)]

theorem pos_succ_of_not_mem (ht : t < S.T) {x : Label m}
    (hx : x ≠ S.a t ∧ x ≠ S.b t ∧ x ≠ S.c t ∧ x ≠ S.d t) :
    S.pos (t + 1) x = S.pos t x := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := S.step t ht
  rw [h]
  simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- A chip that moves right at step `t` is one of the two larger fired
chips, and the two smaller fired chips are smaller labels at the same site. -/
theorem exists_smaller_of_pos_succ_eq_add_one (ht : t < S.T) {x : Label m}
    (h : S.pos (t + 1) x = S.pos t x + 1) :
    S.pos t x = S.site t ∧
    ∃ y z, y < x ∧ z < x ∧ y ≠ z ∧ S.pos t y = S.site t ∧ S.pos t z = S.site t := by
  obtain ⟨h1, h2, h3, ha, hb, hc, hd, hstep⟩ := S.step t ht
  by_cases hx : x = S.a t ∨ x = S.b t
  · rcases hx with rfl | rfl
    · rw [S.pos_succ_a ht, ha] at h; omega
    · rw [S.pos_succ_b ht, hb] at h; omega
  by_cases hx2 : x = S.c t ∨ x = S.d t
  · rcases hx2 with rfl | rfl
    · exact ⟨hc, S.a t, S.b t, h1.trans h2, h2, ne_of_lt h1, ha, hb⟩
    · exact ⟨hd, S.a t, S.b t, h1.trans (h2.trans h3), h2.trans h3,
        ne_of_lt h1, ha, hb⟩
  · have : S.pos (t + 1) x = S.pos t x := by
      rw [hstep]; simp [hx, hx2]
    omega

/-- A chip that moves left at step `t` is one of the two smaller fired
chips, and the two larger fired chips are larger labels at the same site. -/
theorem exists_larger_of_pos_succ_eq_sub_one (ht : t < S.T) {x : Label m}
    (h : S.pos (t + 1) x = S.pos t x - 1) :
    S.pos t x = S.site t ∧
    ∃ y z, x < y ∧ x < z ∧ y ≠ z ∧ S.pos t y = S.site t ∧ S.pos t z = S.site t := by
  obtain ⟨h1, h2, h3, ha, hb, hc, hd, hstep⟩ := S.step t ht
  by_cases hx : x = S.c t ∨ x = S.d t
  · rcases hx with rfl | rfl
    · rw [S.pos_succ_c ht, hc] at h; omega
    · rw [S.pos_succ_d ht, hd] at h; omega
  by_cases hx2 : x = S.a t ∨ x = S.b t
  · rcases hx2 with rfl | rfl
    · exact ⟨ha, S.c t, S.d t, h1.trans h2, h1.trans (h2.trans h3),
        ne_of_lt h3, hc, hd⟩
    · exact ⟨hb, S.c t, S.d t, h2, h2.trans h3, ne_of_lt h3, hc, hd⟩
  · have : S.pos (t + 1) x = S.pos t x := by
      rw [hstep]; simp [hx, hx2]
    omega

/-- At each step a chip stays, or moves one step left or right. -/
theorem pos_succ_cases (ht : t < S.T) (x : Label m) :
    S.pos (t + 1) x = S.pos t x ∨
    S.pos (t + 1) x = S.pos t x - 1 ∨
    S.pos (t + 1) x = S.pos t x + 1 := by
  obtain ⟨-, -, -, ha, hb, hc, hd, hstep⟩ := S.step t ht
  rw [hstep]
  by_cases hx : x = S.a t ∨ x = S.b t
  · rcases hx with rfl | rfl
    · simp [ha]
    · simp [hb]
  by_cases hx2 : x = S.c t ∨ x = S.d t
  · rcases hx2 with rfl | rfl
    · simp [hx, hc]
    · simp [hx, hd]
  · simp [hx, hx2]

/-- The firing site contains at least four chips before the move. -/
theorem four_le_count_site (ht : t < S.T) :
    4 ≤ count (S.pos t) (S.site t) := by
  obtain ⟨h1, h2, h3, ha, hb, hc, hd, -⟩ := S.step t ht
  rw [count_eq_card]
  have hsub : ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m)) ⊆
      Finset.univ.filter (fun x => S.pos t x = S.site t) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt h3]
    · simp [ne_of_lt h2, ne_of_lt (h2.trans h3)]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2), ne_of_lt (h1.trans (h2.trans h3))]
  have := Finset.card_le_card hsub
  rw [hcard] at this
  exact_mod_cast this

/-- How the chip count at a site changes in one move. -/
theorem count_succ (ht : t < S.T) (i : ℤ) :
    count (S.pos (t + 1)) i = count (S.pos t) i
      + (if i = S.site t - 1 then 2 else 0)
      + (if i = S.site t + 1 then 2 else 0)
      - (if i = S.site t then 4 else 0) := by
  obtain ⟨h1, h2, h3, ha, hb, hc, hd, hstep⟩ := S.step t ht
  have hdiff : ∀ x : Label m,
      (if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
      (if S.pos t x = i then (1 : ℤ) else 0) =
      if x ∈ ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m)) then
        (if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
        (if S.pos t x = i then (1 : ℤ) else 0)
      else 0 := by
    intro x
    by_cases hx : x ∈ ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m))
    · simp [hx]
    · simp only [hx, ite_false]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [S.pos_succ_of_not_mem ht ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩]
      simp
  have hsum : count (S.pos (t + 1)) i - count (S.pos t) i =
      ∑ x ∈ ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m)),
        ((if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
         (if S.pos t x = i then (1 : ℤ) else 0)) := by
    unfold count
    rw [← Finset.sum_sub_distrib]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      simp [hdiff x, hx]
  have hquad : ∑ x ∈ ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m)),
        ((if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
         (if S.pos t x = i then (1 : ℤ) else 0)) =
      (if i = S.site t - 1 then 2 else 0)
      + (if i = S.site t + 1 then 2 else 0)
      - (if i = S.site t then 4 else 0) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · rw [S.pos_succ_a ht, S.pos_succ_b ht, S.pos_succ_c ht, S.pos_succ_d ht,
        ha, hb, hc, hd]
      by_cases hL : i = S.site t - 1 <;> by_cases hR : i = S.site t + 1 <;>
        by_cases hC : i = S.site t <;>
        simp [hL, hR, hC, eq_comm] <;> omega
    · simp [ne_of_lt h3]
    · simp [ne_of_lt h2, ne_of_lt (h2.trans h3)]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2), ne_of_lt (h1.trans (h2.trans h3))]
  omega

theorem firings_zero (i : ℤ) : S.firings 0 i = 0 := by
  simp [firings]

theorem firings_succ (t : ℕ) (i : ℤ) :
    S.firings (t + 1) i = S.firings t i + (if S.site t = i then 1 else 0) := by
  unfold firings
  rw [Finset.sum_range_succ]

theorem firings_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : ℤ) :
    S.firings t₁ i ≤ S.firings t₂ i := by
  unfold firings
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro s _ _
    split <;> norm_num

theorem firings_lt_of_site_eq {t₁ t₂ : ℕ} {i : ℤ}
    (h : S.site t₁ = i) (hlt : t₁ < t₂) :
    S.firings t₁ i < S.firings t₂ i := by
  have h1 : S.firings (t₁ + 1) i = S.firings t₁ i + 1 := by
    rw [S.firings_succ]; simp [h]
  have h2 := S.firings_mono (t₁ := t₁ + 1) (t₂ := t₂) hlt i
  omega

theorem lt_of_firings_lt {t₁ t₂ : ℕ} {i : ℤ}
    (h : S.firings t₁ i < S.firings t₂ i) : t₁ < t₂ := by
  by_contra hle
  push Not at hle
  exact absurd (S.firings_mono hle i) (not_le.mpr h)

end MoveSeq

end ChipFiring
