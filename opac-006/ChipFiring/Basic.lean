module

public import Mathlib.Tactic

@[expose] public section

/-!
# OPAC-006: three-chip firing

Formalisation of the `4m - 1` chip case of Klivans–Liscio, *Confluence in
labeled chip-firing*, J. Combin. Theory Ser. A (2021), arXiv:2006.12324,
which answers OPAC-006: with `4m - 1` labelled chips at the origin, a move
chooses three chips `a < b < c` at a common site and sends `a` one step
left, keeps `b` in place, and sends `c` one step right; every legal
sequence terminates in the same weakly sorted arrangement.

## Parameterisation

We parameterise by `k : ℕ` and put `m := k + 1`, so the number of chips is
`4 * k + 3 = 4 * m - 1` (the OPAC statement's `4k + 3`).  This avoids
truncated subtraction and any `m ≥ 1` side hypotheses: every formula below
is stated with `k`, and `m = k + 1` appears in the prose.  In particular

* labels are `Fin (4 * k + 3)` (label `x.val + 1` in the paper's
  `1, …, 4m - 1` numbering);
* the final groups are `p = 0, …, 2m = 2k + 2`, group `p` ending at site
  `finalSite k p = p - m = p - (k + 1)`, so the occupied final sites are
  `-m, …, m`;
* group sizes are `1` at `p = 0, m, 2m` and `2` elsewhere: group `0` is
  `{0}`, groups `1 ≤ p ≤ k` are `{2p - 1, 2p}`, group `m = k + 1` is the
  middle chip `{2k + 1}`, groups `k + 2 ≤ p ≤ 2k + 1` are
  `{2p - 2, 2p - 1}`, and group `2m = 2k + 2` is `{4k + 2}` (values of
  `x.val`);
* a configuration is terminal when every site contains at most two chips.

A legal move sequence is recorded as data (`MoveSeq`): the configurations,
the firing site and the ordered triple of chips fired at each step.
-/

namespace ChipFiring

/-- Chips are labelled `0, …, 4k + 2` (the paper's `1, …, 4m - 1` for
`m = k + 1`). -/
abbrev Label (k : ℕ) := Fin (4 * k + 3)

/-- The group index of a chip: groups `p = 0, …, 2k + 2` have sizes
`1, 2, …, 2, 1, 2, …, 2, 1` (singletons at `p = 0, k + 1, 2k + 2`), in
label order.  Concretely, chips with `x.val ≤ 2k + 1` (up to and including
the middle chip) get `(x.val + 1) / 2`, and the remaining chips get
`(x.val + 2) / 2`. -/
def groupIndex {k : ℕ} (x : Label k) : ℕ :=
  if x.val ≤ 2 * k + 1 then (x.val + 1) / 2 else (x.val + 2) / 2

/-- The final site of group `p`: `p - m` where `m = k + 1`, so groups
`0, …, 2k + 2` end at sites `-(k + 1), …, k + 1` in order. -/
def finalSite (k p : ℕ) : ℤ := (p : ℤ) - (k + 1)

/-- A legal sequence of three-chip moves starting with all chips at `0`.
`pos t x` is the site of chip `x` after `t` moves; the `t`-th move
(`t < T`) fires chips `a t < b t < c t`, all at site `site t`, sending
`a t` to `site t - 1`, keeping `b t` at `site t`, and sending `c t` to
`site t + 1`. -/
structure MoveSeq (k : ℕ) where
  /-- Number of moves. -/
  T : ℕ
  /-- `pos t x` = site of chip `x` after `t` moves. -/
  pos : ℕ → Label k → ℤ
  /-- Site of the `t`-th move. -/
  site : ℕ → ℤ
  /-- Smallest chip fired at step `t`; it moves left. -/
  a : ℕ → Label k
  /-- Middle chip fired at step `t`; it stays. -/
  b : ℕ → Label k
  /-- Largest chip fired at step `t`; it moves right. -/
  c : ℕ → Label k
  /-- All chips start at the origin. -/
  start : ∀ x, pos 0 x = 0
  /-- Each step is a legal three-chip move. -/
  step : ∀ t, t < T →
    a t < b t ∧ b t < c t ∧
    pos t (a t) = site t ∧ pos t (b t) = site t ∧ pos t (c t) = site t ∧
    ∀ x, pos (t + 1) x =
      if x = a t then site t - 1
      else if x = c t then site t + 1
      else pos t x

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k) {t : ℕ}

/-- Number of chips at site `i` in a configuration (as an integer, for
counting equations). -/
def count (pos : Label k → ℤ) (i : ℤ) : ℤ :=
  ∑ x, if pos x = i then 1 else 0

/-- Number of firings at site `i` among the first `t` moves. -/
def firings (t : ℕ) (i : ℤ) : ℕ :=
  ∑ s ∈ Finset.range t, if S.site s = i then 1 else 0

theorem count_nonneg (pos : Label k → ℤ) (i : ℤ) : 0 ≤ count pos i := by
  unfold count
  exact Finset.sum_nonneg fun x _ => by split <;> norm_num

theorem count_eq_card (pos : Label k → ℤ) (i : ℤ) :
    count pos i = (Finset.univ.filter (fun x => pos x = i)).card := by
  unfold count
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all

theorem one_le_count_of_pos_eq {pos : Label k → ℤ} {x : Label k} {i : ℤ}
    (h : pos x = i) : 1 ≤ count pos i := by
  rw [count_eq_card]
  have : x ∈ Finset.univ.filter (fun y => pos y = i) := by simp [h]
  exact_mod_cast Finset.card_pos.mpr ⟨x, this⟩

theorem count_eq_zero_of_forall_ne {pos : Label k → ℤ} {i : ℤ}
    (h : ∀ x, pos x ≠ i) : count pos i = 0 := by
  unfold count
  exact Finset.sum_eq_zero fun x _ => by simp [h x]

theorem pos_ne_of_count_eq_zero {pos : Label k → ℤ} {i : ℤ}
    (h : count pos i = 0) (x : Label k) : pos x ≠ i := by
  intro hx
  have := one_le_count_of_pos_eq hx
  omega

/-- If at least three chips are at site `i`, there is a legal triple to
fire there. -/
theorem exists_move_of_count_ge_three {pos : Label k → ℤ} {i : ℤ}
    (h : 3 ≤ count pos i) :
    ∃ a b c : Label k, a < b ∧ b < c ∧
      pos a = i ∧ pos b = i ∧ pos c = i := by
  set s := Finset.univ.filter (fun x => pos x = i) with hs
  have hcard : 3 ≤ s.card := by
    have := h
    rw [count_eq_card] at this
    exact_mod_cast this
  let e := s.orderEmbOfFin (k := s.card) rfl
  have hmem : ∀ j : Fin s.card, pos (e j) = i := by
    intro j
    have := Finset.orderEmbOfFin_mem s rfl j
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  exact ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, e ⟨2, by omega⟩,
    e.strictMono (by simp), e.strictMono (by simp),
    hmem _, hmem _, hmem _⟩

/-- The three chips fired at step `t` are distinct. -/
theorem triple_distinct (ht : t < S.T) :
    S.a t ≠ S.b t ∧ S.a t ≠ S.c t ∧ S.b t ≠ S.c t := by
  obtain ⟨h1, h2, -⟩ := S.step t ht
  exact ⟨ne_of_lt h1, ne_of_lt (h1.trans h2), ne_of_lt h2⟩

theorem pos_succ_a (ht : t < S.T) : S.pos (t + 1) (S.a t) = S.site t - 1 := by
  obtain ⟨-, -, -, -, -, h⟩ := S.step t ht
  rw [h]; simp

/-- The middle fired chip stays at the firing site. -/
theorem pos_succ_b (ht : t < S.T) : S.pos (t + 1) (S.b t) = S.site t := by
  obtain ⟨h1, h2, -, hb, -, h⟩ := S.step t ht
  rw [h]
  simp [ne_of_gt h1, ne_of_lt h2, hb]

theorem pos_succ_c (ht : t < S.T) : S.pos (t + 1) (S.c t) = S.site t + 1 := by
  obtain ⟨h1, h2, -, -, -, h⟩ := S.step t ht
  rw [h]
  simp [ne_of_gt (h1.trans h2)]

/-- A chip that is neither the left-moving nor the right-moving fired chip
does not move (this includes the middle fired chip `b t`). -/
theorem pos_succ_of_not_mem (ht : t < S.T) {x : Label k}
    (hx : x ≠ S.a t ∧ x ≠ S.c t) :
    S.pos (t + 1) x = S.pos t x := by
  obtain ⟨-, -, -, -, -, h⟩ := S.step t ht
  rw [h]
  simp [hx.1, hx.2]

/-- A chip that moves right at step `t` is the largest fired chip, and the
two smaller fired chips are smaller labels at the same site. -/
theorem exists_smaller_of_pos_succ_eq_add_one (ht : t < S.T) {x : Label k}
    (h : S.pos (t + 1) x = S.pos t x + 1) :
    S.pos t x = S.site t ∧
    ∃ y z, y < x ∧ z < x ∧ y ≠ z ∧ S.pos t y = S.site t ∧ S.pos t z = S.site t := by
  obtain ⟨h1, h2, ha, hb, hc, hstep⟩ := S.step t ht
  by_cases hx : x = S.a t
  · subst hx
    rw [S.pos_succ_a ht, ha] at h; omega
  by_cases hx2 : x = S.c t
  · subst hx2
    exact ⟨hc, S.a t, S.b t, h1.trans h2, h2, ne_of_lt h1, ha, hb⟩
  · have : S.pos (t + 1) x = S.pos t x := by
      rw [hstep]; simp [hx, hx2]
    omega

/-- A chip that moves left at step `t` is the smallest fired chip, and the
two larger fired chips are larger labels at the same site. -/
theorem exists_larger_of_pos_succ_eq_sub_one (ht : t < S.T) {x : Label k}
    (h : S.pos (t + 1) x = S.pos t x - 1) :
    S.pos t x = S.site t ∧
    ∃ y z, x < y ∧ x < z ∧ y ≠ z ∧ S.pos t y = S.site t ∧ S.pos t z = S.site t := by
  obtain ⟨h1, h2, ha, hb, hc, hstep⟩ := S.step t ht
  by_cases hx : x = S.c t
  · subst hx
    rw [S.pos_succ_c ht, hc] at h; omega
  by_cases hx2 : x = S.a t
  · subst hx2
    exact ⟨ha, S.b t, S.c t, h1, h1.trans h2, ne_of_lt h2, hb, hc⟩
  · have : S.pos (t + 1) x = S.pos t x := by
      rw [hstep]; simp [hx, hx2]
    omega

/-- At each step a chip stays, or moves one step left or right. -/
theorem pos_succ_cases (ht : t < S.T) (x : Label k) :
    S.pos (t + 1) x = S.pos t x ∨
    S.pos (t + 1) x = S.pos t x - 1 ∨
    S.pos (t + 1) x = S.pos t x + 1 := by
  obtain ⟨-, -, ha, -, hc, hstep⟩ := S.step t ht
  rw [hstep]
  by_cases hx : x = S.a t
  · subst hx; simp [ha]
  by_cases hx2 : x = S.c t
  · subst hx2; simp [hx, hc]
  · simp [hx, hx2]

/-- The firing site contains at least three chips before the move. -/
theorem three_le_count_site (ht : t < S.T) :
    3 ≤ count (S.pos t) (S.site t) := by
  obtain ⟨h1, h2, ha, hb, hc, -⟩ := S.step t ht
  rw [count_eq_card]
  have hsub : ({S.a t, S.b t, S.c t} : Finset (Label k)) ⊆
      Finset.univ.filter (fun x => S.pos t x = S.site t) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({S.a t, S.b t, S.c t} : Finset (Label k)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [ne_of_lt h2]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
  have := Finset.card_le_card hsub
  rw [hcard] at this
  exact_mod_cast this

/-- How the chip count at a site changes in one move: the firing site
loses two chips (the middle chip stays), each neighbour gains one. -/
theorem count_succ (ht : t < S.T) (i : ℤ) :
    count (S.pos (t + 1)) i = count (S.pos t) i
      + (if i = S.site t - 1 then 1 else 0)
      + (if i = S.site t + 1 then 1 else 0)
      - (if i = S.site t then 2 else 0) := by
  obtain ⟨h1, h2, ha, hb, hc, hstep⟩ := S.step t ht
  have hdiff : ∀ x : Label k,
      (if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
      (if S.pos t x = i then (1 : ℤ) else 0) =
      if x ∈ ({S.a t, S.b t, S.c t} : Finset (Label k)) then
        (if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
        (if S.pos t x = i then (1 : ℤ) else 0)
      else 0 := by
    intro x
    by_cases hx : x ∈ ({S.a t, S.b t, S.c t} : Finset (Label k))
    · simp [hx]
    · simp only [hx, ite_false]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [S.pos_succ_of_not_mem ht ⟨hx.1, hx.2.2⟩]
      simp
  have hsum : count (S.pos (t + 1)) i - count (S.pos t) i =
      ∑ x ∈ ({S.a t, S.b t, S.c t} : Finset (Label k)),
        ((if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
         (if S.pos t x = i then (1 : ℤ) else 0)) := by
    unfold count
    rw [← Finset.sum_sub_distrib]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      simp [hdiff x, hx]
  have htriple : ∑ x ∈ ({S.a t, S.b t, S.c t} : Finset (Label k)),
        ((if S.pos (t + 1) x = i then (1 : ℤ) else 0) -
         (if S.pos t x = i then (1 : ℤ) else 0)) =
      (if i = S.site t - 1 then 1 else 0)
      + (if i = S.site t + 1 then 1 else 0)
      - (if i = S.site t then 2 else 0) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [S.pos_succ_a ht, S.pos_succ_b ht, S.pos_succ_c ht, ha, hb, hc]
      by_cases hL : i = S.site t - 1 <;> by_cases hR : i = S.site t + 1 <;>
        by_cases hC : i = S.site t <;>
        simp [hL, hR, hC, eq_comm] <;> omega
    · simp [ne_of_lt h2]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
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
