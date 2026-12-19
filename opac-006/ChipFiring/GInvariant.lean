module

public import ChipFiring.BaseLemma

@[expose] public section

/-!
# OPAC-006: the `G` invariant for `σ ≤ 0`, conditional on the `σ = 0`,
`a ∉ S` case

This file formalises the assembly of design-7 §2–§3 with design-10 §7
and design-11 §3–§4.  In the design notes `m ≥ 1`, there are `4m - 1`
chips, `τ(x, y)` (`0 ≤ x, y < m`) is the diamond move at site
`σ = x - y`, `j = m - max(x, y)` is its index among diamond moves at
`σ`, and for `1 ≤ P ≤ min(m, σ + m)`, `S_P` is the set of chips in
groups `< P` (the smallest `2P - 1` chips).  The invariant is

  `G(σ, P, j)`: just after the `j`-th diamond move at `σ`,
  `#{S_P : pos < σ} ≥ min(j + P - 1, 2P - 1)`   (cap included).

Here the Lean parameter is `k` with `m = k + 1` (see `Basic.lean`), and
we restrict to `σ ≤ 0`, i.e. `x ≤ y`, so `j = k + 1 - y` and the
hypothesis `P ≤ σ + m` is `P + y ≤ x + k + 1` (which also gives
`P ≤ k + 1 = m`).  The invariant at the node `(x, y)` is `GAt` below.

## Proof structure (descending induction on `x + y`)

All `P` simultaneously, larger `x + y` first.  Write `t = τ(x, y)`,
`a = S.a t`, `L` for `#{S_P : pos < σ}`.

* `a ∈ S_P`, `j = 1` (i.e. `y = k`): the Base Lemma
  (`baseLemma_card_groupIndex_lt_ge`) gives `L ≥ P - 1` just before
  `t`; `a` crosses `σ → σ - 1`, so `L ≥ P = min(P, 2P - 1)` after.
* `a ∈ S_P`, `j > 1` (i.e. `y < k`): design-7 §2.2.  Between the
  previous diamond move `τ(x + 1, y + 1)` at `σ` and `t`, the only
  firing at `σ - 1` is the west node `τ(x, y + 1)` and there is no
  firing at `σ`.  If the west `c`-chip is not in `S_P`, `L` does not
  decrease and `G(x + 1, y + 1, P)` (index `j - 1`) plus the crossing
  of `a` gives the bound, cap included.  If it is in `S_P`, the whole
  west triple is in `S_P` (so `P ≥ 2`: three chips cannot lie in
  group `0`), and `G(x, y + 1, P - 1)` (index `j - 1`) counts
  `S_{P-1}`-chips left of `σ - 1` after the west move; the west
  `b`-chip stays at `σ - 1`, is in `S_P`, and is not counted there,
  giving one more; `a` crossing at `t` gives another.
* `a ∉ S_P`, `σ < 0` (i.e. `x < y`): then no `S_P`-chip is at `σ`
  before `t` (the triple is all chips at `σ`, and `b, c` have larger
  groups than `a`), so `L = #{S_P : pos < σ + 1}` before `t`, unchanged
  by `t`.  The east predecessor `τ(x + 1, y)` at `σ + 1` has the same
  index `j`, and no firing at `σ` or `σ + 1` occurs between it and
  `t`, so `G(x + 1, y, P)` gives the bound.
* `a ∉ S_P`, `σ = 0` (i.e. `x = y`): this is the single remaining
  hypothesis `SigmaZeroHypothesis`: with `e = #{S_P : pos = 0} = 0`
  before `τ(m - j, m - j)`, `R = #{S_P : pos > 0} ≤ max(P - j, 0)`
  (written with truncated subtraction as `R ≤ P - j`).  Then
  `L = (2P - 1) - R ≥ min(j + P - 1, 2P - 1)`, unchanged by `t`.
  This is design-10 §7's named hypothesis (equivalently the tail
  bound there); design-11 §3–§4 shows the neighbouring predecessor
  bounds are each exactly one chip short, so it is not derivable
  from the other cases.  `P = 1` and the cap `j > P` are included in
  the arithmetic of every case.

The no-firing-between facts come from pinning the remaining firing
counts at `σ - 1, σ, σ + 1` at time `τ(x, y)` (`x ≤ y`): they are
`x, x + 1`, and `x + 1` if `x < y` else `x`.  This is the count
equation at `σ` (exactly three chips, `diamond_grid`) together with
the lower bounds on remaining neighbour firings from the future
diamond nodes `(x - 1, y)` and `(x, y - 1)` — the same argument as
`grid_arith` in `Grid.lean`, specialised to `x ≤ y`.

## Final left bound

Applying `G` at `τ(0, k + 1 - P)` (`σ = P - m`, `j = P`) shows all of
`S_P` is strictly left of `P - m` just after that move, and no firing
at `σ - 1` or `σ` occurs afterwards, so it stays there:
`groupIndex_lt_pos_terminal_lt_of_sigmaZeroHypothesis`.  In the form
`Main.lean`'s `opac006_of_bounds` consumes as `hleft` this is
`pos_terminal_le_finalSite_of_sigmaZeroHypothesis`:
`groupIndex x ≤ k → S.pos S.T x ≤ finalSite k (groupIndex x)`.
(`Main.lean`/`Bounds.lean` are deliberately not imported, so that
`lake env lean ChipFiring/GInvariant.lean` needs only the existing
`BaseLemma` oleans; the signatures match theirs exactly.)
-/

namespace ChipFiring

variable {k : ℕ}

/-! ## Counts of small chips left of / at / right of a site -/

/-- `leftCard P pos σ = #{x : groupIndex x < P ∧ pos x < σ}`: the
quantity `L` of the design notes. -/
def leftCard {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (σ : ℤ) : ℕ :=
  (Finset.univ.filter (fun x : Label k =>
    groupIndex x < P ∧ pos x < σ)).card

/-- `rightCard P pos σ = #{x : groupIndex x < P ∧ σ < pos x}`: the
quantity `R` of the design notes. -/
def rightCard {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (σ : ℤ) : ℕ :=
  (Finset.univ.filter (fun x : Label k =>
    groupIndex x < P ∧ σ < pos x)).card

/-- Integer version of `leftCard`, convenient for change formulas. -/
def groupLeftCount {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (σ : ℤ) : ℤ :=
  ∑ x, if groupIndex x < P ∧ pos x < σ then 1 else 0

/-- `groupAtCount P pos σ = #{x : groupIndex x < P ∧ pos x = σ}` as an
integer: the quantity `e` of the design notes. -/
def groupAtCount {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (σ : ℤ) : ℤ :=
  ∑ x, if groupIndex x < P ∧ pos x = σ then 1 else 0

/-- Integer version of `rightCard`. -/
def groupRightCount {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (σ : ℤ) : ℤ :=
  ∑ x, if groupIndex x < P ∧ σ < pos x then 1 else 0

theorem groupLeftCount_eq_leftCard {P : ℕ} (pos : Label k → ℤ) (σ : ℤ) :
    groupLeftCount P pos σ = (leftCard P pos σ : ℤ) := by
  unfold groupLeftCount leftCard
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all

theorem groupRightCount_eq_rightCard {P : ℕ} (pos : Label k → ℤ) (σ : ℤ) :
    groupRightCount P pos σ = (rightCard P pos σ : ℤ) := by
  unfold groupRightCount rightCard
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all

theorem groupLeftCount_nonneg {P : ℕ} (pos : Label k → ℤ) (σ : ℤ) :
    0 ≤ groupLeftCount P pos σ := by
  unfold groupLeftCount
  exact Finset.sum_nonneg fun x _ => by split <;> norm_num

theorem groupAtCount_nonneg {P : ℕ} (pos : Label k → ℤ) (σ : ℤ) :
    0 ≤ groupAtCount P pos σ := by
  unfold groupAtCount
  exact Finset.sum_nonneg fun x _ => by split <;> norm_num

theorem groupRightCount_nonneg {P : ℕ} (pos : Label k → ℤ) (σ : ℤ) :
    0 ≤ groupRightCount P pos σ := by
  unfold groupRightCount
  exact Finset.sum_nonneg fun x _ => by split <;> norm_num

/-- The group index is monotone in the label (cf. `groupIndex_mono` in
`Main.lean`, reproved here to avoid the import). -/
theorem groupIndex_mono' {x y : Label k} (h : x ≤ y) :
    groupIndex x ≤ groupIndex y := by
  have h' : x.val ≤ y.val := h
  unfold groupIndex
  split_ifs <;> omega

/-- `#{x : groupIndex x < P} = 2P - 1` for `P ≤ k + 1` (truncated, so
`0` at `P = 0`): the chips of groups `< P` are the smallest `2P - 1`
labels.  Cf. `card_filter_groupIndex_lt` in `Main.lean`. -/
theorem card_filter_groupIndex_lt' {P : ℕ} (hP : P ≤ k + 1) :
    (Finset.univ.filter (fun y : Label k => groupIndex y < P)).card
      = 2 * P - 1 := by
  have hbij : (Finset.univ.filter (fun y : Label k => groupIndex y < P)).card
      = (Finset.range (2 * P - 1)).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_range]
      exact (groupIndex_lt_iff_val_lt hP y).mp hy
    · intro y₁ _ y₂ _ h
      exact Fin.ext h
    · intro v hv
      simp only [Finset.mem_range] at hv
      have hvk : v < 4 * k + 3 := by omega
      exact ⟨⟨v, hvk⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (groupIndex_lt_iff_val_lt hP ⟨v, hvk⟩).mpr hv, rfl⟩
  rw [hbij, Finset.card_range]

/-- Partition of `S_P` by position relative to `σ`:
`L + e + R = 2P - 1` for `P ≤ k + 1`. -/
theorem groupLeft_add_at_add_right {P : ℕ} (hP : P ≤ k + 1)
    (pos : Label k → ℤ) (σ : ℤ) :
    groupLeftCount P pos σ + groupAtCount P pos σ
        + groupRightCount P pos σ
      = ((2 * P - 1 : ℕ) : ℤ) := by
  have hcard : ((Finset.univ.filter
        (fun y : Label k => groupIndex y < P)).card : ℤ)
      = ((2 * P - 1 : ℕ) : ℤ) := by
    rw [card_filter_groupIndex_lt' hP]
  rw [Finset.card_filter] at hcard
  push_cast at hcard
  unfold groupLeftCount groupAtCount groupRightCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hcard]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> omega

/-- `#{S_P : pos < σ + 1} = #{S_P : pos < σ} + #{S_P : pos = σ}`. -/
theorem groupLeftCount_add_one {P : ℕ} (pos : Label k → ℤ) (σ : ℤ) :
    groupLeftCount P pos (σ + 1)
      = groupLeftCount P pos σ + groupAtCount P pos σ := by
  unfold groupLeftCount groupAtCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> omega

/-- One-step change of `L`: a firing at `σ` whose `a`-chip is in `S_P`
increases `L` by one; a firing at `σ - 1` whose `c`-chip is in `S_P`
decreases it by one; no other firing changes it. -/
theorem MoveSeq.groupLeftCount_succ (S : MoveSeq k) {t : ℕ} (ht : t < S.T)
    (P : ℕ) (σ : ℤ) :
    groupLeftCount P (S.pos (t + 1)) σ
      = groupLeftCount P (S.pos t) σ
        + (if S.site t = σ ∧ groupIndex (S.a t) < P then 1 else 0)
        - (if S.site t = σ - 1 ∧ groupIndex (S.c t) < P then 1 else 0) := by
  obtain ⟨h1, h2, ha, _hb, hc, _hstep⟩ := S.step t ht
  have hdiff : ∀ x : Label k,
      (if groupIndex x < P ∧ S.pos (t + 1) x < σ then (1 : ℤ) else 0)
        - (if groupIndex x < P ∧ S.pos t x < σ then (1 : ℤ) else 0)
      = if x ∈ ({S.a t, S.c t} : Finset (Label k)) then
          (if groupIndex x < P ∧ S.pos (t + 1) x < σ then (1 : ℤ) else 0)
            - (if groupIndex x < P ∧ S.pos t x < σ then (1 : ℤ) else 0)
        else 0 := by
    intro x
    by_cases hx : x ∈ ({S.a t, S.c t} : Finset (Label k))
    · simp [hx]
    · simp only [hx, ite_false]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [S.pos_succ_of_not_mem ht hx]
      simp
  have hsum : groupLeftCount P (S.pos (t + 1)) σ
        - groupLeftCount P (S.pos t) σ
      = ∑ x ∈ ({S.a t, S.c t} : Finset (Label k)),
          ((if groupIndex x < P ∧ S.pos (t + 1) x < σ then (1 : ℤ) else 0)
            - (if groupIndex x < P ∧ S.pos t x < σ then (1 : ℤ) else 0)) := by
    unfold groupLeftCount
    rw [← Finset.sum_sub_distrib]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      simp [hdiff x, hx]
  have hpair : ∑ x ∈ ({S.a t, S.c t} : Finset (Label k)),
        ((if groupIndex x < P ∧ S.pos (t + 1) x < σ then (1 : ℤ) else 0)
          - (if groupIndex x < P ∧ S.pos t x < σ then (1 : ℤ) else 0))
      = ((if groupIndex (S.a t) < P ∧ S.pos (t + 1) (S.a t) < σ
            then (1 : ℤ) else 0)
          - (if groupIndex (S.a t) < P ∧ S.pos t (S.a t) < σ
              then (1 : ℤ) else 0))
        + ((if groupIndex (S.c t) < P ∧ S.pos (t + 1) (S.c t) < σ
              then (1 : ℤ) else 0)
            - (if groupIndex (S.c t) < P ∧ S.pos t (S.c t) < σ
                then (1 : ℤ) else 0)) :=
    Finset.sum_pair (ne_of_lt (h1.trans h2))
  have hda : (if groupIndex (S.a t) < P ∧ S.pos (t + 1) (S.a t) < σ
        then (1 : ℤ) else 0)
      - (if groupIndex (S.a t) < P ∧ S.pos t (S.a t) < σ
          then (1 : ℤ) else 0)
      = if S.site t = σ ∧ groupIndex (S.a t) < P then 1 else 0 := by
    rw [S.pos_succ_a ht, ha]
    split_ifs <;> omega
  have hdc : (if groupIndex (S.c t) < P ∧ S.pos (t + 1) (S.c t) < σ
        then (1 : ℤ) else 0)
      - (if groupIndex (S.c t) < P ∧ S.pos t (S.c t) < σ
          then (1 : ℤ) else 0)
      = -(if S.site t = σ - 1 ∧ groupIndex (S.c t) < P then 1 else 0) := by
    rw [S.pos_succ_c ht, hc]
    split_ifs <;> omega
  omega

/-- `L` is unchanged over an interval in which no step crosses the cut
`σ - 1 | σ` with a small chip: no firing at `σ` with `a`-chip in
`S_P`, and no firing at `σ - 1` with `c`-chip in `S_P`. -/
theorem MoveSeq.groupLeftCount_eq_of_no_cross (S : MoveSeq k)
    {P : ℕ} {σ : ℤ} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (hT : t₂ ≤ S.T)
    (hno : ∀ s, t₁ ≤ s → s < t₂ →
      ¬ (S.site s = σ ∧ groupIndex (S.a s) < P)
        ∧ ¬ (S.site s = σ - 1 ∧ groupIndex (S.c s) < P)) :
    groupLeftCount P (S.pos t₂) σ = groupLeftCount P (S.pos t₁) σ := by
  induction h with
  | refl => rfl
  | @step t₂ h ih =>
    have ht₂ : t₂ < S.T := by omega
    have ih' := ih (by omega) (fun s hs₁ hs₂ => hno s hs₁ (by omega))
    rw [S.groupLeftCount_succ ht₂ P σ, ih']
    obtain ⟨h1, h2⟩ := hno t₂ h (by omega)
    simp [h1, h2]

/-- The `b`-chip bonus in the decrease case: if `z ∈ S_P` sits at
`σ - 1`, then `#{S_P : pos < σ} ≥ #{S_{P-1} : pos < σ - 1} + 1`,
since `z` is counted on the left but not on the right, and every chip
counted on the right is counted on the left. -/
theorem groupLeftCount_ge_succ_of_mem {P : ℕ} {pos : Label k → ℤ}
    {σ : ℤ} {z : Label k} (hzP : groupIndex z < P) (hz : pos z = σ - 1) :
    groupLeftCount (P - 1) pos (σ - 1) + 1 ≤ groupLeftCount P pos σ := by
  unfold groupLeftCount
  have hlt : (∑ x, if groupIndex x < P - 1 ∧ pos x < σ - 1
        then (1 : ℤ) else 0)
      < ∑ x, if groupIndex x < P ∧ pos x < σ then (1 : ℤ) else 0 := by
    apply Finset.sum_lt_sum
    · intro x _
      split_ifs <;> omega
    · exact ⟨z, Finset.mem_univ z, by
        rw [hz]
        split_ifs <;> omega⟩
  omega

/-! ## Firing counts and no-firing-between lemmas -/

/-- A firing at site `i` in `[t₁, t₂)` raises the firing count at `i`
by at least one over the interval. -/
theorem MoveSeq.firings_add_one_le_of_site_mem (S : MoveSeq k)
    {t₁ t₂ s : ℕ} {i : ℤ} (h₁ : t₁ ≤ s) (h₂ : s < t₂)
    (hsite : S.site s = i) :
    S.firings t₁ i + 1 ≤ S.firings t₂ i := by
  have hsucc : S.firings (s + 1) i = S.firings s i + 1 := by
    rw [S.firings_succ]; simp [hsite]
  have hm1 := S.firings_mono h₁ i
  have hm2 := S.firings_mono (show s + 1 ≤ t₂ by omega) i
  omega

/-- If the firing count at `i` rises by at most one over `[t₁, t₂)`
and the firing at `w ∈ [t₁, t₂)` is at `i`, no other step in the
interval fires at `i`. -/
theorem MoveSeq.site_ne_of_firings_le_add_one (S : MoveSeq k)
    {t₁ t₂ w s : ℕ} {i : ℤ}
    (hcount : S.firings t₂ i ≤ S.firings t₁ i + 1)
    (hw₁ : t₁ ≤ w) (hw₂ : w < t₂) (hwsite : S.site w = i)
    (hs₁ : t₁ ≤ s) (hs₂ : s < t₂) (hsw : s ≠ w) :
    S.site s ≠ i := by
  intro hsite
  rcases lt_or_gt_of_ne hsw with h | h
  · have h1 := S.firings_add_one_le_of_site_mem hs₁ h hsite
    have h2 := S.firings_add_one_le_of_site_mem (le_refl w) hw₂ hwsite
    omega
  · have h1 := S.firings_add_one_le_of_site_mem hw₁ h hwsite
    have h2 := S.firings_add_one_le_of_site_mem (le_refl s) hs₂ hsite
    omega

/-- If the firing count at `i` is the same at `t₁` and `t₂`, no step
in `[t₁, t₂)` fires at `i`. -/
theorem MoveSeq.site_ne_of_firings_eq (S : MoveSeq k)
    {t₁ t₂ s : ℕ} {i : ℤ}
    (hcount : S.firings t₂ i = S.firings t₁ i)
    (hs₁ : t₁ ≤ s) (hs₂ : s < t₂) :
    S.site s ≠ i := by
  intro hsite
  have h := S.firings_add_one_le_of_site_mem hs₁ hs₂ hsite
  omega

/-- Once site `i` has fired `odometer k i` times it never fires
again (least-action principle). -/
theorem MoveSeq.site_ne_of_firings_eq_odometer (S : MoveSeq k)
    {t s : ℕ} {i : ℤ} (hcount : S.firings t i = odometer k i)
    (hs₁ : t ≤ s) (hs₂ : s < S.T) :
    S.site s ≠ i := by
  intro hsite
  have h1 := S.firings_add_one_le_of_site_mem hs₁ (show s < S.T from hs₂)
    hsite
  have h2 := S.firings_le_odometer (le_refl S.T) i
  omega

/-- **Neighbour remaining counts at a diamond node** (`σ = x - y ≤ 0`):
at time `τ(x, y)` the numbers of firings remaining at `σ - 1, σ, σ + 1`
are `x`, `x + 1`, and `x + 1` if `x < y` else `x`.  The value at `σ`
is the definition of `diamondTime`; the neighbour values are pinned
by the count equation at `σ` (exactly three chips) against the lower
bounds from the future nodes `(x - 1, y)` and `(x, y - 1)`. -/
theorem MoveSeq.remaining_diamondTime_of_le (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hxy : x ≤ y) (hx : x < k + 1) (hy : y < k + 1) :
    odometer k ((x : ℤ) - y)
        - S.firings (S.diamondTime hterm x y) ((x : ℤ) - y) = x + 1 ∧
    odometer k (((x : ℤ) - y) - 1)
        - S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) - 1) = x ∧
    odometer k (((x : ℤ) - y) + 1)
        - S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) + 1)
      = if x < y then x + 1 else x := by
  set t := S.diamondTime hterm x y with ht_def
  set σ : ℤ := (x : ℤ) - y with hσ_def
  have htT : t < S.T := S.diamondTime_lt hterm hx hy
  have hcount3 : count (S.pos t) σ = 3 :=
    (S.diamond_grid hterm hx hy).1
  have hcountEq := S.count_eq_final_add (le_of_lt htT) σ
  -- Remaining at `σ` itself.
  have hremσ : odometer k σ - S.firings t σ = x + 1 := by
    have hfir := S.diamondTime_firings hterm hx hy
    rw [min_eq_left hxy, ← hσ_def, ← ht_def] at hfir
    have hbound : x + 1 ≤ odometer k σ := by
      have h := S.odometer_sub_firings_ge_of_le_diamondTime hterm
        (t := 0) hx hy (Nat.zero_le _)
      rw [min_eq_left hxy, S.firings_zero, ← hσ_def] at h
      simp only [Nat.cast_zero, sub_zero] at h
      exact_mod_cast h
    omega
  -- Lower bound on remaining at `σ - 1`, from the future node `(x-1, y)`.
  have hremMinus_ge : x ≤ odometer k (σ - 1) - S.firings t (σ - 1) := by
    rcases Nat.eq_zero_or_pos x with hx0 | hx0
    · omega
    · have hlt : t < S.diamondTime hterm (x - 1) y :=
        S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) hy
      have h := S.odometer_sub_firings_ge_of_le_diamondTime hterm
        (t := t) (x := x - 1) (y := y) (by omega) hy (le_of_lt hlt)
      have hsite : (((x - 1 : ℕ) : ℤ) - (y : ℤ)) = σ - 1 := by
        rw [Nat.cast_sub hx0]
        push_cast
        ring
      have hmin : min (x - 1) y + 1 = x := by omega
      rw [hsite, hmin] at h
      have hle := S.firings_le_odometer (le_of_lt htT) (σ - 1)
      omega
  -- Lower bound on remaining at `σ + 1`, from the future node `(x, y-1)`.
  have hremPlus_ge : (if x < y then x + 1 else x)
      ≤ odometer k (σ + 1) - S.firings t (σ + 1) := by
    rcases Nat.eq_zero_or_pos y with hy0 | hy0
    · have hx0 : x = 0 := by omega
      simp [hx0, hy0]
    · have hlt : t < S.diamondTime hterm x (y - 1) :=
        S.diamondTime_lt_of_lt_right hterm (by omega) hx (by omega)
      have h := S.odometer_sub_firings_ge_of_le_diamondTime hterm
        (t := t) (x := x) (y := y - 1) hx (by omega) (le_of_lt hlt)
      have hsite : ((x : ℤ) - ((y - 1 : ℕ) : ℤ)) = σ + 1 := by
        rw [Nat.cast_sub hy0]
        push_cast
        ring
      have hmin : min x (y - 1) + 1 = if x < y then x + 1 else x := by
        by_cases hxy' : x < y <;> simp [hxy'] <;> omega
      rw [hsite, hmin] at h
      have hle := S.firings_le_odometer (le_of_lt htT) (σ + 1)
      by_cases hxy' : x < y <;> simp [hxy'] at h ⊢ <;> omega
  -- The final count at `σ`.
  have hfinal : finalCount k σ = if x < y then 2 else 1 := by
    have hnat : σ.natAbs = y - x := by
      have heq : σ = -((y - x : ℕ) : ℤ) := by
        rw [Nat.cast_sub hxy]
        ring
      rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
    unfold finalCount
    by_cases hxy' : x < y
    · rw [ite_eq_left hxy']
      simp [hnat, show y - x ≤ k + 1 by omega,
        show σ ≠ 0 by
          intro hσ0
          have : (x : ℤ) = (y : ℤ) := by omega
          have : x = y := by exact_mod_cast this
          omega,
        show y - x ≠ k + 1 by omega]
    · rw [ite_eq_right hxy']
      have hxy'' : x = y := by omega
      subst hxy''
      simp [hσ_def]
  -- Pin the neighbour values with the count equation.
  have hleσ := S.firings_le_odometer (le_of_lt htT) σ
  have hleMinus := S.firings_le_odometer (le_of_lt htT) (σ - 1)
  have hlePlus := S.firings_le_odometer (le_of_lt htT) (σ + 1)
  rw [hcount3, hfinal] at hcountEq
  by_cases hxy' : x < y <;> simp [hxy'] at hcountEq hremPlus_ge ⊢ <;>
    omega

/-- No firing at `σ` or `σ - 1` between the previous diamond move
`τ(x + 1, y + 1)` at `σ = x - y ≤ 0` and `τ(x, y)`, except the west
node `τ(x, y + 1)` at `σ - 1` (design-7 §2.2). -/
theorem MoveSeq.no_firing_between_prev (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hxy : x ≤ y) (hy : y < k) {s : ℕ}
    (hs₁ : S.diamondTime hterm (x + 1) (y + 1) < s)
    (hs₂ : s < S.diamondTime hterm x y) :
    S.site s ≠ (x : ℤ) - y ∧
      (S.site s = ((x : ℤ) - y) - 1
        → s = S.diamondTime hterm x (y + 1)) := by
  set σ : ℤ := (x : ℤ) - y with hσ_def
  have hx : x < k + 1 := by omega
  have hy' : y < k + 1 := by omega
  have hrem := S.remaining_diamondTime_of_le hterm hxy hx hy'
  have hremPrev := S.remaining_diamondTime_of_le hterm
    (x := x + 1) (y := y + 1) (by omega) (by omega) (by omega)
  have hsitePrev : ((x + 1 : ℕ) : ℤ) - ((y + 1 : ℕ) : ℤ) = σ := by
    push_cast
    ring
  rw [hsitePrev] at hremPrev
  rw [← hσ_def] at hrem
  have htT : S.diamondTime hterm x y < S.T :=
    S.diamondTime_lt hterm hx hy'
  have htpT : S.diamondTime hterm (x + 1) (y + 1) < S.T :=
    S.diamondTime_lt hterm (by omega) (by omega)
  have hle1 := S.firings_le_odometer (le_of_lt htT) σ
  have hle2 := S.firings_le_odometer (le_of_lt htpT) σ
  have hle3 := S.firings_le_odometer (le_of_lt htT) (σ - 1)
  have hle4 := S.firings_le_odometer (le_of_lt htpT) (σ - 1)
  constructor
  · -- At `σ`: the count rises by one, accounted for by the previous move.
    apply S.site_ne_of_firings_le_add_one
      (t₁ := S.diamondTime hterm (x + 1) (y + 1))
      (t₂ := S.diamondTime hterm x y)
      (w := S.diamondTime hterm (x + 1) (y + 1)) (i := σ)
    · omega
    · exact le_refl _
    · omega
    · have h := S.diamondTime_site hterm (x := x + 1) (y := y + 1)
        (by omega) (by omega)
      rwa [hsitePrev] at h
    · omega
    · exact hs₂
    · omega
  · intro hsite
    by_contra hne
    -- At `σ - 1`: the count rises by one, accounted for by the west node.
    have hwest_lt : S.diamondTime hterm x (y + 1)
        < S.diamondTime hterm x y :=
      S.diamondTime_lt_of_lt_right hterm (by omega) hx (by omega)
    have hprev_lt_west : S.diamondTime hterm (x + 1) (y + 1)
        < S.diamondTime hterm x (y + 1) :=
      S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) (by omega)
    have hsiteWest : S.site (S.diamondTime hterm x (y + 1)) = σ - 1 := by
      have h := S.diamondTime_site hterm (x := x) (y := y + 1)
        hx (by omega)
      have heq : (x : ℤ) - ((y + 1 : ℕ) : ℤ) = σ - 1 := by
        push_cast
        ring
      rwa [heq] at h
    exact S.site_ne_of_firings_le_add_one
      (t₁ := S.diamondTime hterm (x + 1) (y + 1))
      (t₂ := S.diamondTime hterm x y)
      (w := S.diamondTime hterm x (y + 1)) (i := σ - 1)
      (by omega) (le_of_lt hprev_lt_west) hwest_lt hsiteWest
      (le_of_lt hs₁) hs₂ hne hsite

/-- No firing at `σ` or `σ + 1` between the east predecessor
`τ(x + 1, y)` at `σ + 1` and `τ(x, y)`, for `σ = x - y < 0`
(design-10 §7, `a ∉ S`, `σ < 0` case). -/
theorem MoveSeq.no_firing_between_east (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hxy : x < y) (hy : y < k + 1) {s : ℕ}
    (hs₁ : S.diamondTime hterm (x + 1) y < s)
    (hs₂ : s < S.diamondTime hterm x y) :
    S.site s ≠ (x : ℤ) - y ∧ S.site s ≠ ((x : ℤ) - y) + 1 := by
  set σ : ℤ := (x : ℤ) - y with hσ_def
  have hx : x < k + 1 := by omega
  have hrem := S.remaining_diamondTime_of_le hterm (le_of_lt hxy) hx hy
  have hremEast := S.remaining_diamondTime_of_le hterm
    (x := x + 1) (y := y) (by omega) (by omega) hy
  have hsiteEast : ((x + 1 : ℕ) : ℤ) - (y : ℤ) = σ + 1 := by
    push_cast
    ring
  rw [hsiteEast] at hremEast
  rw [← hσ_def] at hrem
  simp only [show σ + 1 - 1 = σ by ring] at hremEast
  have htT : S.diamondTime hterm x y < S.T :=
    S.diamondTime_lt hterm hx hy
  have hteT : S.diamondTime hterm (x + 1) y < S.T :=
    S.diamondTime_lt hterm (by omega) hy
  have hle1 := S.firings_le_odometer (le_of_lt htT) σ
  have hle2 := S.firings_le_odometer (le_of_lt hteT) σ
  have hle3 := S.firings_le_odometer (le_of_lt htT) (σ + 1)
  have hle4 := S.firings_le_odometer (le_of_lt hteT) (σ + 1)
  constructor
  · -- At `σ`: the firing count does not change over the interval.
    apply S.site_ne_of_firings_eq
      (t₁ := S.diamondTime hterm (x + 1) y)
      (t₂ := S.diamondTime hterm x y) (i := σ)
    · simp only [hxy, ite_true] at hrem
      omega
    · omega
    · exact hs₂
  · -- At `σ + 1`: the count rises by one, accounted for by the east move.
    apply S.site_ne_of_firings_le_add_one
      (t₁ := S.diamondTime hterm (x + 1) y)
      (t₂ := S.diamondTime hterm x y)
      (w := S.diamondTime hterm (x + 1) y) (i := σ + 1)
    · simp only [hxy, ite_true] at hrem
      omega
    · exact le_refl _
    · omega
    · have h := S.diamondTime_site hterm (x := x + 1) (y := y)
        (by omega) hy
      rwa [hsiteEast] at h
    · omega
    · exact hs₂
    · omega

/-- After the last diamond move at `σ = -y` (the node `τ(0, y)`), no
firing at `σ - 1` or `σ` ever occurs again. -/
theorem MoveSeq.no_firing_after_last (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {y : ℕ}
    (hy : y < k + 1) {s : ℕ}
    (hs₁ : S.diamondTime hterm 0 y < s) (hs₂ : s < S.T) :
    S.site s ≠ ((0 : ℕ) : ℤ) - y ∧
      S.site s ≠ (((0 : ℕ) : ℤ) - y) - 1 := by
  set σ : ℤ := ((0 : ℕ) : ℤ) - y with hσ_def
  have hrem := S.remaining_diamondTime_of_le hterm
    (x := 0) (y := y) (Nat.zero_le y) (by omega) hy
  rw [← hσ_def] at hrem
  have htT : S.diamondTime hterm 0 y < S.T :=
    S.diamondTime_lt hterm (by omega) hy
  have hle1 := S.firings_le_odometer (le_of_lt htT) σ
  have hle2 := S.firings_le_odometer (le_of_lt htT) (σ - 1)
  constructor
  · -- Remaining at `σ` before the move is `1`, used by the move itself.
    apply S.site_ne_of_firings_eq_odometer
      (t := S.diamondTime hterm 0 y + 1) (i := σ)
    · have hsite : S.site (S.diamondTime hterm 0 y) = σ :=
        S.diamondTime_site hterm (by omega) hy
      have hsucc := S.firings_succ (S.diamondTime hterm 0 y) σ
      simp [hsite] at hsucc
      omega
    · omega
    · exact hs₂
  · -- Remaining at `σ - 1` is already `0`.
    apply S.site_ne_of_firings_eq_odometer
      (t := S.diamondTime hterm 0 y) (i := σ - 1)
    · omega
    · omega
    · exact hs₂

/-! ## The invariant `G` and the `σ = 0` hypothesis -/

/-- The invariant `G(σ, P, j)` at the diamond node `(x, y)` with
`x ≤ y`, so `σ = x - y ≤ 0` and `j = k + 1 - y` (recall `m = k + 1`):
just after `τ(x, y)`, at least `min(j + P - 1, 2P - 1)` chips of
groups `< P` are strictly left of `σ`.  The meaningful range is
`x, y < k + 1`, `1 ≤ P`, `P + y ≤ x + k + 1` (i.e. `P ≤ σ + m`);
outside it the statement is not used. -/
def GAt (S : MoveSeq k) (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 2)
    (x y P : ℕ) : Prop :=
  min ((k + 1 - y) + P - 1) (2 * P - 1)
    ≤ leftCard P (S.pos (S.diamondTime hterm x y + 1)) ((x : ℤ) - y)

/-- **The single remaining hypothesis** (design-10 §7, design-11
§3–§4): the `a ∉ S_P`, `σ = 0` case of `G`.  Precisely: for every
`x < k + 1` (so `τ(x, x)` is the `j`-th diamond move at `0` with
`j = k + 1 - x`, i.e. `x = m - j`) and every `1 ≤ P ≤ k + 1`, if
`e = #{S_P : pos = 0} = 0` just before `τ(x, x)` — equivalently the
fired triple, which is all chips at `0`, contains no `S_P`-chip, in
particular `a ∉ S_P` — then `R = #{S_P : pos > 0} ≤ max(P - j, 0)`
just before `τ(x, x)`, written with truncated subtraction as
`R ≤ P - (k + 1 - x)`. -/
def SigmaZeroHypothesis (S : MoveSeq k)
    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 2) : Prop :=
  ∀ x P : ℕ, x < k + 1 → 1 ≤ P → P ≤ k + 1 →
    (∀ z : Label k, groupIndex z < P →
      S.pos (S.diamondTime hterm x x) z ≠ 0) →
    rightCard P (S.pos (S.diamondTime hterm x x)) 0 ≤ P - (k + 1 - x)

/-- If the `a`-chip fired at a diamond node is not in `S_P`, then no
`S_P`-chip is at the site just before the move (`e = 0`): the triple
is all chips at the site, and `b, c` have larger groups than `a`. -/
theorem MoveSeq.groupAtCount_eq_zero_of_a_not_mem (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y P : ℕ}
    (hx : x < k + 1) (hy : y < k + 1)
    (ha : ¬ groupIndex (S.a (S.diamondTime hterm x y)) < P) :
    groupAtCount P (S.pos (S.diamondTime hterm x y)) ((x : ℤ) - y) = 0 := by
  set t := S.diamondTime hterm x y with ht_def
  have htT : t < S.T := S.diamondTime_lt hterm hx hy
  have hsite : S.site t = (x : ℤ) - y := S.diamondTime_site hterm hx hy
  have hcount3 : count (S.pos t) (S.site t) = 3 := by
    have h := (S.diamond_grid hterm hx hy).1
    rwa [← hsite] at h
  obtain ⟨h1, h2, ha', hb', hc', -⟩ := S.step t htT
  unfold groupAtCount
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with hz
  · exfalso
    -- `z` is at the site, hence is one of the fired triple.
    have hsub : ({S.a t, S.b t, S.c t} : Finset (Label k)) ⊆
        Finset.univ.filter (fun w => S.pos t w = S.site t) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard : ({S.a t, S.b t, S.c t} : Finset (Label k)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [ne_of_lt h2]
      · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
    have hfilter : (Finset.univ.filter
        (fun w => S.pos t w = S.site t)).card = 3 := by
      have h := hcount3
      rw [count_eq_card] at h
      exact_mod_cast h
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hfilter])
    have hzmem : z ∈ Finset.univ.filter (fun w => S.pos t w = S.site t) := by
      simp [hz.2, hsite]
    rw [← heq] at hzmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
    have hle : S.a t ≤ z := by
      rcases hzmem with rfl | rfl | rfl
      · exact le_refl _
      · exact le_of_lt h1
      · exact le_of_lt (h1.trans h2)
    exact ha (lt_of_le_of_lt (groupIndex_mono' hle) hz.1)
  · rfl

/-- **`G(σ, P, j)` for all `σ ≤ 0`, conditional on
`SigmaZeroHypothesis`** (design-7 §2, design-10 §7): for `x ≤ y`
(so `σ = x - y ≤ 0`, `j = k + 1 - y`), `x, y < k + 1`, `1 ≤ P` and
`P + y ≤ x + k + 1` (i.e. `P ≤ σ + m`, `m = k + 1`), just after
`τ(x, y)` at least `min(j + P - 1, 2P - 1)` chips of groups `< P`
are strictly left of `σ`.  Descending induction on `x + y`, all `P`
simultaneously; see the file header for the case split. -/
theorem MoveSeq.gAt_of_sigmaZeroHypothesis (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hH : SigmaZeroHypothesis S hterm) :
    ∀ x y P : ℕ, x ≤ y → x < k + 1 → y < k + 1 → 1 ≤ P →
      P + y ≤ x + k + 1 → GAt S hterm x y P := by
  suffices h : ∀ N x y P : ℕ, x + y + N = 2 * k → x ≤ y →
      x < k + 1 → y < k + 1 → 1 ≤ P → P + y ≤ x + k + 1 →
      GAt S hterm x y P by
    intro x y P hxy hx hy hP1 hP
    exact h (2 * k - (x + y)) x y P (by omega) hxy hx hy hP1 hP
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y P hsum hxy hx hy hP1 hP
    have hPk : P ≤ k + 1 := by omega
    -- Induction hypothesis at any node with larger `x + y`.
    have applyIH : ∀ {x' y' P' : ℕ}, x + y < x' + y' → x' ≤ y' →
        x' < k + 1 → y' < k + 1 → 1 ≤ P' → P' + y' ≤ x' + k + 1 →
        GAt S hterm x' y' P' := by
      intro x' y' P' hlt hxy' hx' hy' hP1' hP'
      exact ih (2 * k - (x' + y')) (by omega) x' y' P' (by omega)
        hxy' hx' hy' hP1' hP'
    set t := S.diamondTime hterm x y with ht_def
    set σ : ℤ := (x : ℤ) - y with hσ_def
    have htT : t < S.T := S.diamondTime_lt hterm hx hy
    have hsite : S.site t = σ := S.diamondTime_site hterm hx hy
    have hstep := S.groupLeftCount_succ htT P σ
    rw [hsite] at hstep
    unfold GAt
    rw [← ht_def, ← hσ_def]
    suffices hgoal : ((min ((k + 1 - y) + P - 1) (2 * P - 1) : ℕ) : ℤ)
        ≤ groupLeftCount P (S.pos (t + 1)) σ by
      rw [groupLeftCount_eq_leftCard] at hgoal
      exact_mod_cast hgoal
    by_cases ha : groupIndex (S.a t) < P
    · -- Case `a ∈ S_P`: `a` crosses `σ → σ - 1`, so `L` increases by 1.
      have hafter : groupLeftCount P (S.pos (t + 1)) σ
          = groupLeftCount P (S.pos t) σ + 1 := by
        simp [ha, show ¬ (σ = σ - 1) by omega] at hstep
        omega
      by_cases hj1 : y = k
      · -- Subcase `j = 1`: the Base Lemma.
        subst hj1
        have hbase := S.baseLemma_card_groupIndex_lt_ge hterm
          (d := x) (P := P) (by omega) hP1 (by omega)
        have hbaseZ : (P : ℤ) - 1 ≤ groupLeftCount P (S.pos t) σ := by
          rw [groupLeftCount_eq_leftCard]
          have hbase' : P - 1 ≤ leftCard P (S.pos t) σ := hbase
          have hcast : ((P - 1 : ℕ) : ℤ)
              ≤ (leftCard P (S.pos t) σ : ℤ) := by
            exact_mod_cast hbase'
          omega
        push_cast
        omega
      · -- Subcase `j > 1`: design-7 §2.2.
        have hyk : y < k := by omega
        by_cases hwest :
            groupIndex (S.c (S.diamondTime hterm x (y + 1))) < P
        · -- Decrease case: the west triple is in `S_P`; use
          -- `G(x, y + 1, P - 1)` plus the west `b`-chip.
          have hP2 : 2 ≤ P := by
            by_contra hlt
            push Not at hlt
            have hPeq : P = 1 := by omega
            subst hPeq
            have htwT : S.diamondTime hterm x (y + 1) < S.T :=
              S.diamondTime_lt hterm hx (by omega)
            obtain ⟨h1, h2, -⟩ := S.step _ htwT
            have hga : groupIndex (S.a (S.diamondTime hterm x (y + 1)))
                < 1 :=
              lt_of_le_of_lt
                (groupIndex_mono' (le_of_lt (h1.trans h2))) hwest
            have hgb : groupIndex (S.b (S.diamondTime hterm x (y + 1)))
                < 1 :=
              lt_of_le_of_lt (groupIndex_mono' (le_of_lt h2)) hwest
            have hva := (groupIndex_lt_iff_val_lt
              (show 1 ≤ k + 1 by omega) _).mp hga
            have hvb := (groupIndex_lt_iff_val_lt
              (show 1 ≤ k + 1 by omega) _).mp hgb
            have : S.a (S.diamondTime hterm x (y + 1))
                = S.b (S.diamondTime hterm x (y + 1)) :=
              Fin.ext (by omega)
            exact (ne_of_lt h1) this
          have ihW := applyIH (x' := x) (y' := y + 1) (P' := P - 1)
            (by omega) (by omega) hx (by omega) (by omega) (by omega)
          unfold GAt at ihW
          rw [show (x : ℤ) - ((y + 1 : ℕ) : ℤ) = σ - 1 by
            push_cast; ring] at ihW
          have ihWZ : ((min ((k + 1 - (y + 1)) + (P - 1) - 1)
                (2 * (P - 1) - 1) : ℕ) : ℤ)
              ≤ groupLeftCount (P - 1)
                  (S.pos (S.diamondTime hterm x (y + 1) + 1)) (σ - 1) := by
            rw [groupLeftCount_eq_leftCard]
            exact_mod_cast ihW
          have hbonus : groupLeftCount (P - 1)
                (S.pos (S.diamondTime hterm x (y + 1) + 1)) (σ - 1) + 1
              ≤ groupLeftCount P
                  (S.pos (S.diamondTime hterm x (y + 1) + 1)) σ := by
            apply groupLeftCount_ge_succ_of_mem
              (z := S.b (S.diamondTime hterm x (y + 1)))
            · have htwT : S.diamondTime hterm x (y + 1) < S.T :=
                S.diamondTime_lt hterm hx (by omega)
              obtain ⟨-, h2, -⟩ := S.step _ htwT
              exact lt_of_le_of_lt (groupIndex_mono' (le_of_lt h2)) hwest
            · have htwT : S.diamondTime hterm x (y + 1) < S.T :=
                S.diamondTime_lt hterm hx (by omega)
              rw [S.pos_succ_b htwT,
                S.diamondTime_site hterm hx (by omega : y + 1 < k + 1)]
              push_cast
              ring
          have hunchanged : groupLeftCount P (S.pos t) σ
              = groupLeftCount P
                  (S.pos (S.diamondTime hterm x (y + 1) + 1)) σ := by
            have hwest_lt : S.diamondTime hterm x (y + 1) < t :=
              S.diamondTime_lt_of_lt_right hterm (by omega) hx (by omega)
            apply S.groupLeftCount_eq_of_no_cross
              (t₁ := S.diamondTime hterm x (y + 1) + 1) (t₂ := t)
              (by omega) (le_of_lt htT)
            intro s hs₁ hs₂
            have hprev_lt : S.diamondTime hterm (x + 1) (y + 1) < s :=
              lt_of_lt_of_le
                (S.diamondTime_lt_of_lt_left hterm (x := x) (x' := x + 1)
                  (y := y + 1) (by omega) (by omega) (by omega))
                (by omega)
            obtain ⟨hnoσ, hnoσ1⟩ := S.no_firing_between_prev hterm
              hxy hyk hprev_lt hs₂
            rw [← hσ_def] at hnoσ hnoσ1
            constructor
            · intro h
              exact hnoσ h.1
            · intro h
              have hs_eq := hnoσ1 h.1
              omega
          push_cast at ihWZ ⊢
          omega
        · -- No-decrease case: `G(x + 1, y + 1, P)` plus the crossing.
          have ihP := applyIH (x' := x + 1) (y' := y + 1) (P' := P)
            (by omega) (by omega) (by omega) (by omega) hP1 (by omega)
          unfold GAt at ihP
          rw [show ((x + 1 : ℕ) : ℤ) - ((y + 1 : ℕ) : ℤ) = σ by
            push_cast; ring] at ihP
          have ihPZ : ((min ((k + 1 - (y + 1)) + P - 1)
                (2 * P - 1) : ℕ) : ℤ)
              ≤ groupLeftCount P
                  (S.pos (S.diamondTime hterm (x + 1) (y + 1) + 1)) σ := by
            rw [groupLeftCount_eq_leftCard]
            exact_mod_cast ihP
          have hunchanged : groupLeftCount P (S.pos t) σ
              = groupLeftCount P
                  (S.pos (S.diamondTime hterm (x + 1) (y + 1) + 1)) σ := by
            have hprev_lt : S.diamondTime hterm (x + 1) (y + 1) < t := by
              have h1 : S.diamondTime hterm (x + 1) (y + 1)
                  < S.diamondTime hterm x (y + 1) :=
                S.diamondTime_lt_of_lt_left hterm (by omega)
                  (by omega) (by omega)
              have h2 : S.diamondTime hterm x (y + 1) < t :=
                S.diamondTime_lt_of_lt_right hterm (by omega) hx (by omega)
              omega
            apply S.groupLeftCount_eq_of_no_cross
              (t₁ := S.diamondTime hterm (x + 1) (y + 1) + 1) (t₂ := t)
              (by omega) (le_of_lt htT)
            intro s hs₁ hs₂
            obtain ⟨hnoσ, hnoσ1⟩ := S.no_firing_between_prev hterm
              hxy hyk (by omega) hs₂
            rw [← hσ_def] at hnoσ hnoσ1
            constructor
            · intro h
              exact hnoσ h.1
            · intro h
              have hs_eq := hnoσ1 h.1
              subst hs_eq
              exact hwest h.2
          push_cast at ihPZ ⊢
          omega
    · -- Case `a ∉ S_P`: `L` is unchanged by the move, and `e = 0`.
      have hafter : groupLeftCount P (S.pos (t + 1)) σ
          = groupLeftCount P (S.pos t) σ := by
        simp [ha, show ¬ (σ = σ - 1) by omega] at hstep
        omega
      have hat0 : groupAtCount P (S.pos t) σ = 0 := by
        have h := S.groupAtCount_eq_zero_of_a_not_mem hterm hx hy ha
        rwa [← ht_def, ← hσ_def] at h
      by_cases hxy' : x < y
      · -- Subcase `σ < 0`: east predecessor `G(x + 1, y, P)`, same `j`.
        have ihE := applyIH (x' := x + 1) (y' := y) (P' := P)
          (by omega) (by omega) (by omega) hy hP1 (by omega)
        unfold GAt at ihE
        rw [show ((x + 1 : ℕ) : ℤ) - (y : ℤ) = σ + 1 by
          push_cast; ring] at ihE
        have ihEZ : ((min ((k + 1 - y) + P - 1) (2 * P - 1) : ℕ) : ℤ)
            ≤ groupLeftCount P
                (S.pos (S.diamondTime hterm (x + 1) y + 1)) (σ + 1) := by
          rw [groupLeftCount_eq_leftCard]
          exact_mod_cast ihE
        have hunchanged : groupLeftCount P (S.pos t) (σ + 1)
            = groupLeftCount P
                (S.pos (S.diamondTime hterm (x + 1) y + 1)) (σ + 1) := by
          have heast_lt : S.diamondTime hterm (x + 1) y < t :=
            S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) hy
          apply S.groupLeftCount_eq_of_no_cross
            (σ := σ + 1) (t₁ := S.diamondTime hterm (x + 1) y + 1)
            (t₂ := t) (by omega) (le_of_lt htT)
          intro s hs₁ hs₂
          obtain ⟨hnoσ, hnoσ1⟩ := S.no_firing_between_east hterm
            hxy' hy (by omega) hs₂
          rw [← hσ_def] at hnoσ hnoσ1
          constructor
          · intro h
            exact hnoσ1 h.1
          · intro h
            apply hnoσ
            have h1 := h.1
            omega
        have hleft_eq : groupLeftCount P (S.pos t) (σ + 1)
            = groupLeftCount P (S.pos t) σ := by
          rw [groupLeftCount_add_one, hat0, add_zero]
        push_cast at ihEZ ⊢
        omega
      · -- Subcase `σ = 0`: the hypothesis.
        have hxyeq : x = y := by omega
        subst hxyeq
        have hσ0 : σ = 0 := by simp [hσ_def]
        have he0 : ∀ z : Label k, groupIndex z < P → S.pos t z ≠ 0 := by
          intro z hz hpos
          have h1 : (1 : ℤ) ≤ groupAtCount P (S.pos t) σ := by
            unfold groupAtCount
            have hsingle := Finset.single_le_sum
              (f := fun w : Label k =>
                if groupIndex w < P ∧ S.pos t w = σ then (1 : ℤ) else 0)
              (fun w _ => by split <;> norm_num) (Finset.mem_univ z)
            rw [ite_eq_left ⟨hz, by rw [hσ0]; exact hpos⟩] at hsingle
            exact hsingle
          omega
        have hR := hH x P hx hP1 hPk he0
        have hRZ : groupRightCount P (S.pos t) σ
            ≤ ((P - (k + 1 - x) : ℕ) : ℤ) := by
          rw [hσ0, groupRightCount_eq_rightCard]
          exact_mod_cast hR
        have hpart := groupLeft_add_at_add_right hPk (S.pos t) σ
        push_cast at hRZ ⊢
        omega

/-! ## Final left bound -/

/-- **Final left bound** (design-7 §3), conditional on
`SigmaZeroHypothesis`: for `1 ≤ P ≤ k + 1 = m`, every chip in groups
`< P` ends strictly left of `P - m`.  This is `G(P - m, P, P)` at the
node `τ(0, m - P)`, where the cap gives `L = 2P - 1 = |S_P|`, plus
no firing at `σ - 1` or `σ` afterwards. -/
theorem MoveSeq.groupIndex_lt_pos_terminal_lt_of_sigmaZeroHypothesis
    (S : MoveSeq k) (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hH : SigmaZeroHypothesis S hterm)
    {P : ℕ} (hP1 : 1 ≤ P) (hPk : P ≤ k + 1)
    {z : Label k} (hz : groupIndex z < P) :
    S.pos S.T z < (P : ℤ) - ((k : ℤ) + 1) := by
  set y := k + 1 - P with hy_def
  set t := S.diamondTime hterm 0 y with ht_def
  set σ : ℤ := ((0 : ℕ) : ℤ) - y with hσ_def
  have hy : y < k + 1 := by omega
  have htT : t < S.T := S.diamondTime_lt hterm (by omega) hy
  have hσeq : σ = (P : ℤ) - ((k : ℤ) + 1) := by
    have hy_eq : (y : ℤ) = (k : ℤ) + 1 - P := by
      rw [hy_def, Nat.cast_sub hPk]
      push_cast
      ring
    simp only [hσ_def, Nat.cast_zero, zero_sub]
    omega
  -- `G` at `τ(0, k + 1 - P)`: index `j = P`, cap value `2P - 1`.
  have hG := S.gAt_of_sigmaZeroHypothesis hterm hH 0 y P
    (Nat.zero_le y) (by omega) hy hP1 (by omega)
  unfold GAt at hG
  rw [← ht_def, ← hσ_def, show k + 1 - y = P by omega] at hG
  have hGz : ((2 * P - 1 : ℕ) : ℤ)
      ≤ groupLeftCount P (S.pos (t + 1)) σ := by
    rw [groupLeftCount_eq_leftCard]
    have hcard : 2 * P - 1 ≤ leftCard P (S.pos (t + 1)) σ := by
      have h := hG
      omega
    exact_mod_cast hcard
  -- `L` never changes after that move.
  have hunchanged : groupLeftCount P (S.pos S.T) σ
      = groupLeftCount P (S.pos (t + 1)) σ := by
    apply S.groupLeftCount_eq_of_no_cross
      (t₁ := t + 1) (t₂ := S.T) (by omega) (le_refl S.T)
    intro s hs₁ hs₂
    obtain ⟨h1, h2⟩ := S.no_firing_after_last hterm hy (by omega) hs₂
    rw [← hσ_def] at h1 h2
    constructor
    · intro h
      exact h1 h.1
    · intro h
      exact h2 h.1
  have hpart := groupLeft_add_at_add_right hPk (S.pos S.T) σ
  have hat_nn := groupAtCount_nonneg (P := P) (S.pos S.T) σ
  have hright_nn := groupRightCount_nonneg (P := P) (S.pos S.T) σ
  by_contra hnot
  push Not at hnot
  have hσle : σ ≤ S.pos S.T z := by omega
  -- Then `z` contributes to `e + R`, contradicting `L = 2P - 1`.
  have hge : (1 : ℤ) ≤ groupAtCount P (S.pos S.T) σ
      + groupRightCount P (S.pos S.T) σ := by
    rcases eq_or_lt_of_le hσle with h | h
    · have h1 : (1 : ℤ) ≤ groupAtCount P (S.pos S.T) σ := by
        unfold groupAtCount
        have hsingle := Finset.single_le_sum
          (f := fun w : Label k =>
            if groupIndex w < P ∧ S.pos S.T w = σ then (1 : ℤ) else 0)
          (fun w _ => by split <;> norm_num) (Finset.mem_univ z)
        rw [ite_eq_left ⟨hz, h.symm⟩] at hsingle
        exact hsingle
      omega
    · have h1 : (1 : ℤ) ≤ groupRightCount P (S.pos S.T) σ := by
        unfold groupRightCount
        have hsingle := Finset.single_le_sum
          (f := fun w : Label k =>
            if groupIndex w < P ∧ σ < S.pos S.T w then (1 : ℤ) else 0)
          (fun w _ => by split <;> norm_num) (Finset.mem_univ z)
        rw [ite_eq_left ⟨hz, h⟩] at hsingle
        exact hsingle
      omega
  omega

/-- The final left bound in the form `Main.lean`'s
`opac006_of_bounds` consumes as its `hleft` hypothesis:
a chip in a left group `p ≤ k` ends at or left of `finalSite k p`.
(Apply the previous theorem with `P = p + 1`.) -/
theorem MoveSeq.pos_terminal_le_finalSite_of_sigmaZeroHypothesis
    (S : MoveSeq k) (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hH : SigmaZeroHypothesis S hterm)
    {x : Label k} (hx : groupIndex x ≤ k) :
    S.pos S.T x ≤ finalSite k (groupIndex x) := by
  have h := S.groupIndex_lt_pos_terminal_lt_of_sigmaZeroHypothesis
    hterm hH (P := groupIndex x + 1) (z := x) (by omega) (by omega)
    (by omega)
  unfold finalSite
  push_cast at h
  omega

/-- `∀`-form of the previous theorem, matching `hleft` in
`opac006_of_bounds` (`Main.lean`) verbatim. -/
theorem MoveSeq.hleft_of_sigmaZeroHypothesis
    (S : MoveSeq k) (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hH : SigmaZeroHypothesis S hterm) :
    ∀ x : Label k, groupIndex x ≤ k →
      S.pos S.T x ≤ finalSite k (groupIndex x) :=
  fun x hx =>
    S.pos_terminal_le_finalSite_of_sigmaZeroHypothesis hterm hH (x := x) hx

end ChipFiring
