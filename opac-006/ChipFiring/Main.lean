module

public import ChipFiring.Grid

@[expose] public section

/-!
# OPAC-006: counting and the main theorem (from one-sided bounds)

This file proves the exact terminal arrangement from the terminal
occupancy (`MoveSeq.count_terminal_eq_finalCount`: one chip at each of
`-(k+1), 0, k+1`, two at every other site of `[-(k+1), k+1]`, none
outside) together with the one-sided position bounds for the left and
right groups, which `Bounds.lean` supplies:

* `hleft`: a chip in a left group `p ≤ k` ends at or left of
  `finalSite k p`;
* `hright`: a chip in a right group `p ≥ k + 2` ends at or right of
  `finalSite k p`.

Counting then forces equality: if a left chip ended strictly left of
its final site, it together with all chips in strictly smaller groups
would exceed the exact occupancy of the sites strictly left of that
final site; dually on the right.  The middle chip (group `k + 1`) is
forced to `0` by elimination, since every other chip ends at a nonzero
site while site `0` holds exactly one chip.  The terminal arrangement
is therefore unique and weakly sorted (`opac006_of_bounds`).
-/

namespace ChipFiring

variable {k : ℕ}

/-! ## The group index -/

/-- Group indices range over `0, …, 2k + 2`. -/
theorem groupIndex_le (x : Label k) : groupIndex x ≤ 2 * k + 2 := by
  have hx := x.isLt
  unfold groupIndex
  split_ifs <;> omega

/-- The group index is monotone in the label. -/
theorem groupIndex_mono {x y : Label k} (h : x ≤ y) :
    groupIndex x ≤ groupIndex y := by
  have h' : x.val ≤ y.val := h
  unfold groupIndex
  split_ifs <;> omega

/-- The middle group `k + 1` consists of the single chip `2k + 1`
(0-based label value). -/
theorem groupIndex_eq_middle_iff {x : Label k} :
    groupIndex x = k + 1 ↔ x.val = 2 * k + 1 := by
  unfold groupIndex
  split_ifs <;> omega

/-- The number of chips in groups `< p`, for `p ≤ k + 1`, is `2p - 1`
(truncated, so `0` at `p = 0`): group `0` is a singleton and groups
`1, …, k` have two chips each. -/
theorem card_filter_groupIndex_lt {p : ℕ} (hp : p ≤ k + 1) :
    (Finset.univ.filter (fun y : Label k => groupIndex y < p)).card =
      2 * p - 1 := by
  have hbij : (Finset.univ.filter (fun y : Label k => groupIndex y < p)).card =
      (Finset.range (2 * p - 1)).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_range]
      unfold groupIndex at hy
      split_ifs at hy <;> omega
    · intro y₁ _ y₂ _ h
      exact Fin.ext h
    · intro n hn
      simp only [Finset.mem_range] at hn
      refine ⟨⟨n, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (if n ≤ 2 * k + 1 then (n + 1) / 2 else (n + 2) / 2) < p
      split_ifs <;> omega
  rw [hbij, Finset.card_range]

/-- The number of chips in groups `> p`, for `k + 1 ≤ p ≤ 2k + 2`, is
`4k + 3 - 2p` (truncated, so `0` at `p = 2k + 2`): the right groups
have two chips each except the last singleton. -/
theorem card_filter_groupIndex_gt {p : ℕ} (hp : k + 1 ≤ p)
    (_hp2 : p ≤ 2 * k + 2) :
    (Finset.univ.filter (fun y : Label k => p < groupIndex y)).card =
      4 * k + 3 - 2 * p := by
  have hbij : (Finset.univ.filter (fun y : Label k => p < groupIndex y)).card =
      (Finset.Ico (2 * p) (4 * k + 3)).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hylt := y.isLt
      simp only [Finset.mem_Ico]
      unfold groupIndex at hy
      split_ifs at hy <;> omega
    · intro y₁ _ y₂ _ h
      exact Fin.ext h
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      refine ⟨⟨n, hn.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change p < (if n ≤ 2 * k + 1 then (n + 1) / 2 else (n + 2) / 2)
      split_ifs <;> omega
  rw [hbij, Nat.card_Ico]

/-- The number of chips in groups `≤ p`, for `p ≤ 2k + 2`. -/
theorem card_filter_groupIndex_le {p : ℕ} (hp : p ≤ 2 * k + 2) :
    (Finset.univ.filter (fun y : Label k => groupIndex y ≤ p)).card =
      if p ≤ k then 2 * p + 1
      else if p = 2 * k + 2 then 4 * k + 3
      else 2 * p := by
  by_cases hpk : p ≤ k
  · rw [ite_eq_left hpk]
    have hfilter : Finset.univ.filter (fun y : Label k => groupIndex y ≤ p) =
        Finset.univ.filter (fun y : Label k => groupIndex y < p + 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilter, card_filter_groupIndex_lt (p := p + 1) (by omega)]
    omega
  · rw [ite_eq_right hpk]
    by_cases hpend : p = 2 * k + 2
    · rw [ite_eq_left hpend]
      have hfilter : Finset.univ.filter
            (fun y : Label k => groupIndex y ≤ p) = Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := groupIndex_le y
        omega
      rw [hfilter]
      simp
    · rw [ite_eq_right hpend]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Label k)))
        (fun y => groupIndex y ≤ p)
      have hnot : Finset.univ.filter
            (fun y : Label k => ¬groupIndex y ≤ p) =
          Finset.univ.filter (fun y : Label k => p < groupIndex y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [hnot, card_filter_groupIndex_gt (p := p) (by omega) hp] at hpart
      have huniv : (Finset.univ : Finset (Label k)).card = 4 * k + 3 := by
        simp
      omega

/-- Group sizes: `1` at `p = 0, k + 1, 2k + 2` and `2` elsewhere
(for `p ≤ 2k + 2`). -/
theorem card_filter_groupIndex_eq {p : ℕ} (hp : p ≤ 2 * k + 2) :
    (Finset.univ.filter (fun y : Label k => groupIndex y = p)).card =
      if p = 0 ∨ p = k + 1 ∨ p = 2 * k + 2 then 1 else 2 := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · subst hp0
    have hfilter : Finset.univ.filter (fun y : Label k => groupIndex y = 0) =
        Finset.univ.filter (fun y : Label k => groupIndex y ≤ 0) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilter, card_filter_groupIndex_le (p := 0) (by omega)]
    simp
  · have hfilter : Finset.univ.filter (fun y : Label k => groupIndex y = p) =
        Finset.univ.filter (fun y : Label k => groupIndex y ≤ p) \
          Finset.univ.filter (fun y : Label k => groupIndex y ≤ p - 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      omega
    have hsub : Finset.univ.filter (fun y : Label k => groupIndex y ≤ p - 1) ⊆
        Finset.univ.filter (fun y : Label k => groupIndex y ≤ p) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      omega
    rw [hfilter, Finset.card_sdiff_of_subset hsub,
      card_filter_groupIndex_le hp,
      card_filter_groupIndex_le (p := p - 1) (by omega)]
    split_ifs <;> omega

/-! ## Final sites and final counts -/

theorem finalSite_mono {p q : ℕ} (h : p ≤ q) :
    finalSite k p ≤ finalSite k q := by
  unfold finalSite
  omega

theorem finalSite_middle : finalSite k (k + 1) = 0 := by
  unfold finalSite
  push_cast
  ring

theorem finalSite_eq_zero_iff {p : ℕ} : finalSite k p = 0 ↔ p = k + 1 := by
  unfold finalSite
  constructor <;> intro h <;> omega

theorem finalCount_zero : finalCount k 0 = 1 := by
  simp [finalCount]

theorem finalCount_neg : finalCount k (-(k : ℤ) - 1) = 1 := by
  unfold finalCount
  have h1 : (-(k : ℤ) - 1).natAbs = k + 1 := by
    rw [show -(k : ℤ) - 1 = -(((k + 1 : ℕ) : ℤ)) by push_cast; ring,
      Int.natAbs_neg, Int.natAbs_natCast]
  simp [h1]

theorem finalCount_pos : finalCount k ((k : ℤ) + 1) = 1 := by
  unfold finalCount
  have h1 : ((k : ℤ) + 1).natAbs = k + 1 := by
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
  simp [h1]

/-- Sites strictly between the centre and the ends hold two chips. -/
theorem finalCount_eq_two {i : ℤ} (h0 : 0 < i.natAbs) (hk : i.natAbs ≤ k) :
    finalCount k i = 2 := by
  unfold finalCount
  have hi : i ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  simp [show i.natAbs ≤ k + 1 by omega, hi,
    show i.natAbs ≠ k + 1 by omega]

/-- Summing a function over an integer interval, as a sum over a range. -/
theorem sum_Ico_int (f : ℤ → ℤ) (a b : ℤ) :
    ∑ i ∈ Finset.Ico a b, f i =
      ∑ j ∈ Finset.range (b - a).toNat, f (a + j) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- Occupancy of the sites strictly left of the final site of a left
group `p ≤ k`: the sites `-(k+1), …, p-k-2` hold exactly `2p - 1`
chips (truncated; the interval is empty at `p = 0`).  This equals the
number of chips in groups `< p`. -/
theorem sum_finalCount_Ico_left {p : ℕ} (hp : p ≤ k) :
    ∑ i ∈ Finset.Ico (-(k : ℤ) - 1) ((p : ℤ) - k - 1), finalCount k i =
      ((2 * p - 1 : ℕ) : ℤ) := by
  rw [sum_Ico_int]
  have hlen : ((p : ℤ) - k - 1 - (-(k : ℤ) - 1)).toNat = p := by
    have h : (p : ℤ) - k - 1 - (-(k : ℤ) - 1) = p := by ring
    rw [h, Int.toNat_natCast]
  rw [hlen]
  rcases p with _ | q
  · simp
  · rw [Finset.sum_range_succ']
    have hfirst : finalCount k (-(k : ℤ) - 1 + ((0 : ℕ) : ℤ)) = 1 := by
      simpa using finalCount_neg (k := k)
    rw [hfirst]
    have hrest : ∑ j ∈ Finset.range q,
        finalCount k (-(k : ℤ) - 1 + ((j + 1 : ℕ) : ℤ)) = 2 * q := by
      rw [Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) ?_]
      · rw [Finset.sum_const, Finset.card_range]
        simp
        ring
      · intro j hj
        simp only [Finset.mem_range] at hj
        apply finalCount_eq_two
        · have hcast : ((-(k : ℤ) - 1 + ((j + 1 : ℕ) : ℤ)).natAbs : ℤ) =
              |-(k : ℤ) - 1 + ((j + 1 : ℕ) : ℤ)| := Int.natCast_natAbs _
          have hj' : (j : ℤ) < q := by exact_mod_cast hj
          have hq : (q : ℤ) + 1 ≤ k := by exact_mod_cast hp
          omega
        · have hcast : ((-(k : ℤ) - 1 + ((j + 1 : ℕ) : ℤ)).natAbs : ℤ) =
              |-(k : ℤ) - 1 + ((j + 1 : ℕ) : ℤ)| := Int.natCast_natAbs _
          have hj' : (j : ℤ) < q := by exact_mod_cast hj
          have hq : (q : ℤ) + 1 ≤ k := by exact_mod_cast hp
          omega
    rw [hrest]
    have hnat : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
    rw [hnat]
    push_cast
    ring

/-- Occupancy of the sites strictly right of the final site of a right
group `k + 2 ≤ p ≤ 2k + 2`: the sites `p-k, …, k+1` hold exactly
`4k + 3 - 2p` chips (truncated; the interval is empty at
`p = 2k + 2`).  This equals the number of chips in groups `> p`. -/
theorem sum_finalCount_Ico_right {p : ℕ} (hp : k + 2 ≤ p)
    (hp2 : p ≤ 2 * k + 2) :
    ∑ i ∈ Finset.Ico ((p : ℤ) - k) ((k : ℤ) + 2), finalCount k i =
      ((4 * k + 3 - 2 * p : ℕ) : ℤ) := by
  rw [sum_Ico_int]
  have hlen : ((k : ℤ) + 2 - ((p : ℤ) - k)).toNat = 2 * k + 2 - p := by
    have h : (k : ℤ) + 2 - ((p : ℤ) - k) = ((2 * k + 2 - p : ℕ) : ℤ) := by
      omega
    rw [h, Int.toNat_natCast]
  rw [hlen]
  rcases Nat.eq_zero_or_pos (2 * k + 2 - p) with hd | hd
  · rw [hd]
    simp only [Finset.range_zero, Finset.sum_empty]
    have hnat : 4 * k + 3 - 2 * p = 0 := by omega
    rw [hnat]
    simp
  · obtain ⟨e, he⟩ : ∃ e, 2 * k + 2 - p = e + 1 := ⟨2 * k + 2 - p - 1, by omega⟩
    rw [he, Finset.sum_range_succ]
    have hpe : p + e = 2 * k + 1 := by omega
    have hlast : finalCount k ((p : ℤ) - k + (e : ℤ)) = 1 := by
      have hsite : (p : ℤ) - k + (e : ℤ) = (k : ℤ) + 1 := by
        have hpe' : (p : ℤ) + e = 2 * k + 1 := by exact_mod_cast hpe
        omega
      rw [hsite]
      exact finalCount_pos
    rw [hlast]
    have hrest : ∑ j ∈ Finset.range e,
        finalCount k ((p : ℤ) - k + (j : ℤ)) = 2 * e := by
      rw [Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) ?_]
      · rw [Finset.sum_const, Finset.card_range]
        simp
        ring
      · intro j hj
        simp only [Finset.mem_range] at hj
        apply finalCount_eq_two
        · have hcast : (((p : ℤ) - k + (j : ℤ)).natAbs : ℤ) =
              |(p : ℤ) - k + (j : ℤ)| := Int.natCast_natAbs _
          have hj' : (j : ℤ) < e := by exact_mod_cast hj
          have hp' : (k : ℤ) + 2 ≤ p := by exact_mod_cast hp
          omega
        · have hcast : (((p : ℤ) - k + (j : ℤ)).natAbs : ℤ) =
              |(p : ℤ) - k + (j : ℤ)| := Int.natCast_natAbs _
          have hj' : (j : ℤ) < e := by exact_mod_cast hj
          have hp' : (k : ℤ) + 2 ≤ p := by exact_mod_cast hp
          have hpe' : (p : ℤ) + e = 2 * k + 1 := by exact_mod_cast hpe
          omega
    rw [hrest]
    have hnat : 4 * k + 3 - 2 * p = 2 * e + 1 := by omega
    rw [hnat]
    push_cast
    ring

/-- Counting chips by site over a finite set of sites. -/
theorem card_filter_pos_mem (pos : Label k → ℤ) (s : Finset ℤ) :
    ((Finset.univ.filter (fun x => pos x ∈ s)).card : ℤ) =
      ∑ i ∈ s, MoveSeq.count pos i := by
  rw [Finset.card_filter]
  push_cast
  simp only [MoveSeq.count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq s (pos x) (fun _ => (1 : ℤ))]

namespace MoveSeq

variable (S : MoveSeq k)

/-- Terminal positions lie in `[-(k+1), k+1]`. -/
theorem neg_le_pos_terminal (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (x : Label k) : -(k : ℤ) - 1 ≤ S.pos S.T x := by
  by_contra h
  push Not at h
  have hcount := S.count_terminal_eq_finalCount hterm (S.pos S.T x)
  have hfc : finalCount k (S.pos S.T x) = 0 := by
    unfold finalCount
    simp only [show ¬(S.pos S.T x).natAbs ≤ k + 1 from by
      have hcast : ((S.pos S.T x).natAbs : ℤ) = |S.pos S.T x| :=
        Int.natCast_natAbs _
      omega, ite_false]
  rw [hfc] at hcount
  have h1 := one_le_count_of_pos_eq (pos := S.pos S.T) (x := x) rfl
  omega

theorem pos_terminal_le (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (x : Label k) : S.pos S.T x ≤ (k : ℤ) + 1 := by
  by_contra h
  push Not at h
  have hcount := S.count_terminal_eq_finalCount hterm (S.pos S.T x)
  have hfc : finalCount k (S.pos S.T x) = 0 := by
    unfold finalCount
    simp only [show ¬(S.pos S.T x).natAbs ≤ k + 1 from by
      have hcast : ((S.pos S.T x).natAbs : ℤ) = |S.pos S.T x| :=
        Int.natCast_natAbs _
      omega, ite_false]
  rw [hfc] at hcount
  have h1 := one_le_count_of_pos_eq (pos := S.pos S.T) (x := x) rfl
  omega

/-- A non-middle chip ends exactly at the final site of its group,
assuming terminality and the one-sided bounds `hleft`/`hright`.
Counting: if a left chip ended strictly left of its final site, it and
the chips in smaller groups would exceed the exact occupancy of the
sites strictly left of that final site; dually on the right. -/
theorem pos_terminal_eq_finalSite_of_bounds_of_ne_middle
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hleft : ∀ x, groupIndex x ≤ k →
      S.pos S.T x ≤ finalSite k (groupIndex x))
    (hright : ∀ x, k + 2 ≤ groupIndex x →
      finalSite k (groupIndex x) ≤ S.pos S.T x)
    {x : Label k} (hx : groupIndex x ≠ k + 1) :
    S.pos S.T x = finalSite k (groupIndex x) := by
  set p := groupIndex x with hp
  have hp_le : p ≤ 2 * k + 2 := groupIndex_le x
  rcases lt_or_gt_of_ne hx with hpm | hpm
  · -- Left group `p ≤ k`.
    have hpk : p ≤ k := by omega
    have hle := hleft x (by omega)
    rw [← hp] at hle
    by_contra hne
    have hlt : S.pos S.T x ≤ finalSite k p - 1 := by omega
    -- The chips in groups `< p`, together with `x`, lie strictly left
    -- of `finalSite k p`.
    have hsub : insert x
        (Finset.univ.filter (fun y : Label k => groupIndex y < p)) ⊆
        Finset.univ.filter (fun y => S.pos S.T y ≤ finalSite k p - 1) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy ⊢
      rcases hy with rfl | hy
      · exact hlt
      · have hyb := hleft y (by omega)
        have hfin : finalSite k (groupIndex y) ≤ finalSite k p - 1 := by
          unfold finalSite
          omega
        omega
    have hcard1 : 2 * p - 1 + 1 ≤
        (Finset.univ.filter
          (fun y => S.pos S.T y ≤ finalSite k p - 1)).card := by
      have h1 := Finset.card_le_card hsub
      have h2 : (insert x
          (Finset.univ.filter (fun y : Label k => groupIndex y < p))).card =
          2 * p - 1 + 1 := by
        rw [Finset.card_insert_of_notMem,
          card_filter_groupIndex_lt (p := p) (by omega)]
        simp [hp]
      omega
    -- But those sites hold exactly `2p - 1` chips.
    have hcard2 : (Finset.univ.filter
        (fun y => S.pos S.T y ≤ finalSite k p - 1)).card = 2 * p - 1 := by
      have hfilter : Finset.univ.filter
            (fun y => S.pos S.T y ≤ finalSite k p - 1) =
          Finset.univ.filter (fun y => S.pos S.T y ∈
            Finset.Ico (-(k : ℤ) - 1) (finalSite k p)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · intro h
          exact ⟨S.neg_le_pos_terminal hterm y, by omega⟩
        · intro h
          omega
      have hsum := card_filter_pos_mem (S.pos S.T)
        (Finset.Ico (-(k : ℤ) - 1) (finalSite k p))
      rw [← hfilter] at hsum
      have hsum2 : ∑ i ∈ Finset.Ico (-(k : ℤ) - 1) (finalSite k p),
          count (S.pos S.T) i = ((2 * p - 1 : ℕ) : ℤ) := by
        rw [Finset.sum_congr rfl (g := finalCount k)
          (fun i _ => S.count_terminal_eq_finalCount hterm i)]
        have hup : finalSite k p = (p : ℤ) - k - 1 := by
          unfold finalSite
          ring
        rw [hup]
        exact sum_finalCount_Ico_left hpk
      rw [hsum2] at hsum
      exact_mod_cast hsum
    omega
  · -- Right group `p ≥ k + 2`.
    have hpk : k + 2 ≤ p := by omega
    have hge := hright x (by omega)
    rw [← hp] at hge
    by_contra hne
    have hgt : finalSite k p + 1 ≤ S.pos S.T x := by omega
    -- The chips in groups `> p`, together with `x`, lie strictly right
    -- of `finalSite k p`.
    have hsub : insert x
        (Finset.univ.filter (fun y : Label k => p < groupIndex y)) ⊆
        Finset.univ.filter (fun y => finalSite k p + 1 ≤ S.pos S.T y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy ⊢
      rcases hy with rfl | hy
      · exact hgt
      · have hyb := hright y (by omega)
        have hfin : finalSite k p + 1 ≤ finalSite k (groupIndex y) := by
          unfold finalSite
          omega
        omega
    have hcard1 : 4 * k + 3 - 2 * p + 1 ≤
        (Finset.univ.filter
          (fun y => finalSite k p + 1 ≤ S.pos S.T y)).card := by
      have h1 := Finset.card_le_card hsub
      have h2 : (insert x
          (Finset.univ.filter (fun y : Label k => p < groupIndex y))).card =
          4 * k + 3 - 2 * p + 1 := by
        rw [Finset.card_insert_of_notMem,
          card_filter_groupIndex_gt (p := p) (by omega) hp_le]
        simp [hp]
      omega
    -- But those sites hold exactly `4k + 3 - 2p` chips.
    have hcard2 : (Finset.univ.filter
        (fun y => finalSite k p + 1 ≤ S.pos S.T y)).card =
        4 * k + 3 - 2 * p := by
      have hfilter : Finset.univ.filter
            (fun y => finalSite k p + 1 ≤ S.pos S.T y) =
          Finset.univ.filter (fun y => S.pos S.T y ∈
            Finset.Ico (finalSite k p + 1) ((k : ℤ) + 2)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · intro h
          have := S.pos_terminal_le hterm y
          omega
        · intro h
          exact h.1
      have hsum := card_filter_pos_mem (S.pos S.T)
        (Finset.Ico (finalSite k p + 1) ((k : ℤ) + 2))
      rw [← hfilter] at hsum
      have hsum2 : ∑ i ∈ Finset.Ico (finalSite k p + 1) ((k : ℤ) + 2),
          count (S.pos S.T) i = ((4 * k + 3 - 2 * p : ℕ) : ℤ) := by
        rw [Finset.sum_congr rfl (g := finalCount k)
          (fun i _ => S.count_terminal_eq_finalCount hterm i)]
        have hlow : finalSite k p + 1 = (p : ℤ) - k := by
          unfold finalSite
          ring
        rw [hlow]
        exact sum_finalCount_Ico_right hpk hp_le
      rw [hsum2] at hsum
      exact_mod_cast hsum
    omega

/-- Every chip ends at the final site of its group, assuming
terminality and the one-sided bounds `hleft`/`hright`.  The middle
chip is forced to `0` by elimination: every other chip ends at a
nonzero site, and site `0` holds exactly one chip. -/
theorem pos_terminal_eq_finalSite_of_bounds
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hleft : ∀ x, groupIndex x ≤ k →
      S.pos S.T x ≤ finalSite k (groupIndex x))
    (hright : ∀ x, k + 2 ≤ groupIndex x →
      finalSite k (groupIndex x) ≤ S.pos S.T x)
    (x : Label k) :
    S.pos S.T x = finalSite k (groupIndex x) := by
  by_cases hx : groupIndex x = k + 1
  · have hgoal : finalSite k (groupIndex x) = 0 := by
      rw [hx]
      exact finalSite_middle
    rw [hgoal]
    by_contra hne
    have hcount := S.count_terminal_eq_finalCount hterm 0
    rw [finalCount_zero] at hcount
    have hzero : count (S.pos S.T) 0 = 0 := by
      apply count_eq_zero_of_forall_ne
      intro y
      by_cases hy : groupIndex y = k + 1
      · have hyx : y = x := by
          apply Fin.ext
          have h1 := groupIndex_eq_middle_iff.mp hy
          have h2 := groupIndex_eq_middle_iff.mp hx
          omega
        rw [hyx]
        exact hne
      · have hypos := S.pos_terminal_eq_finalSite_of_bounds_of_ne_middle
          hterm hleft hright hy
        rw [hypos]
        intro h0
        exact hy (finalSite_eq_zero_iff.mp h0)
    omega
  · exact S.pos_terminal_eq_finalSite_of_bounds_of_ne_middle
      hterm hleft hright hx

/-- The middle chip `2k + 1` (0-based label value) ends at `0`. -/
theorem pos_terminal_middle_of_bounds
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hleft : ∀ x, groupIndex x ≤ k →
      S.pos S.T x ≤ finalSite k (groupIndex x))
    (hright : ∀ x, k + 2 ≤ groupIndex x →
      finalSite k (groupIndex x) ≤ S.pos S.T x)
    {x : Label k} (hx : x.val = 2 * k + 1) :
    S.pos S.T x = 0 := by
  have h := S.pos_terminal_eq_finalSite_of_bounds hterm hleft hright x
  have hg : groupIndex x = k + 1 := groupIndex_eq_middle_iff.mpr hx
  rw [hg, finalSite_middle] at h
  exact h

/-- The terminal arrangement is weakly sorted. -/
theorem pos_terminal_sorted_of_bounds
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (hleft : ∀ x, groupIndex x ≤ k →
      S.pos S.T x ≤ finalSite k (groupIndex x))
    (hright : ∀ x, k + 2 ≤ groupIndex x →
      finalSite k (groupIndex x) ≤ S.pos S.T x) :
    ∀ x y : Label k, x ≤ y → S.pos S.T x ≤ S.pos S.T y := by
  intro x y hxy
  rw [S.pos_terminal_eq_finalSite_of_bounds hterm hleft hright x,
    S.pos_terminal_eq_finalSite_of_bounds hterm hleft hright y]
  exact finalSite_mono (groupIndex_mono hxy)

end MoveSeq

/-- **OPAC-006 from the one-sided bounds**: with `4k + 3` labelled
chips at the origin, every terminal configuration (at most two chips
at every site, so no three-chip move is possible) satisfying the
one-sided bounds `hleft`/`hright` — supplied by `Bounds.lean` — is
the same weakly sorted arrangement: group `p` at site
`finalSite k p = p - (k + 1)` for `p = 0, …, 2k + 2`, with the middle
chip `2k + 1` at `0`.  Termination is `MoveSeq.length_le`. -/
theorem opac006_of_bounds (S : MoveSeq k)
    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 2)
    (hleft : ∀ x, groupIndex x ≤ k →
      S.pos S.T x ≤ finalSite k (groupIndex x))
    (hright : ∀ x, k + 2 ≤ groupIndex x →
      finalSite k (groupIndex x) ≤ S.pos S.T x) :
    (∀ x, S.pos S.T x = finalSite k (groupIndex x)) ∧
    ∀ x y : Label k, x ≤ y → S.pos S.T x ≤ S.pos S.T y :=
  ⟨fun x => S.pos_terminal_eq_finalSite_of_bounds hterm hleft hright x,
    S.pos_terminal_sorted_of_bounds hterm hleft hright⟩

end ChipFiring
