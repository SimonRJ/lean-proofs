module

public import ChipFiring.Grid

@[expose] public section

/-!
# Position bounds for pairs of chips

Chips form pairs `p = 0, …, 2m - 1` (chips `2p, 2p + 1`).  The diamond
moves `τ(x, m - p - 1)` (`x < m`) successively force pair `p < m` left:
after `c` of them have occurred, both chips of pair `p` are at sites
`≤ p - c`.  Dually, pair `p ≥ m` is forced right by the diamond moves
`τ(p - m, y)`.  This is Klivans–Liscio Lemmas 2.8–2.9 specialised to
`r = 2`, organised as a single invariant.
-/

namespace ChipFiring

variable {m : ℕ}

theorem pairIndex_lt {x : Label m} : pairIndex x < 2 * m := by
  unfold pairIndex
  have := x.isLt
  omega

theorem pairIndex_le_of_le {x y : Label m} (h : x ≤ y) :
    pairIndex x ≤ pairIndex y := by
  unfold pairIndex
  exact Nat.div_le_div_right h

theorem val_eq_of_pairIndex {x : Label m} {p : ℕ} (h : pairIndex x = p) :
    x.val = 2 * p ∨ x.val = 2 * p + 1 := by
  unfold pairIndex at h
  omega

/-- Of two distinct chips smaller than `x`, at least one is in a strictly
smaller pair. -/
theorem exists_pairIndex_lt_of_two_smaller {x y z : Label m} {p : ℕ}
    (hx : pairIndex x = p) (hy : y < x) (hz : z < x) (hyz : y ≠ z) :
    pairIndex y < p ∨ pairIndex z < p := by
  by_contra h
  push Not at h
  have hpy : pairIndex y = p := by
    have := pairIndex_le_of_le hy.le
    omega
  have hpz : pairIndex z = p := by
    have := pairIndex_le_of_le hz.le
    omega
  have hyv : y.val < x.val := hy
  have hzv : z.val < x.val := hz
  rcases val_eq_of_pairIndex hx with hx1 | hx1 <;>
    rcases val_eq_of_pairIndex hpy with hy1 | hy1 <;>
    rcases val_eq_of_pairIndex hpz with hz1 | hz1 <;>
    first | omega | exact absurd (Fin.ext (by omega)) hyz

/-- Of two distinct chips larger than `x`, at least one is in a strictly
larger pair. -/
theorem exists_pairIndex_gt_of_two_larger {x y z : Label m} {p : ℕ}
    (hx : pairIndex x = p) (hy : x < y) (hz : x < z) (hyz : y ≠ z) :
    p < pairIndex y ∨ p < pairIndex z := by
  by_contra h
  push Not at h
  have hpy : pairIndex y = p := by
    have := pairIndex_le_of_le hy.le
    omega
  have hpz : pairIndex z = p := by
    have := pairIndex_le_of_le hz.le
    omega
  have hyv : x.val < y.val := hy
  have hzv : x.val < z.val := hz
  rcases val_eq_of_pairIndex hx with hx1 | hx1 <;>
    rcases val_eq_of_pairIndex hpy with hy1 | hy1 <;>
    rcases val_eq_of_pairIndex hpz with hz1 | hz1 <;>
    first | omega | exact absurd (Fin.ext (by omega)) hyz

namespace MoveSeq

variable (S : MoveSeq m) (hterm : ∀ i, count (S.pos S.T) i ≤ 3)

/-- Number of diamond moves forcing pair `p < m` left that have occurred
before time `t`. -/
noncomputable def countNeg (p t : ℕ) : ℕ :=
  ((Finset.range m).filter
    (fun x => S.diamondTime hterm x (m - p - 1) < t)).card

/-- Number of diamond moves forcing pair `p ≥ m` right that have occurred
before time `t`. -/
noncomputable def countPos (p t : ℕ) : ℕ :=
  ((Finset.range m).filter
    (fun y => S.diamondTime hterm (p - m) y < t)).card

theorem countNeg_zero (p : ℕ) : S.countNeg hterm p 0 = 0 := by
  unfold countNeg
  simp

theorem countPos_zero (p : ℕ) : S.countPos hterm p 0 = 0 := by
  unfold countPos
  simp

theorem countNeg_le (p t : ℕ) : S.countNeg hterm p t ≤ m := by
  unfold countNeg
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

theorem countPos_le (p t : ℕ) : S.countPos hterm p t ≤ m := by
  unfold countPos
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

theorem countNeg_terminal {p : ℕ} (hp : p < m) :
    S.countNeg hterm p S.T = m := by
  unfold countNeg
  rw [Finset.filter_true_of_mem]
  · exact Finset.card_range m
  · intro x hx
    rw [Finset.mem_range] at hx
    exact S.diamondTime_lt hterm hx (by omega)

theorem countPos_terminal {p : ℕ} (hp1 : m ≤ p) (hp2 : p < 2 * m) :
    S.countPos hterm p S.T = m := by
  unfold countPos
  rw [Finset.filter_true_of_mem]
  · exact Finset.card_range m
  · intro y hy
    rw [Finset.mem_range] at hy
    exact S.diamondTime_lt hterm (by omega) hy

/-- Smaller pairs have at least as many forcing moves already occurred. -/
theorem countNeg_mono_pair {p p' : ℕ} (hp : p < m) (h : p' < p) (t : ℕ) :
    S.countNeg hterm p t ≤ S.countNeg hterm p' t := by
  unfold countNeg
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  refine ⟨hx.1, ?_⟩
  exact (S.diamondTime_lt_of_lt_right hterm (by omega) hx.1 (by omega)).trans hx.2

/-- Larger pairs have at least as many forcing moves already occurred. -/
theorem countPos_mono_pair {p p' : ℕ} (hp1 : m ≤ p) (hp2 : p' < 2 * m)
    (h : p < p') (t : ℕ) :
    S.countPos hterm p t ≤ S.countPos hterm p' t := by
  unfold countPos
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
  refine ⟨hy.1, ?_⟩
  exact (S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) hy.1).trans hy.2

/-- At the moment of a forcing move for pair `p`, exactly `m - 1 - x`
such moves have already occurred. -/
theorem countNeg_at_diamondTime {p x : ℕ} (hp : p < m) (hx : x < m) :
    S.countNeg hterm p (S.diamondTime hterm x (m - p - 1)) = m - 1 - x := by
  unfold countNeg
  have hset : (Finset.range m).filter
        (fun x' => S.diamondTime hterm x' (m - p - 1) <
          S.diamondTime hterm x (m - p - 1)) = Finset.Ico (x + 1) m := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hx'm, hlt⟩
      refine ⟨?_, hx'm⟩
      by_contra hle
      push Not at hle
      rcases Nat.lt_succ_iff_lt_or_eq.mp hle with hlt' | rfl
      · have := S.diamondTime_lt_of_lt_left hterm (y := m - p - 1) hlt' hx (by omega)
        omega
      · exact lt_irrefl _ hlt
    · rintro ⟨hx1, hx'm⟩
      exact ⟨hx'm, S.diamondTime_lt_of_lt_left hterm (by omega) hx'm (by omega)⟩
  rw [hset, Nat.card_Ico]
  omega

theorem countNeg_succ_at_diamondTime {p x : ℕ} (hp : p < m) (hx : x < m) :
    S.countNeg hterm p (S.diamondTime hterm x (m - p - 1) + 1) = m - x := by
  unfold countNeg
  have hset : (Finset.range m).filter
        (fun x' => S.diamondTime hterm x' (m - p - 1) <
          S.diamondTime hterm x (m - p - 1) + 1) = Finset.Ico x m := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hx'm, hlt⟩
      refine ⟨?_, hx'm⟩
      by_contra hle
      push Not at hle
      have := S.diamondTime_lt_of_lt_left hterm (y := m - p - 1) hle hx (by omega)
      omega
    · rintro ⟨hx1, hx'm⟩
      refine ⟨hx'm, ?_⟩
      rcases eq_or_lt_of_le hx1 with rfl | hlt'
      · omega
      · have := S.diamondTime_lt_of_lt_left hterm (y := m - p - 1) hlt' hx'm (by omega)
        omega
  rw [hset, Nat.card_Ico]

theorem countNeg_succ_of_not_diamondTime {p t : ℕ}
    (h : ∀ x, x < m → S.diamondTime hterm x (m - p - 1) ≠ t) :
    S.countNeg hterm p (t + 1) = S.countNeg hterm p t := by
  unfold countNeg
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hxm, hlt⟩
    refine ⟨hxm, ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
    · exact absurd heq (h x hxm)
    · exact hlt'
  · rintro ⟨hxm, hlt⟩
    exact ⟨hxm, by omega⟩

/-- At a forcing move for pair `p`, every smaller pair already has at
least `m - x` forcing moves occurred. -/
theorem countNeg_ge_at_diamondTime {p p' x : ℕ} (hp : p < m) (hx : x < m)
    (h : p' < p) :
    m - x ≤ S.countNeg hterm p' (S.diamondTime hterm x (m - p - 1)) := by
  unfold countNeg
  have hsub : Finset.Ico x m ⊆ (Finset.range m).filter
      (fun x' => S.diamondTime hterm x' (m - p' - 1) <
        S.diamondTime hterm x (m - p - 1)) := by
    intro x' hx'
    simp only [Finset.mem_Ico] at hx'
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hx'.2, ?_⟩
    have h1 : S.diamondTime hterm x' (m - p' - 1) ≤
        S.diamondTime hterm x (m - p' - 1) := by
      rcases eq_or_lt_of_le hx'.1 with rfl | hlt'
      · exact le_refl _
      · exact (S.diamondTime_lt_of_lt_left hterm (y := m - p' - 1) hlt' hx'.2 (by omega)).le
    have h2 := S.diamondTime_lt_of_lt_right hterm (x := x)
      (y := m - p - 1) (y' := m - p' - 1) (by omega) hx (by omega)
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  exact this

theorem countPos_at_diamondTime {p y : ℕ} (hp1 : m ≤ p) (hp2 : p < 2 * m)
    (hy : y < m) :
    S.countPos hterm p (S.diamondTime hterm (p - m) y) = m - 1 - y := by
  unfold countPos
  have hset : (Finset.range m).filter
        (fun y' => S.diamondTime hterm (p - m) y' <
          S.diamondTime hterm (p - m) y) = Finset.Ico (y + 1) m := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hy'm, hlt⟩
      refine ⟨?_, hy'm⟩
      by_contra hle
      push Not at hle
      rcases Nat.lt_succ_iff_lt_or_eq.mp hle with hlt' | rfl
      · have := S.diamondTime_lt_of_lt_right hterm (x := p - m) hlt' (by omega) hy
        omega
      · exact lt_irrefl _ hlt
    · rintro ⟨hy1, hy'm⟩
      exact ⟨hy'm, S.diamondTime_lt_of_lt_right hterm (by omega) (by omega) hy'm⟩
  rw [hset, Nat.card_Ico]
  omega

theorem countPos_succ_at_diamondTime {p y : ℕ} (hp1 : m ≤ p) (hp2 : p < 2 * m)
    (hy : y < m) :
    S.countPos hterm p (S.diamondTime hterm (p - m) y + 1) = m - y := by
  unfold countPos
  have hset : (Finset.range m).filter
        (fun y' => S.diamondTime hterm (p - m) y' <
          S.diamondTime hterm (p - m) y + 1) = Finset.Ico y m := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hy'm, hlt⟩
      refine ⟨?_, hy'm⟩
      by_contra hle
      push Not at hle
      have := S.diamondTime_lt_of_lt_right hterm (x := p - m) hle (by omega) hy
      omega
    · rintro ⟨hy1, hy'm⟩
      refine ⟨hy'm, ?_⟩
      rcases eq_or_lt_of_le hy1 with rfl | hlt'
      · omega
      · have := S.diamondTime_lt_of_lt_right hterm (x := p - m) hlt' (by omega) hy'm
        omega
  rw [hset, Nat.card_Ico]

theorem countPos_succ_of_not_diamondTime {p t : ℕ}
    (h : ∀ y, y < m → S.diamondTime hterm (p - m) y ≠ t) :
    S.countPos hterm p (t + 1) = S.countPos hterm p t := by
  unfold countPos
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hym, hlt⟩
    refine ⟨hym, ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
    · exact absurd heq (h y hym)
    · exact hlt'
  · rintro ⟨hym, hlt⟩
    exact ⟨hym, by omega⟩

theorem countPos_ge_at_diamondTime {p p' y : ℕ} (hp1 : m ≤ p)
    (hp2 : p' < 2 * m) (hy : y < m) (h : p < p') :
    m - y ≤ S.countPos hterm p' (S.diamondTime hterm (p - m) y) := by
  unfold countPos
  have hsub : Finset.Ico y m ⊆ (Finset.range m).filter
      (fun y' => S.diamondTime hterm (p' - m) y' <
        S.diamondTime hterm (p - m) y) := by
    intro y' hy'
    simp only [Finset.mem_Ico] at hy'
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hy'.2, ?_⟩
    have h1 : S.diamondTime hterm (p' - m) y' ≤
        S.diamondTime hterm (p' - m) y := by
      rcases eq_or_lt_of_le hy'.1 with rfl | hlt'
      · exact le_refl _
      · exact (S.diamondTime_lt_of_lt_right hterm (x := p' - m) hlt' (by omega) hy'.2).le
    have h2 := S.diamondTime_lt_of_lt_left hterm (y := y)
      (x := p - m) (x' := p' - m) (by omega) (by omega) hy
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  exact this

/-- A chip not at the firing site does not move. -/
theorem pos_succ_eq_of_pos_ne_site {t : ℕ} (ht : t < S.T) {x : Label m}
    (h : S.pos t x ≠ S.site t) : S.pos (t + 1) x = S.pos t x := by
  obtain ⟨-, -, -, ha, hb, hc, hd, -⟩ := S.step t ht
  apply S.pos_succ_of_not_mem ht
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact h ha
  · exact h hb
  · exact h hc
  · exact h hd

/-- If exactly four chips are at the firing site, every chip there is
fired. -/
theorem mem_quad_of_count_eq_four {t : ℕ} (ht : t < S.T) {x : Label m}
    (hcount : count (S.pos t) (S.site t) = 4) (hx : S.pos t x = S.site t) :
    x = S.a t ∨ x = S.b t ∨ x = S.c t ∨ x = S.d t := by
  obtain ⟨h1, h2, h3, ha, hb, hc, hd, -⟩ := S.step t ht
  have hsub : ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m)) ⊆
      Finset.univ.filter (fun y => S.pos t y = S.site t) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({S.a t, S.b t, S.c t, S.d t} : Finset (Label m)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt h3]
    · simp [ne_of_lt h2, ne_of_lt (h2.trans h3)]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2), ne_of_lt (h1.trans (h2.trans h3))]
  have hfilter : (Finset.univ.filter (fun y => S.pos t y = S.site t)).card = 4 := by
    have := hcount
    rw [count_eq_card] at this
    exact_mod_cast this
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hfilter])
  have hxmem : x ∈ Finset.univ.filter (fun y => S.pos t y = S.site t) := by
    simp [hx]
  rw [← heq] at hxmem
  simpa using hxmem

/-- Position bound for pairs `p < m`: both chips stay at sites
`≤ p - countNeg p t`. -/
theorem pos_le_of_pairIndex_lt {p : ℕ} (hp : p < m) {x : Label m}
    (hx : pairIndex x = p) {t : ℕ} (ht : t ≤ S.T) :
    S.pos t x ≤ (p : ℤ) - S.countNeg hterm p t := by
  -- Strong induction on `p`, then induction on `t`.
  have key : ∀ p, p < m → ∀ x : Label m, pairIndex x = p →
      ∀ t, t ≤ S.T → S.pos t x ≤ (p : ℤ) - S.countNeg hterm p t := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ihp =>
      intro hp x hx t
      induction t with
      | zero =>
        intro _
        rw [S.start, S.countNeg_zero]
        simp
      | succ t iht =>
        intro ht
        have htT : t < S.T := by omega
        have ih := iht (by omega)
        by_cases hred : ∃ x₀, x₀ < m ∧ S.diamondTime hterm x₀ (m - p - 1) = t
        · obtain ⟨x₀, hx₀, hτ⟩ := hred
          have hsite : S.site t = (x₀ : ℤ) + p - m + 1 := by
            have h := S.diamondTime_site hterm hx₀ (show m - p - 1 < m by omega)
            rw [hτ] at h
            rw [h]
            
            omega
          have hcount4 : count (S.pos t) (S.site t) = 4 := by
            have h := (S.diamond_grid hterm hx₀
              (show m - p - 1 < m by omega)).1
            rw [hτ] at h
            have hsite' : ((x₀ : ℤ) - (m - p - 1 : ℕ)) = S.site t := by
              rw [hsite]; omega
            rwa [hsite'] at h
          have hcountNeg : S.countNeg hterm p t = m - 1 - x₀ := by
            have h := S.countNeg_at_diamondTime hterm hp hx₀
            rwa [hτ] at h
          have hcountNeg' : S.countNeg hterm p (t + 1) = m - x₀ := by
            have h := S.countNeg_succ_at_diamondTime hterm hp hx₀
            rwa [hτ] at h
          rw [hcountNeg] at ih
          rw [hcountNeg']
          -- Bound before: `pos t x ≤ site t`; bound after: `site t - 1`.
          have hbound : (p : ℤ) - (m - x₀ : ℕ) = S.site t - 1 := by
            rw [hsite]; omega
          rw [hbound]
          by_cases hxsite : S.pos t x = S.site t
          · -- `x` is fired and must move left.
            rcases S.mem_quad_of_count_eq_four htT hcount4 hxsite with
              rfl | rfl | rfl | rfl
            · rw [S.pos_succ_a htT]
            · rw [S.pos_succ_b htT]
            · -- `x = c t` moving right leads to a smaller-pair chip at the site.
              exfalso
              have hmove : S.pos (t + 1) (S.c t) = S.pos t (S.c t) + 1 := by
                rw [S.pos_succ_c htT]
                obtain ⟨-, -, -, -, -, hc, -, -⟩ := S.step t htT
                rw [hc]
              obtain ⟨-, y, z, hy, hz, hyz, hypos, hzpos⟩ :=
                S.exists_smaller_of_pos_succ_eq_add_one htT hmove
              rcases exists_pairIndex_lt_of_two_smaller hx hy hz hyz with
                hpy | hpz
              · have hboundy := ihp (pairIndex y) hpy (by omega) y rfl t (by omega)
                have hge := S.countNeg_ge_at_diamondTime hterm hp hx₀ hpy
                rw [hτ] at hge
                rw [hypos, hsite] at hboundy
                omega
              · have hboundz := ihp (pairIndex z) hpz (by omega) z rfl t (by omega)
                have hge := S.countNeg_ge_at_diamondTime hterm hp hx₀ hpz
                rw [hτ] at hge
                rw [hzpos, hsite] at hboundz
                omega
            · exfalso
              have hmove : S.pos (t + 1) (S.d t) = S.pos t (S.d t) + 1 := by
                rw [S.pos_succ_d htT]
                obtain ⟨-, -, -, -, -, -, hd, -⟩ := S.step t htT
                rw [hd]
              obtain ⟨-, y, z, hy, hz, hyz, hypos, hzpos⟩ :=
                S.exists_smaller_of_pos_succ_eq_add_one htT hmove
              rcases exists_pairIndex_lt_of_two_smaller hx hy hz hyz with
                hpy | hpz
              · have hboundy := ihp (pairIndex y) hpy (by omega) y rfl t (by omega)
                have hge := S.countNeg_ge_at_diamondTime hterm hp hx₀ hpy
                rw [hτ] at hge
                rw [hypos, hsite] at hboundy
                omega
              · have hboundz := ihp (pairIndex z) hpz (by omega) z rfl t (by omega)
                have hge := S.countNeg_ge_at_diamondTime hterm hp hx₀ hpz
                rw [hτ] at hge
                rw [hzpos, hsite] at hboundz
                omega
          · rw [S.pos_succ_eq_of_pos_ne_site htT hxsite]
            have : S.pos t x ≤ S.site t - 1 := by
              have h1 : S.pos t x ≤ S.site t := by
                rw [hsite] at *
                omega
              omega
            exact this
        · have hcountNeg' : S.countNeg hterm p (t + 1) = S.countNeg hterm p t :=
            S.countNeg_succ_of_not_diamondTime hterm
              (fun x₀ hx₀ hτ => hred ⟨x₀, hx₀, hτ⟩)
          rw [hcountNeg']
          rcases S.pos_succ_cases htT x with h | h | h
          · rw [h]; exact ih
          · rw [h]; omega
          · -- Moving right: must start strictly below the bound.
            obtain ⟨hxsite, y, z, hy, hz, hyz, hypos, hzpos⟩ :=
              S.exists_smaller_of_pos_succ_eq_add_one htT h
            have hlt : S.pos t x < (p : ℤ) - S.countNeg hterm p t := by
              by_contra hge
              push Not at hge
              have heq : S.pos t x = (p : ℤ) - S.countNeg hterm p t := by omega
              rcases exists_pairIndex_lt_of_two_smaller hx hy hz hyz with
                hpy | hpz
              · have hboundy := ihp (pairIndex y) hpy (by omega) y rfl t (by omega)
                have hmono := S.countNeg_mono_pair hterm hp hpy t
                rw [hypos, ← hxsite, heq] at hboundy
                omega
              · have hboundz := ihp (pairIndex z) hpz (by omega) z rfl t (by omega)
                have hmono := S.countNeg_mono_pair hterm hp hpz t
                rw [hzpos, ← hxsite, heq] at hboundz
                omega
            rw [h]
            omega
  exact key p hp x hx t ht

/-- Position bound for pairs `p ≥ m`: both chips stay at sites
`≥ p - 2m + 1 + countPos p t`. -/
theorem pos_ge_of_pairIndex_ge {p : ℕ} (hp1 : m ≤ p) (hp2 : p < 2 * m)
    {x : Label m} (hx : pairIndex x = p) {t : ℕ} (ht : t ≤ S.T) :
    (p : ℤ) - 2 * m + 1 + S.countPos hterm p t ≤ S.pos t x := by
  have key : ∀ k p, m ≤ p → p < 2 * m → 2 * m - 1 - p = k →
      ∀ x : Label m, pairIndex x = p →
      ∀ t, t ≤ S.T →
      (p : ℤ) - 2 * m + 1 + S.countPos hterm p t ≤ S.pos t x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro p hp1 hp2 hk x hx t
      induction t with
      | zero =>
        intro _
        rw [S.start, S.countPos_zero]
        simp
        omega
      | succ t iht =>
        intro ht
        have htT : t < S.T := by omega
        have ih := iht (by omega)
        by_cases hred : ∃ y₀, y₀ < m ∧ S.diamondTime hterm (p - m) y₀ = t
        · obtain ⟨y₀, hy₀, hτ⟩ := hred
          have hsite : S.site t = (p : ℤ) - m - y₀ := by
            have h := S.diamondTime_site hterm (show p - m < m by omega) hy₀
            rw [hτ] at h
            rw [h]
            
            omega
          have hcount4 : count (S.pos t) (S.site t) = 4 := by
            have h := (S.diamond_grid hterm (show p - m < m by omega) hy₀).1
            rw [hτ] at h
            have hsite' : (((p - m : ℕ) : ℤ) - y₀) = S.site t := by
              rw [hsite]; omega
            rwa [hsite'] at h
          have hcountPos : S.countPos hterm p t = m - 1 - y₀ := by
            have h := S.countPos_at_diamondTime hterm hp1 hp2 hy₀
            rwa [hτ] at h
          have hcountPos' : S.countPos hterm p (t + 1) = m - y₀ := by
            have h := S.countPos_succ_at_diamondTime hterm hp1 hp2 hy₀
            rwa [hτ] at h
          rw [hcountPos] at ih
          rw [hcountPos']
          have hbound : (p : ℤ) - 2 * m + 1 + (m - y₀ : ℕ) = S.site t + 1 := by
            rw [hsite]; omega
          rw [hbound]
          by_cases hxsite : S.pos t x = S.site t
          · rcases S.mem_quad_of_count_eq_four htT hcount4 hxsite with
              rfl | rfl | rfl | rfl
            · exfalso
              have hmove : S.pos (t + 1) (S.a t) = S.pos t (S.a t) - 1 := by
                rw [S.pos_succ_a htT]
                obtain ⟨-, -, -, ha, -, -, -, -⟩ := S.step t htT
                rw [ha]
              obtain ⟨-, y, z, hy, hz, hyz, hypos, hzpos⟩ :=
                S.exists_larger_of_pos_succ_eq_sub_one htT hmove
              rcases exists_pairIndex_gt_of_two_larger hx hy hz hyz with
                hpy | hpz
              · have hy_lt : pairIndex y < 2 * m := pairIndex_lt
                have hboundy := ihk (2 * m - 1 - pairIndex y) (by omega)
                  (pairIndex y) (by omega) pairIndex_lt rfl y rfl t (by omega)
                have hge := S.countPos_ge_at_diamondTime hterm hp1
                  pairIndex_lt hy₀ hpy
                rw [hτ] at hge
                rw [hypos, hsite] at hboundy
                omega
              · have hz_lt : pairIndex z < 2 * m := pairIndex_lt
                have hboundz := ihk (2 * m - 1 - pairIndex z) (by omega)
                  (pairIndex z) (by omega) pairIndex_lt rfl z rfl t (by omega)
                have hge := S.countPos_ge_at_diamondTime hterm hp1
                  pairIndex_lt hy₀ hpz
                rw [hτ] at hge
                rw [hzpos, hsite] at hboundz
                omega
            · exfalso
              have hmove : S.pos (t + 1) (S.b t) = S.pos t (S.b t) - 1 := by
                rw [S.pos_succ_b htT]
                obtain ⟨-, -, -, -, hb, -, -, -⟩ := S.step t htT
                rw [hb]
              obtain ⟨-, y, z, hy, hz, hyz, hypos, hzpos⟩ :=
                S.exists_larger_of_pos_succ_eq_sub_one htT hmove
              rcases exists_pairIndex_gt_of_two_larger hx hy hz hyz with
                hpy | hpz
              · have hy_lt : pairIndex y < 2 * m := pairIndex_lt
                have hboundy := ihk (2 * m - 1 - pairIndex y) (by omega)
                  (pairIndex y) (by omega) pairIndex_lt rfl y rfl t (by omega)
                have hge := S.countPos_ge_at_diamondTime hterm hp1
                  pairIndex_lt hy₀ hpy
                rw [hτ] at hge
                rw [hypos, hsite] at hboundy
                omega
              · have hz_lt : pairIndex z < 2 * m := pairIndex_lt
                have hboundz := ihk (2 * m - 1 - pairIndex z) (by omega)
                  (pairIndex z) (by omega) pairIndex_lt rfl z rfl t (by omega)
                have hge := S.countPos_ge_at_diamondTime hterm hp1
                  pairIndex_lt hy₀ hpz
                rw [hτ] at hge
                rw [hzpos, hsite] at hboundz
                omega
            · rw [S.pos_succ_c htT]
            · rw [S.pos_succ_d htT]
          · rw [S.pos_succ_eq_of_pos_ne_site htT hxsite]
            have h1 : S.site t ≤ S.pos t x := by
              rw [hsite] at *
              omega
            omega
        · have hcountPos' : S.countPos hterm p (t + 1) = S.countPos hterm p t :=
            S.countPos_succ_of_not_diamondTime hterm
              (fun y₀ hy₀ hτ => hred ⟨y₀, hy₀, hτ⟩)
          rw [hcountPos']
          rcases S.pos_succ_cases htT x with h | h | h
          · rw [h]; exact ih
          · obtain ⟨hxsite, y, z, hy, hz, hyz, hypos, hzpos⟩ :=
              S.exists_larger_of_pos_succ_eq_sub_one htT h
            have hlt : (p : ℤ) - 2 * m + 1 + S.countPos hterm p t < S.pos t x := by
              by_contra hge
              push Not at hge
              have heq : S.pos t x =
                  (p : ℤ) - 2 * m + 1 + S.countPos hterm p t := by omega
              rcases exists_pairIndex_gt_of_two_larger hx hy hz hyz with
                hpy | hpz
              · have hy_lt : pairIndex y < 2 * m := pairIndex_lt
                have hboundy := ihk (2 * m - 1 - pairIndex y) (by omega)
                  (pairIndex y) (by omega) pairIndex_lt rfl y rfl t (by omega)
                have hmono := S.countPos_mono_pair hterm hp1 pairIndex_lt hpy t
                rw [hypos, ← hxsite, heq] at hboundy
                omega
              · have hz_lt : pairIndex z < 2 * m := pairIndex_lt
                have hboundz := ihk (2 * m - 1 - pairIndex z) (by omega)
                  (pairIndex z) (by omega) pairIndex_lt rfl z rfl t (by omega)
                have hmono := S.countPos_mono_pair hterm hp1 pairIndex_lt hpz t
                rw [hzpos, ← hxsite, heq] at hboundz
                omega
            rw [h]
            omega
          · rw [h]; omega
  exact key (2 * m - 1 - p) p hp1 hp2 rfl x hx t ht

end MoveSeq

end ChipFiring
