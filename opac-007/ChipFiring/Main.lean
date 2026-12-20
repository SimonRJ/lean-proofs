module

public import ChipFiring.Bounds

@[expose] public section

/-!
# OPAC-007: main theorem

Combining the terminal occupancy (two chips at each site `±1, …, ±m`)
with the pair position bounds forces every pair of chips to its final
site, so the terminal arrangement is unique and weakly sorted.
-/

namespace ChipFiring

variable {m : ℕ}

theorem finalSite_mono {p q : ℕ} (h : p ≤ q) :
    finalSite m p ≤ finalSite m q := by
  unfold finalSite
  split_ifs <;> omega

theorem finalSite_of_lt {p : ℕ} (h : p < m) :
    finalSite m p = (p : ℤ) - m := by
  unfold finalSite
  simp only [h, ite_true]

theorem finalSite_of_ge {p : ℕ} (h : m ≤ p) :
    finalSite m p = (p : ℤ) - m + 1 := by
  unfold finalSite
  simp only [show ¬(p < m) by omega, ite_false]

/-- Number of labels in pairs `< p` is `2p`. -/
theorem card_filter_pairIndex_lt {p : ℕ} (hp : p ≤ 2 * m) :
    (Finset.univ.filter (fun y : Label m => pairIndex y < p)).card = 2 * p := by
  have hbij : (Finset.univ.filter (fun y : Label m => pairIndex y < p)).card =
      (Finset.range (2 * p)).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_range]
      unfold pairIndex at hy
      omega
    · intro y₁ _ y₂ _ h
      exact Fin.ext h
    · intro n hn
      simp only [Finset.mem_range] at hn
      refine ⟨⟨n, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change n / 2 < p
      omega
  rw [hbij, Finset.card_range]

/-- Number of labels in pairs `> p` is `2 * (2m - p - 1)`. -/
theorem card_filter_pairIndex_gt {p : ℕ} (hp : p < 2 * m) :
    (Finset.univ.filter (fun y : Label m => p < pairIndex y)).card =
      2 * (2 * m - p - 1) := by
  have hbij : (Finset.univ.filter (fun y : Label m => p < pairIndex y)).card =
      (Finset.Ico (2 * p + 2) (4 * m)).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_Ico]
      unfold pairIndex at hy
      have := y.isLt
      omega
    · intro y₁ _ y₂ _ h
      exact Fin.ext h
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      refine ⟨⟨n, hn.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change p < n / 2
      omega
  rw [hbij, Nat.card_Ico]
  omega

/-- Counting chips by site over a finite set of sites. -/
theorem card_filter_pos_mem (pos : Label m → ℤ) (s : Finset ℤ) :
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

variable (S : MoveSeq m)

/-- Terminal positions lie in `[-m, m]`. -/
theorem neg_le_pos_terminal (hterm : ∀ i, count (S.pos S.T) i ≤ 3) (x : Label m) : -(m : ℤ) ≤ S.pos S.T x := by
  by_contra h
  push Not at h
  have hcount := S.count_terminal_eq_finalCount hterm (S.pos S.T x)
  have hfc : finalCount m (S.pos S.T x) = 0 := by
    unfold finalCount
    simp only [show ¬(1 ≤ (S.pos S.T x).natAbs ∧ (S.pos S.T x).natAbs ≤ m) from by
      have hcast : ((S.pos S.T x).natAbs : ℤ) = |S.pos S.T x| :=
        Int.natCast_natAbs _
      omega, ite_false]
  rw [hfc] at hcount
  have h1 := one_le_count_of_pos_eq (pos := S.pos S.T) (x := x) rfl
  omega

theorem pos_terminal_le (hterm : ∀ i, count (S.pos S.T) i ≤ 3) (x : Label m) : S.pos S.T x ≤ m := by
  by_contra h
  push Not at h
  have hcount := S.count_terminal_eq_finalCount hterm (S.pos S.T x)
  have hfc : finalCount m (S.pos S.T x) = 0 := by
    unfold finalCount
    simp only [show ¬(1 ≤ (S.pos S.T x).natAbs ∧ (S.pos S.T x).natAbs ≤ m) from by
      have hcast : ((S.pos S.T x).natAbs : ℤ) = |S.pos S.T x| :=
        Int.natCast_natAbs _
      omega, ite_false]
  rw [hfc] at hcount
  have h1 := one_le_count_of_pos_eq (pos := S.pos S.T) (x := x) rfl
  omega

theorem pos_terminal_le_finalSite (hterm : ∀ i, count (S.pos S.T) i ≤ 3) {x : Label m} (h : pairIndex x < m) :
    S.pos S.T x ≤ finalSite m (pairIndex x) := by
  have hbound := S.pos_le_of_pairIndex_lt hterm h rfl (le_refl S.T)
  rw [S.countNeg_terminal hterm h, finalSite_of_lt h] at *
  exact hbound

theorem finalSite_le_pos_terminal (hterm : ∀ i, count (S.pos S.T) i ≤ 3) {x : Label m} (h : m ≤ pairIndex x) :
    finalSite m (pairIndex x) ≤ S.pos S.T x := by
  have hbound := S.pos_ge_of_pairIndex_ge hterm h pairIndex_lt rfl (le_refl S.T)
  rw [S.countPos_terminal hterm h pairIndex_lt, finalSite_of_ge h] at *
  omega

/-- Every chip ends at the final site of its pair. -/
theorem pos_terminal_eq_finalSite (hterm : ∀ i, count (S.pos S.T) i ≤ 3) (x : Label m) :
    S.pos S.T x = finalSite m (pairIndex x) := by
  set p := pairIndex x with hp
  by_cases hpm : p < m
  · have hle := S.pos_terminal_le_finalSite hterm (x := x) hpm
    by_contra hne
    have hlt : S.pos S.T x ≤ (p : ℤ) - m - 1 := by
      rw [finalSite_of_lt hpm] at hle hne
      omega
    -- At least `2p + 1` chips lie at sites `≤ p - m - 1`, but those
    -- sites hold exactly `2p` chips.
    have hsub : insert x (Finset.univ.filter (fun y : Label m => pairIndex y < p)) ⊆
        Finset.univ.filter (fun y => S.pos S.T y ≤ (p : ℤ) - m - 1) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy ⊢
      rcases hy with rfl | hy
      · exact hlt
      · have hbound := S.pos_terminal_le_finalSite hterm (x := y) (by omega)
        rw [finalSite_of_lt (by omega : pairIndex y < m)] at hbound
        omega
    have hcard1 : 2 * p + 1 ≤
        (Finset.univ.filter (fun y => S.pos S.T y ≤ (p : ℤ) - m - 1)).card := by
      have h1 := Finset.card_le_card hsub
      have hplt : p ≤ 2 * m := by
        have := pairIndex_lt (x := x)
        omega
      have h2 : (insert x
          (Finset.univ.filter (fun y : Label m => pairIndex y < p))).card =
          2 * p + 1 := by
        rw [Finset.card_insert_of_notMem, card_filter_pairIndex_lt hplt]
        simp [hp]
      omega
    have hcard2 : (Finset.univ.filter
        (fun y => S.pos S.T y ≤ (p : ℤ) - m - 1)).card = 2 * p := by
      have hfilter : Finset.univ.filter (fun y => S.pos S.T y ≤ (p : ℤ) - m - 1) =
          Finset.univ.filter (fun y => S.pos S.T y ∈
            Finset.Icc (-(m : ℤ)) ((p : ℤ) - m - 1)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
        constructor
        · intro h
          exact ⟨S.neg_le_pos_terminal hterm y, h⟩
        · intro h
          exact h.2
      have hsum := card_filter_pos_mem (S.pos S.T)
        (Finset.Icc (-(m : ℤ)) ((p : ℤ) - m - 1))
      rw [← hfilter] at hsum
      have hsum2 : ∑ i ∈ Finset.Icc (-(m : ℤ)) ((p : ℤ) - m - 1),
          count (S.pos S.T) i = 2 * p := by
        rw [Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) ?_]
        · rw [Finset.sum_const, Int.card_Icc]
          simp
          omega
        · intro i hi
          rw [S.count_terminal_eq_finalCount hterm i]
          unfold finalCount
          simp only [show 1 ≤ i.natAbs ∧ i.natAbs ≤ m from by
            simp only [Finset.mem_Icc] at hi
            have hcast : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
            constructor <;> omega, and_true, ite_true]
      rw [hsum2] at hsum
      exact_mod_cast hsum
    omega
  · have hge := S.finalSite_le_pos_terminal hterm (x := x) (by omega)
    by_contra hne
    have hgt : (p : ℤ) - m + 2 ≤ S.pos S.T x := by
      rw [finalSite_of_ge (show m ≤ p by omega)] at hge hne
      omega
    have hsub : insert x (Finset.univ.filter (fun y : Label m => p < pairIndex y)) ⊆
        Finset.univ.filter (fun y => (p : ℤ) - m + 2 ≤ S.pos S.T y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy ⊢
      rcases hy with rfl | hy
      · exact hgt
      · have hbound := S.finalSite_le_pos_terminal hterm (x := y) (by omega)
        rw [finalSite_of_ge (by omega : m ≤ pairIndex y)] at hbound
        omega
    have hcard1 : 2 * (2 * m - p - 1) + 1 ≤
        (Finset.univ.filter (fun y => (p : ℤ) - m + 2 ≤ S.pos S.T y)).card := by
      have h1 := Finset.card_le_card hsub
      have h2 : (insert x
          (Finset.univ.filter (fun y : Label m => p < pairIndex y))).card =
          2 * (2 * m - p - 1) + 1 := by
        rw [Finset.card_insert_of_notMem,
          card_filter_pairIndex_gt (p := p) (by have := pairIndex_lt (x := x); omega)]
        simp [hp]
      omega
    have hcard2 : (Finset.univ.filter
        (fun y => (p : ℤ) - m + 2 ≤ S.pos S.T y)).card =
        2 * (2 * m - p - 1) := by
      have hfilter : Finset.univ.filter (fun y => (p : ℤ) - m + 2 ≤ S.pos S.T y) =
          Finset.univ.filter (fun y => S.pos S.T y ∈
            Finset.Icc ((p : ℤ) - m + 2) m) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
        constructor
        · intro h
          exact ⟨h, S.pos_terminal_le hterm y⟩
        · intro h
          exact h.1
      have hsum := card_filter_pos_mem (S.pos S.T)
        (Finset.Icc ((p : ℤ) - m + 2) m)
      rw [← hfilter] at hsum
      have hsum2 : ∑ i ∈ Finset.Icc ((p : ℤ) - m + 2) m,
          count (S.pos S.T) i = 2 * (2 * m - p - 1 : ℕ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) ?_]
        · rw [Finset.sum_const, Int.card_Icc]
          have hp2 : p < 2 * m := pairIndex_lt
          simp
          omega
        · intro i hi
          rw [S.count_terminal_eq_finalCount hterm i]
          unfold finalCount
          simp only [show 1 ≤ i.natAbs ∧ i.natAbs ≤ m from by
            simp only [Finset.mem_Icc] at hi
            have hcast : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
            constructor <;> omega, and_true, ite_true]
      rw [hsum2] at hsum
      exact_mod_cast hsum
    omega

end MoveSeq

/-- If some site contains at least four chips, a legal move exists there.
Thus `count ≤ 3` everywhere is exactly terminality. -/
theorem exists_move_of_count_ge_four {pos : Label m → ℤ} {i : ℤ}
    (h : 4 ≤ MoveSeq.count pos i) :
    ∃ a b c d : Label m, a < b ∧ b < c ∧ c < d ∧
      pos a = i ∧ pos b = i ∧ pos c = i ∧ pos d = i := by
  have hcard : 4 ≤ (Finset.univ.filter (fun x => pos x = i)).card := by
    have := h
    rw [MoveSeq.count_eq_card] at this
    exact_mod_cast this
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  set f := s.orderEmbOfFin hs_card with hf
  have hmem : ∀ k : Fin 4, pos (f k) = i := by
    intro k
    have h1 : f k ∈ s := Finset.orderEmbOfFin_mem s hs_card k
    have h2 := hs_sub h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact h2
  have hmono := (s.orderEmbOfFin hs_card).strictMono
  exact ⟨f 0, f 1, f 2, f 3,
    hmono (by norm_num), hmono (by norm_num), hmono (by norm_num),
    hmem 0, hmem 1, hmem 2, hmem 3⟩

/-- **OPAC-007** (Klivans–Liscio, Theorem 3.2 with `r = 2`): with `4m`
labelled chips at the origin, every legal sequence of four-chip moves
(two smaller labels left, two larger labels right) terminates, and every
terminal configuration is the same weakly sorted arrangement: chips
`2p, 2p + 1` at site `finalSite m p` (`-m, …, -1, 1, …, m` in pair
order).  Termination is `MoveSeq.length_le`; here `hterm` says no site
contains four chips, i.e. no move is possible
(`exists_move_of_count_ge_four`). -/
theorem opac007 (S : MoveSeq m)
    (hterm : ∀ i, MoveSeq.count (S.pos S.T) i ≤ 3) :
    (∀ x, S.pos S.T x = finalSite m (pairIndex x)) ∧
    ∀ x y : Label m, x ≤ y → S.pos S.T x ≤ S.pos S.T y := by
  refine ⟨fun x => S.pos_terminal_eq_finalSite hterm x, ?_⟩
  intro x y hxy
  rw [S.pos_terminal_eq_finalSite hterm x, S.pos_terminal_eq_finalSite hterm y]
  exact finalSite_mono (pairIndex_le_of_le hxy)

end ChipFiring
