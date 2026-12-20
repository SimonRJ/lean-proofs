module

public import GreeneKleitman.Prelim
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# OPAC-021: Corollary 7.1 quantities `A*` and `D*` (Lu §7)

For a word `σ : Fin n → Fin n` (a permutation in the corollary; no
bijectivity is needed for anything in this file), positions are
`0`-based and the word is `σ 0 … σ (n-1)`.

* `Astar σ k` is `A'_k` of `localizedData σ`: the maximum, over `k`
  pairwise disjoint subsequences of the word, of the sum of their
  `asc` scores, where `asc` of a nonempty subsequence is `1` plus the
  number of adjacent `σ`-ascents (`asc_localized`) and `asc [] = 0`.
  Here a subsequence is a list of positions in strictly increasing
  order (`Adjacentable` for the localized data is definitionally
  `List.IsChain (· < ·)`, since `C i j := i < j`); see
  `Astar_eq_sSup_subseq`.
* `Dstar σ k` is the maximum, over monotone cut points
  `cut : Fin (k+1) → ℕ` with `cut 0 = 0`, `cut k = n` (empty blocks
  allowed), of the sum over the `k` consecutive blocks
  `[cut j, cut (j+1))` of `desc` of the block, where `desc` of a block
  is the length of its longest subsequence with no earlier term
  `σ`-below a later term — for a permutation, its longest strictly
  decreasing subsequence.  For `k = 0` there are no admissible cuts
  when `n > 0`, and `sSup ∅ = 0` gives the conventional `D*_0 = 0`
  (`Dstar_zero`); when `n = 0` the unique cut gives the empty sum `0`.

The main result is `Dstar_eq_D'`: `Dstar σ k = (localizedData σ).D' k`.
Blocks form a pairwise non-semi-overlapping family (separated
intervals, for `C = (<)`), giving `≤`.  Conversely, in an optimal
`D'`-family the sequences' position intervals are pairwise separated
(non-semi-overlap for `C = (<)`), so sorting the sequences by their
first position (`Tuple.sort`) and cutting at successive first
positions produces blocks each containing the corresponding sequence;
`desc` is monotone under sublists, giving `≥`.  Empty sequences sort
last (key `n`) and get empty trailing blocks; the first block also
absorbs the prefix before the first sequence.

This file does not import the trajectory/main theorem.  The
conjugacy conclusion of Corollary 7.1 is stated conditionally on the
main theorem for `localizedData σ` as `opac021_of_main`; assembly
with the actual main theorem is left to `Main.lean`.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ## `A*` -/

/-- `A*_k` (Lu §1/§7): maximum sum of `asc` scores over `k` pairwise
disjoint subsequences of the word `σ`.  Defined as `A'_k` of the
localized data, whose adjacentable sequences are exactly the
subsequences (strictly increasing lists of positions). -/
noncomputable def Astar (σ : Fin n → Fin n) (k : ℕ) : ℕ :=
  (localizedData σ).A' k

/-- `asc` for the localized data: `1` plus the number of adjacent
`σ`-ascents, for a nonempty list of positions. -/
theorem asc_localized (σ : Fin n → Fin n) {l : List (Fin n)} (hl : l ≠ []) :
    (localizedData σ).asc l
      = 1 + (l.zip l.tail).countP (fun p => σ p.1 < σ p.2) := by
  rw [(localizedData σ).asc_eq_one_add_countP hl]
  congr 1
  apply List.countP_congr
  intro p _
  simp only [decide_eq_true_eq]
  exact Iff.rfl

/-- Adjacentable sequences for the localized data are exactly the
subsequences: lists of positions in strictly increasing order. -/
theorem adjacentable_localized_iff (σ : Fin n → Fin n) (S : List (Fin n)) :
    (localizedData σ).Adjacentable S ↔ S.IsChain (· < ·) :=
  Iff.rfl

/-- `A*_k` in explicit subsequence form: `sSup` of the `asc`-sums of
`k` pairwise disjoint strictly-increasing lists of positions. -/
theorem Astar_eq_sSup_subseq (σ : Fin n → Fin n) (k : ℕ) :
    Astar σ k = sSup {m | ∃ S : Fin k → List (Fin n),
      (∀ i, (S i).IsChain (· < ·) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      m = ∑ i, (localizedData σ).asc (S i)} :=
  rfl

theorem Astar_zero (σ : Fin n → Fin n) : Astar σ 0 = 0 :=
  (localizedData σ).A'_zero

/-! ## Blocks and `D*` -/

/-- The `j`-th block determined by cut points `cut`: the positions
`i` with `cut j ≤ i < cut (j+1)`, in increasing order. -/
def blockOf (n : ℕ) {k : ℕ} (cut : Fin (k + 1) → ℕ) (j : Fin k) : List (Fin n) :=
  ((Finset.univ.filter fun i => cut j.castSucc ≤ i.val ∧ i.val < cut j.succ).sort (· ≤ ·))

theorem mem_blockOf {k : ℕ} {cut : Fin (k + 1) → ℕ} {j : Fin k} {x : Fin n} :
    x ∈ blockOf n cut j ↔ cut j.castSucc ≤ x.val ∧ x.val < cut j.succ := by
  simp [blockOf]

theorem blockOf_nodup {k : ℕ} (cut : Fin (k + 1) → ℕ) (j : Fin k) :
    (blockOf n cut j).Nodup :=
  Finset.sort_nodup _ _

theorem blockOf_pairwise_lt {k : ℕ} (cut : Fin (k + 1) → ℕ) (j : Fin k) :
    (blockOf n cut j).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ (· ≤ ·)).sortedLE.sortedLT_of_nodup
    (Finset.sort_nodup _ _)).pairwise

/-- Blocks are `h`-ordered (strictly increasing positions). -/
theorem blockOf_hOrdered (σ : Fin n → Fin n) {k : ℕ}
    (cut : Fin (k + 1) → ℕ) (j : Fin k) :
    (localizedData σ).HOrdered (blockOf n cut j) :=
  List.isChain_iff_pairwise.mpr (blockOf_pairwise_lt cut j)

/-- Distinct blocks of a monotone cut are disjoint: if `i < j` then
every position in block `i` is `< cut (i+1) ≤ cut j ≤` every position
in block `j`. -/
theorem blockOf_disjoint {k : ℕ} {cut : Fin (k + 1) → ℕ}
    (hcut : Monotone cut) {i j : Fin k} (hij : i ≠ j) (x : Fin n)
    (hx : x ∈ blockOf n cut i) : x ∉ blockOf n cut j := by
  rw [mem_blockOf] at hx ⊢
  rintro ⟨hj₁, hj₂⟩
  rcases lt_trichotomy i j with h | h | h
  · have hle : cut i.succ ≤ cut j.castSucc :=
      hcut (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    omega
  · exact hij h
  · have hle : cut j.succ ≤ cut i.castSucc :=
      hcut (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    omega

/-- Distinct blocks of a monotone cut are not semi-overlapping for
the localized data (`C = (<)`): semi-overlap would need positions
crossing between the two separated intervals in both directions. -/
theorem blockOf_not_semiOverlapping (σ : Fin n → Fin n) {k : ℕ}
    {cut : Fin (k + 1) → ℕ} (hcut : Monotone cut) {i j : Fin k}
    (hij : i ≠ j) :
    ¬ (localizedData σ).SemiOverlapping (blockOf n cut i) (blockOf n cut j) := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, h₁, h₂⟩
  rw [mem_blockOf] at ha hb hc hd
  -- `h₁ : b < a` and `h₂ : c < d`, definitionally.
  rcases lt_trichotomy i j with h | h | h
  · have hle : cut i.succ ≤ cut j.castSucc :=
      hcut (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    have : b.val < a.val := h₁
    omega
  · exact hij h
  · have hle : cut j.succ ≤ cut i.castSucc :=
      hcut (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    have : c.val < d.val := h₂
    omega

/-- `D*_k` (Lu §1/§7): maximum, over monotone cut points
`cut : Fin (k+1) → ℕ` with `cut 0 = 0` and `cut k = n`, of the sum of
`desc` over the `k` consecutive blocks.  Empty blocks are allowed.
For `k = 0` this is `0` by the `sSup ∅ = 0` convention when `n > 0`
(no admissible cut) and by the empty sum when `n = 0`. -/
noncomputable def Dstar (σ : Fin n → Fin n) (k : ℕ) : ℕ :=
  sSup {m | ∃ cut : Fin (k + 1) → ℕ, Monotone cut ∧ cut 0 = 0 ∧
    (∀ i, cut i ≤ n) ∧ cut (Fin.last k) = n ∧
    m = ∑ j, (localizedData σ).desc (blockOf n cut j)}

/-- The set of achievable block `desc`-sums is bounded by `n`: each
`desc` is at most the block length and the blocks are disjoint. -/
theorem Dstar_set_bddAbove (σ : Fin n → Fin n) (k : ℕ) :
    BddAbove {m | ∃ cut : Fin (k + 1) → ℕ, Monotone cut ∧ cut 0 = 0 ∧
      (∀ i, cut i ≤ n) ∧ cut (Fin.last k) = n ∧
      m = ∑ j, (localizedData σ).desc (blockOf n cut j)} := by
  refine ⟨n, ?_⟩
  rintro m ⟨cut, hcut, -, -, -, rfl⟩
  exact le_trans
    (Finset.sum_le_sum fun j _ => (localizedData σ).desc_le_length (blockOf n cut j))
    (GreeneData.sum_length_le_of_disjoint (fun j => blockOf_nodup cut j)
      (fun i j hij x hx => blockOf_disjoint hcut hij x hx))

/-- Any admissible cut's block `desc`-sum is at most `D*_k`. -/
theorem le_Dstar (σ : Fin n → Fin n) {k : ℕ} {cut : Fin (k + 1) → ℕ}
    (hcut : Monotone cut) (h0 : cut 0 = 0) (hle : ∀ i, cut i ≤ n)
    (hk : cut (Fin.last k) = n) :
    ∑ j, (localizedData σ).desc (blockOf n cut j) ≤ Dstar σ k :=
  le_csSup (Dstar_set_bddAbove σ k) ⟨cut, hcut, h0, hle, hk, rfl⟩

/-- For `k ≥ 1`, `D*_k` is attained by an actual cut. -/
theorem exists_optimal_Dstar (σ : Fin n → Fin n) {k : ℕ} (hk : 0 < k) :
    ∃ cut : Fin (k + 1) → ℕ, Monotone cut ∧ cut 0 = 0 ∧
      (∀ i, cut i ≤ n) ∧ cut (Fin.last k) = n ∧
      ∑ j, (localizedData σ).desc (blockOf n cut j) = Dstar σ k := by
  have hne : {m | ∃ cut : Fin (k + 1) → ℕ, Monotone cut ∧ cut 0 = 0 ∧
      (∀ i, cut i ≤ n) ∧ cut (Fin.last k) = n ∧
      m = ∑ j, (localizedData σ).desc (blockOf n cut j)}.Nonempty := by
    refine ⟨∑ j, (localizedData σ).desc (blockOf n (fun i => if i = 0 then 0 else n) j),
      fun i => if i = 0 then 0 else n, ?_, by simp, ?_, ?_, rfl⟩
    · intro a b hab
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      · exact absurd (le_antisymm (by simpa [hb] using hab) (Fin.zero_le a)) ha
    · intro i
      by_cases hi : i = 0 <;> simp [hi]
    · have : Fin.last k ≠ 0 := by
        simp only [ne_eq, Fin.last_eq_zero_iff]
        omega
      simp [this]
  obtain ⟨cut, hcut, h0, hle, hlast, hsum⟩ :=
    sSup_mem_of_nonempty_bddAbove hne (Dstar_set_bddAbove σ k)
  exact ⟨cut, hcut, h0, hle, hlast, hsum.symm⟩

theorem Dstar_zero (σ : Fin n → Fin n) : Dstar σ 0 = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  apply csSup_le'
  rintro m ⟨cut, -, -, -, -, rfl⟩
  simp

/-! ## `D* ≤ D'`: blocks are a non-semi-overlapping family -/

theorem Dstar_le_D' (σ : Fin n → Fin n) (k : ℕ) :
    Dstar σ k ≤ (localizedData σ).D' k := by
  apply csSup_le'
  rintro m ⟨cut, hcut, -, -, -, rfl⟩
  exact (localizedData σ).le_D'
    (fun j => ⟨blockOf_hOrdered σ cut j, blockOf_nodup cut j⟩)
    (fun i j hij x hx => blockOf_disjoint hcut hij x hx)
    (fun i j hij => blockOf_not_semiOverlapping σ hcut hij)

/-! ## `D' ≤ D*`: sorting a non-semi-overlapping family into blocks -/

/-- Separation for `C = (<)`: if `S, T` are disjoint and not
semi-overlapping and some `a ∈ S` precedes some `b ∈ T`, then every
element of `S` precedes every element of `T`.  (Otherwise `y ≤ x` for
some `x ∈ S, y ∈ T`, hence `y < x` by disjointness, and `y < x`
together with `a < b` is a semi-overlap.) -/
theorem localized_all_lt_of_not_semiOverlapping (σ : Fin n → Fin n)
    {S T : List (Fin n)}
    (hdisj : ∀ x, x ∈ S → x ∉ T)
    (hsemi : ¬ (localizedData σ).SemiOverlapping S T)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ T) (hab : a < b) :
    ∀ x ∈ S, ∀ y ∈ T, x < y := by
  intro x hx y hy
  by_contra hxy
  have hyx : y < x := by
    have h1 : y.val ≤ x.val := by
      by_contra h
      exact hxy (by simp only [Fin.lt_def]; omega)
    have h2 : y ≠ x := fun h => hdisj x hx (h ▸ hy)
    simp only [Fin.lt_def]
    omega
  exact hsemi ⟨x, hx, y, hy, a, ha, b, hb, hyx, hab⟩

/-- Sorting key of a sequence: its first position, or `n` if empty
(so empty sequences sort last). -/
def seqKey (l : List (Fin n)) : ℕ :=
  (l.head?.map Fin.val).getD n

theorem seqKey_nil : seqKey ([] : List (Fin n)) = n := rfl

theorem seqKey_cons (a : Fin n) (t : List (Fin n)) : seqKey (a :: t) = a.val := rfl

theorem seqKey_le (l : List (Fin n)) : seqKey l ≤ n := by
  cases l with
  | nil => simp [seqKey_nil]
  | cons a t => rw [seqKey_cons]; exact a.isLt.le

/-- A nonempty sequence has an element (its head) attaining its key. -/
theorem exists_mem_seqKey {l : List (Fin n)} (hl : l ≠ []) :
    ∃ a ∈ l, a.val = seqKey l := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ⟨a, by simp, (seqKey_cons a t).symm⟩

/-- The key of an `h`-ordered sequence is at most every element. -/
theorem seqKey_le_of_mem {l : List (Fin n)} (hl : l.IsChain (· < ·))
    {x : Fin n} (hx : x ∈ l) : seqKey l ≤ x.val := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil
    (show l ≠ [] from fun h => by simp [h] at hx)
  rw [seqKey_cons]
  rcases List.mem_cons.mp hx with rfl | hxt
  · exact le_rfl
  · have hp := List.isChain_iff_pairwise.mp hl
    rw [List.pairwise_cons] at hp
    exact (hp.1 x hxt).le

/-- Cut points obtained from a family `S` by sorting the sequences by
first position: cut `0` is `0`, cut `j` (for `1 ≤ j < k`) is the first
position of the `j`-th sequence in sorted order (`n` if it is empty),
and cut `k` is `n`. -/
noncomputable def sortedCut {k : ℕ} (S : Fin k → List (Fin n)) :
    Fin (k + 1) → ℕ :=
  fun j => if j.val = 0 then 0
    else if h : j.val < k then
      seqKey (S (Tuple.sort (fun i => seqKey (S i)) ⟨j.val, h⟩))
    else n

theorem sortedCut_zero {k : ℕ} (S : Fin k → List (Fin n)) :
    sortedCut S 0 = 0 := by
  simp [sortedCut]

theorem sortedCut_last {k : ℕ} (hk : 0 < k) (S : Fin k → List (Fin n)) :
    sortedCut S (Fin.last k) = n := by
  simp [sortedCut, Fin.val_last, Nat.pos_iff_ne_zero.mp hk]

theorem sortedCut_le {k : ℕ} (S : Fin k → List (Fin n)) (j : Fin (k + 1)) :
    sortedCut S j ≤ n := by
  unfold sortedCut
  split_ifs with h₁ h₂
  · exact Nat.zero_le _
  · exact seqKey_le _
  · exact le_rfl

theorem sortedCut_mono {k : ℕ} (S : Fin k → List (Fin n)) :
    Monotone (sortedCut S) := by
  intro a b hab
  have hab' : a.val ≤ b.val := hab
  unfold sortedCut
  by_cases ha0 : a.val = 0
  · simp [ha0]
  by_cases hb0 : b.val = 0
  · omega
  by_cases hak : a.val < k
  · by_cases hbk : b.val < k
    · simp only [ha0, hak, hb0, hbk, dite_eq_left, ite_false]
      have h := Tuple.monotone_sort (fun i => seqKey (S i))
        (show (⟨a.val, hak⟩ : Fin k) ≤ ⟨b.val, hbk⟩ from hab')
      simpa [Function.comp_def] using h
    · simp only [ha0, hak, hb0, hbk, dite_eq_left, ite_false]
      exact seqKey_le _
  · have hbk : ¬ b.val < k := by omega
    simp [ha0, hak, hb0, hbk]

theorem sortedCut_castSucc {k : ℕ} (S : Fin k → List (Fin n)) (j : Fin k) :
    sortedCut S j.castSucc
      = if j.val = 0 then 0
        else seqKey (S (Tuple.sort (fun i => seqKey (S i)) j)) := by
  unfold sortedCut
  simp only [Fin.val_castSucc]
  by_cases hj : j.val = 0 <;> simp [hj, j.isLt]

theorem sortedCut_succ {k : ℕ} (S : Fin k → List (Fin n)) (j : Fin k) :
    sortedCut S j.succ
      = if h : j.val + 1 < k then
          seqKey (S (Tuple.sort (fun i => seqKey (S i)) ⟨j.val + 1, h⟩))
        else n := by
  unfold sortedCut
  simp only [Fin.val_succ]
  by_cases h : j.val + 1 < k <;> simp [h]

theorem D'_le_Dstar (σ : Fin n → Fin n) (k : ℕ) :
    (localizedData σ).D' k ≤ Dstar σ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [(localizedData σ).D'_zero, Dstar_zero]
  obtain ⟨S, hS, hdisj, hsemi, hsum⟩ := (localizedData σ).exists_optimal_D' k
  rw [← hsum]
  set π := Tuple.sort (fun i => seqKey (S i)) with hπ
  -- It suffices to bound the sorted family's `desc`-sum by the block sum.
  have hsum_sorted : ∑ j, (localizedData σ).desc (S (π j))
      = ∑ i, (localizedData σ).desc (S i) :=
    Equiv.sum_comp π (fun i => (localizedData σ).desc (S i))
  rw [← hsum_sorted]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (le_Dstar σ (sortedCut_mono S) (sortedCut_zero S)
      (sortedCut_le S) (sortedCut_last hk S))
  -- The `j`-th sorted sequence is a sublist of the `j`-th block.
  apply (localizedData σ).desc_mono_sublist
  apply List.sublist_of_subperm_of_pairwise _ _ (Finset.pairwise_sort _ (· ≤ ·))
  · apply List.subperm_of_subset (hS (π j)).2
    intro x hx
    show x ∈ blockOf n (sortedCut S) j
    rw [mem_blockOf, sortedCut_castSucc, sortedCut_succ]
    constructor
    · split_ifs with hj
      · exact Nat.zero_le _
      · exact seqKey_le_of_mem (hS (π j)).1 hx
    · split_ifs with h
      · -- Next sequence `S (π ⟨j+1, h⟩)`: separation puts `x` before its head.
        rw [← hπ]
        by_cases hnext : S (π ⟨j.val + 1, h⟩) = []
        · rw [hnext, seqKey_nil]; exact x.isLt
        · obtain ⟨b, hb, hbkey⟩ := exists_mem_seqKey hnext
          obtain ⟨a, ha, hakey⟩ := exists_mem_seqKey (l := S (π j))
            (fun hnil => by simp [hnil] at hx)
          have hkey : seqKey (S (π j)) ≤ seqKey (S (π ⟨j.val + 1, h⟩)) := by
            have hmono := Tuple.monotone_sort (fun i => seqKey (S i))
              (show j ≤ (⟨j.val + 1, h⟩ : Fin k) by
                simp only [Fin.le_def]; omega)
            simpa [Function.comp_def, hπ] using hmono
          have hab : a < b := by
            have hne : a ≠ b := by
              intro hab'
              have hne_idx : π j ≠ π ⟨j.val + 1, h⟩ := by
                intro hidx
                have hval := congrArg Fin.val (π.injective hidx)
                simp only [] at hval
                omega
              exact hdisj (π j) (π ⟨j.val + 1, h⟩) hne_idx a ha (hab' ▸ hb)
            have hne' : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
            simp only [Fin.lt_def]
            omega
          have hne_idx : π j ≠ π ⟨j.val + 1, h⟩ := by
            intro hidx
            have hval := congrArg Fin.val (π.injective hidx)
            simp only [] at hval
            omega
          have hxlt := localized_all_lt_of_not_semiOverlapping σ
            (fun y hy => hdisj (π j) (π ⟨j.val + 1, h⟩) hne_idx y hy)
            (hsemi (π j) (π ⟨j.val + 1, h⟩) hne_idx) ha hb hab x hx b hb
          omega
      · exact x.isLt
  · exact (List.isChain_iff_pairwise.mp (hS (π j)).1).imp
      (fun h => le_of_lt h)

/-- **`D*_k = D'_k` for the localized data** (Lu, Corollary 7.1
identification).  No bijectivity of `σ` is needed. -/
theorem Dstar_eq_D' (σ : Fin n → Fin n) (k : ℕ) :
    Dstar σ k = (localizedData σ).D' k :=
  le_antisymm (Dstar_le_D' σ k) (D'_le_Dstar σ k)

/-- `D*_k = D'_k` for a permutation, in the form used by
Corollary 7.1. -/
theorem Dstar_eq_D'_perm (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Dstar σ k = (localizedData σ).D' k :=
  Dstar_eq_D' σ k

/-! ## Gains `λ*`, `μ*` and the conditional Corollary 7.1 -/

/-- The gains `λ*ₖ = A*_{k+1} - A*_k` (0-indexed; Lu's `λ_{k+1}`). -/
noncomputable def lamStar (σ : Fin n → Fin n) (k : ℕ) : ℕ :=
  Astar σ (k + 1) - Astar σ k

/-- The gains `μ*ₖ = D*_{k+1} - D*_k` (0-indexed; Lu's `μ_{k+1}`). -/
noncomputable def muStar (σ : Fin n → Fin n) (k : ℕ) : ℕ :=
  Dstar σ (k + 1) - Dstar σ k

theorem lamStar_eq_lam (σ : Fin n → Fin n) :
    lamStar σ = (localizedData σ).lam :=
  rfl

theorem muStar_eq_mu (σ : Fin n → Fin n) :
    muStar σ = (localizedData σ).mu := by
  funext k
  simp only [muStar, GreeneData.mu, Dstar_eq_D']

/-- Corollary 7.1 (localized Greene), conditional on the main theorem
(Theorem 2.1) for the localized data of a permutation `σ`, in the
form fixed in `DESIGN.md`.  Assembly with the proved main theorem is
left to `Main.lean`. -/
theorem opac021_of_main (σ : Equiv.Perm (Fin n))
    (hlam_anti : Antitone (localizedData σ).lam)
    (hmu_anti : Antitone (localizedData σ).mu)
    (hlam_sum : ∑ i ∈ Finset.range n, (localizedData σ).lam i = n)
    (hmu_sum : ∑ i ∈ Finset.range n, (localizedData σ).mu i = n)
    (hzero : ∀ i ≥ n, (localizedData σ).lam i = 0 ∧ (localizedData σ).mu i = 0)
    (hconj : ∀ q, (localizedData σ).mu q
      = ((Finset.range n).filter fun i => q < (localizedData σ).lam i).card) :
    Antitone (lamStar σ) ∧ Antitone (muStar σ) ∧
    (∑ i ∈ Finset.range n, lamStar σ i = n) ∧
    (∑ i ∈ Finset.range n, muStar σ i = n) ∧
    (∀ i ≥ n, lamStar σ i = 0 ∧ muStar σ i = 0) ∧
    IsConjugate (n := n) (lamStar σ) (muStar σ) := by
  rw [lamStar_eq_lam, muStar_eq_mu]
  exact ⟨hlam_anti, hmu_anti, hlam_sum, hmu_sum, hzero, hconj⟩

end GreeneKleitman
