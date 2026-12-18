/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The Durfee block rule: an explicit rank cycle on most partitions

Write a partition with Durfee side `d`, arm multiplicities `a i` and leg multiplicities
`b i` (`OPAC001.Durfee`). Put `s i = a i + b i`. Moving `t` parts of size `i + 1` from the
leg to the arm (as columns) keeps the size and Durfee side, keeps every `s j`, and raises
Dyson's rank by `2t`.

**Rule.** Cut each chain `[0, s i]` into blocks of `m` consecutive values from the bottom.
Take the least `i < d` whose `a i` lies in a complete block, and rotate `a i` inside its
block by `(m + 1)/2` places. For odd `m`, rank goes up by exactly `1` modulo `m`, and
doing it `m` times gives back the partition. When no `a i` lies in a complete block, the
partition is left alone.

This is a natural explicit rank `m`-cycle on its domain, for every `n`. It does **not**
solve OPAC-001: the partitions outside the domain still need a natural cycle (see
`research/RESEARCH.md`, section 5). For `m = 5` the domain contains 88% of the partitions
of 39.
-/
import OPAC001.Durfee
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace OPAC001

open Finset

/-! ### Rotation inside blocks -/

/-- Rotate `x` by `(m + 1)/2` places inside its block `[m⌊x/m⌋, m⌊x/m⌋ + m)`. -/
def rot (m x : ℕ) : ℕ := m * (x / m) + (x % m + (m + 1) / 2) % m

/-- `x` lies in a complete block of the chain `[0, s]`, blocks of `m` from the bottom. -/
def InBlock (m s x : ℕ) : Prop := x < m * ((s + 1) / m)

instance (m s x : ℕ) : Decidable (InBlock m s x) := inferInstanceAs (Decidable (_ < _))

theorem rot_div {m : ℕ} (hm : 0 < m) (x : ℕ) : rot m x / m = x / m := by
  unfold rot
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]

theorem rot_mod (m x : ℕ) : rot m x % m = (x % m + (m + 1) / 2) % m := by
  unfold rot
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem inBlock_iff {m : ℕ} (hm : 0 < m) (s x : ℕ) : InBlock m s x ↔ x / m < (s + 1) / m := by
  unfold InBlock
  rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]

theorem inBlock_rot {m : ℕ} (hm : 0 < m) {s x : ℕ} (h : InBlock m s x) : InBlock m s (rot m x) := by
  rw [inBlock_iff hm] at h ⊢; rwa [rot_div hm]

theorem rot_le {m : ℕ} (hm : 0 < m) {s x : ℕ} (h : InBlock m s x) : rot m x ≤ s := by
  have h1 := (inBlock_iff hm s x).1 h
  have h2 : rot m x % m < m := Nat.mod_lt _ hm
  have h3 := Nat.div_add_mod (rot m x) m
  rw [rot_div hm] at h3
  have h4 : m * (x / m + 1) ≤ m * ((s + 1) / m) := Nat.mul_le_mul_left _ h1
  have h5 := Nat.mul_div_le (s + 1) m
  rw [Nat.mul_comm] at h5
  nlinarith

theorem rot_iterate {m : ℕ} (hm : 0 < m) (x : ℕ) (j : ℕ) :
    (rot m)^[j] x = m * (x / m) + (x % m + j * ((m + 1) / 2)) % m := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt (Nat.mod_lt x hm), Nat.div_add_mod]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    set r := (x % m + j * ((m + 1) / 2)) % m with hr
    have hrm : r < m := Nat.mod_lt _ hm
    unfold rot
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hrm, add_zero, Nat.add_comm (m * (x / m)) r,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrm, hr, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, Nat.add_assoc, Nat.succ_mul]

theorem rot_iterate_self {m : ℕ} (hm : 0 < m) (x : ℕ) : (rot m)^[m] x = x := by
  rw [rot_iterate hm, Nat.mul_comm m ((m + 1) / 2), Nat.add_mul_mod_self_right, Nat.mod_mod,
    Nat.div_add_mod]

theorem iterate_inBlock {m : ℕ} (hm : 0 < m) {s x : ℕ} (h : InBlock m s x) (j : ℕ) :
    InBlock m s ((rot m)^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply']; exact inBlock_rot hm ih

theorem rot_le' {m : ℕ} (hm : 0 < m) {s x : ℕ} (h : InBlock m s x) (j : ℕ) :
    (rot m)^[j] x ≤ s := by
  rcases j with _ | j
  · have := (inBlock_iff hm s x).1 h
    have h5 := Nat.mul_div_le (s + 1) m
    unfold InBlock at h
    simp only [Function.iterate_zero, id_eq]
    omega
  · rw [Function.iterate_succ_apply']
    exact rot_le hm (iterate_inBlock hm h j)

theorem cast_rot (m x : ℕ) :
    ((rot m x : ℕ) : ZMod m) = (x : ZMod m) + (((m + 1) / 2 : ℕ) : ZMod m) := by
  unfold rot
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_mod,
    Nat.cast_add, ZMod.natCast_mod]

/-- For odd `m`, rotating changes `2x` by `1` modulo `m`. -/
theorem two_rot {m : ℕ} (hm : Odd m) (x : ℕ) :
    (2 * (rot m x : ZMod m)) = 2 * (x : ZMod m) + 1 := by
  have h2 : 2 * ((m + 1) / 2) = m + 1 := by obtain ⟨t, rfl⟩ := hm; omega
  have h3 : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
    have := congrArg (fun k : ℕ => (k : ZMod m)) h2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_self,
      zero_add] at this
    exact this
  rw [cast_rot, mul_add, h3]

/-! ### The rule on lists -/

/-- The block condition at index `i` for data `(d, a, b)`. -/
def BlockAt (m d : ℕ) (a b : ℕ → ℕ) (i : ℕ) : Prop := i < d ∧ InBlock m (a i + b i) (a i)

instance (m d : ℕ) (a b : ℕ → ℕ) : DecidablePred (BlockAt m d a b) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance (m d : ℕ) (a b : ℕ → ℕ) : Decidable (∃ i, BlockAt m d a b i) :=
  decidable_of_iff (∃ i ∈ Finset.range d, BlockAt m d a b i)
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, Finset.mem_range.2 h.1, h⟩⟩

/-- The Durfee block rule on a weakly decreasing list. -/
def blockMove (m : ℕ) (l : List ℕ) : List ℕ :=
  if h : ∃ i, BlockAt m (durf l) (armOf l) (legOf l) i then
    dlist (durf l)
      (Function.update (armOf l) (Nat.find h) (rot m (armOf l (Nat.find h))))
      (Function.update (legOf l) (Nat.find h)
        (armOf l (Nat.find h) + legOf l (Nat.find h) - rot m (armOf l (Nat.find h))))
  else l

theorem supp_update {d : ℕ} {f : ℕ → ℕ} (hf : Supp d f) {i : ℕ} (hi : i < d) (y : ℕ) :
    Supp d (Function.update f i y) := by
  intro j hj
  rw [Function.update_of_ne (by omega)]
  exact hf j hj

/-- One step of the rule on `dlist d a b`, when `i` is the least block index. -/
theorem blockMove_dlist {m d : ℕ} {a b : ℕ → ℕ} (ha : Supp d a) (hb : Supp d b) {i : ℕ}
    (hi : BlockAt m d a b i) (hmin : ∀ j < i, ¬ BlockAt m d a b j) :
    blockMove m (dlist d a b) =
      dlist d (Function.update a i (rot m (a i)))
        (Function.update b i (a i + b i - rot m (a i))) := by
  have hex : ∃ j, BlockAt m (durf (dlist d a b)) (armOf (dlist d a b)) (legOf (dlist d a b)) j := by
    rw [durf_dlist, armOf_dlist b ha, legOf_dlist a hb]; exact ⟨i, hi⟩
  unfold blockMove
  rw [dif_pos hex]
  have hfind : Nat.find hex = i := by
    rw [Nat.find_eq_iff]
    simp only [durf_dlist, armOf_dlist b ha, legOf_dlist a hb]
    exact ⟨hi, hmin⟩
  simp only [hfind]
  simp only [durf_dlist, armOf_dlist b ha, legOf_dlist a hb]

/-- The state after `j` steps. -/
def iterA (m : ℕ) (a : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ := Function.update a i ((rot m)^[j] (a i))

def iterB (m : ℕ) (a b : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ :=
  Function.update b i (a i + b i - (rot m)^[j] (a i))

theorem blockMove_iter {m d : ℕ} (hm : 0 < m) {a b : ℕ → ℕ} (ha : Supp d a) (hb : Supp d b)
    {i : ℕ} (hi : BlockAt m d a b i) (hmin : ∀ j < i, ¬ BlockAt m d a b j) (j : ℕ) :
    blockMove m (dlist d (iterA m a i j) (iterB m a b i j)) =
      dlist d (iterA m a i (j + 1)) (iterB m a b i (j + 1)) := by
  have hle : (rot m)^[j] (a i) ≤ a i + b i := rot_le' hm hi.2 j
  have hsum : iterA m a i j i + iterB m a b i j i = a i + b i := by
    simp only [iterA, iterB, Function.update_self]; omega
  have hA : Supp d (iterA m a i j) := supp_update ha hi.1 _
  have hB : Supp d (iterB m a b i j) := supp_update hb hi.1 _
  have hblk : BlockAt m d (iterA m a i j) (iterB m a b i j) i := by
    refine ⟨hi.1, ?_⟩
    rw [hsum]; simp only [iterA, Function.update_self]
    exact iterate_inBlock hm hi.2 j
  have hmin' : ∀ k < i, ¬ BlockAt m d (iterA m a i j) (iterB m a b i j) k := by
    intro k hk
    have hki : k ≠ i := by omega
    simp only [BlockAt, iterA, iterB, Function.update_of_ne hki]
    exact hmin k hk
  rw [blockMove_dlist hA hB hblk hmin', hsum]
  simp only [iterA, iterB, Function.update_idem, Function.update_self]
  rw [Function.iterate_succ_apply']

theorem iterA_zero (m : ℕ) (a : ℕ → ℕ) (i : ℕ) : iterA m a i 0 = a := by
  simp [iterA]

theorem iterB_zero (m : ℕ) (a b : ℕ → ℕ) (i : ℕ) : iterB m a b i 0 = b := by
  simp [iterB]

theorem blockMove_iterate_dlist {m d : ℕ} (hm : 0 < m) {a b : ℕ → ℕ} (ha : Supp d a)
    (hb : Supp d b) {i : ℕ} (hi : BlockAt m d a b i) (hmin : ∀ j < i, ¬ BlockAt m d a b j)
    (j : ℕ) : (blockMove m)^[j] (dlist d a b) = dlist d (iterA m a i j) (iterB m a b i j) := by
  induction j with
  | zero => simp [iterA_zero, iterB_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, blockMove_iter hm ha hb hi hmin j]

/-- Off the domain the rule does nothing. -/
theorem blockMove_of_not {m : ℕ} {l : List ℕ}
    (h : ¬ ∃ i, BlockAt m (durf l) (armOf l) (legOf l) i) : blockMove m l = l := by
  unfold blockMove; rw [dif_neg h]

/-- **Order `m`.** On every partition, applying the rule `m` times is the identity. -/
theorem blockMove_iterate_self {m : ℕ} (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : (blockMove m)^[m] l = l := by
  by_cases h : ∃ i, BlockAt m (durf l) (armOf l) (legOf l) i
  · set d := durf l
    have hmin : ∀ j < Nat.find h, ¬ BlockAt m d (armOf l) (legOf l) j :=
      fun j hj => Nat.find_min h hj
    conv_lhs => rw [← dlist_data hs hpos]
    rw [blockMove_iterate_dlist hm (armOf_supp l) (legOf_supp l) (Nat.find_spec h) hmin m]
    have hA : iterA m (armOf l) (Nat.find h) m = armOf l := by
      simp [iterA, rot_iterate_self hm]
    have hB : iterB m (armOf l) (legOf l) (Nat.find h) m = legOf l := by
      simp [iterB, rot_iterate_self hm]
    rw [hA, hB, dlist_data hs hpos]
  · have : ∀ j, (blockMove m)^[j] l = l := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, blockMove_of_not h]
    exact this m

/-- The rule keeps partitions of `n` as partitions of `n`. -/
theorem blockMove_valid {m : ℕ} (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    (blockMove m l).Sorted (· ≥ ·) ∧ (∀ x ∈ blockMove m l, 0 < x) ∧
      (blockMove m l).sum = l.sum := by
  by_cases h : ∃ i, BlockAt m (durf l) (armOf l) (legOf l) i
  · set d := durf l
    have hmin : ∀ j < Nat.find h, ¬ BlockAt m d (armOf l) (legOf l) j :=
      fun j hj => Nat.find_min h hj
    have e1 := blockMove_iterate_dlist hm (armOf_supp l) (legOf_supp l) (Nat.find_spec h) hmin 1
    rw [Function.iterate_one, dlist_data hs hpos] at e1
    rw [e1]
    refine ⟨dlist_sorted _ _ _, fun x hx => dlist_pos hx, ?_⟩
    conv_rhs => rw [← dlist_data hs hpos]
    rw [dlist_sum, dlist_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = Nat.find h
    · subst hk
      have := rot_le' hm (Nat.find_spec h).2 1
      simp only [Function.iterate_one] at this
      simp only [iterA, iterB, Function.iterate_one, Function.update_self]
      congr 1; omega
    · simp only [iterA, iterB, Function.update_of_ne hk]
  · rw [blockMove_of_not h]; exact ⟨hs, hpos, rfl⟩

/-- **Rank.** On the domain the rule raises Dyson's rank by `1` modulo `m` (for odd `m`). -/
theorem lrank_blockMove {m : ℕ} (hm : Odd m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (h : ∃ i, BlockAt m (durf l) (armOf l) (legOf l) i) :
    ((lrank (blockMove m l) : ℤ) : ZMod m) = ((lrank l : ℤ) : ZMod m) + 1 := by
  have hm0 : 0 < m := hm.pos
  set d := durf l
  set i := Nat.find h
  have hmin : ∀ j < i, ¬ BlockAt m d (armOf l) (legOf l) j := fun j hj => Nat.find_min h hj
  have hi : BlockAt m d (armOf l) (legOf l) i := Nat.find_spec h
  have e1 := blockMove_iterate_dlist hm0 (armOf_supp l) (legOf_supp l) hi hmin 1
  rw [Function.iterate_one, dlist_data hs hpos] at e1
  rw [e1]
  conv_rhs => rw [← dlist_data hs hpos]
  rw [lrank_dlist, lrank_dlist]
  have hid : i ∈ Finset.range d := Finset.mem_range.2 hi.1
  have hle : rot m (armOf l i) ≤ armOf l i + legOf l i := by
    have := rot_le' hm0 hi.2 1; simpa using this
  rw [Finset.sum_eq_add_sum_diff_singleton hid (iterA m (armOf l) i 1),
    Finset.sum_eq_add_sum_diff_singleton hid (iterB m (armOf l) (legOf l) i 1),
    Finset.sum_eq_add_sum_diff_singleton hid (armOf l),
    Finset.sum_eq_add_sum_diff_singleton hid (legOf l)]
  have hA : ∑ x ∈ Finset.range d \ {i}, iterA m (armOf l) i 1 x = ∑ x ∈ Finset.range d \ {i}, armOf l x :=
    Finset.sum_congr rfl fun x hx => by
      simp only [iterA]; rw [Function.update_of_ne (by simpa using (Finset.mem_sdiff.1 hx).2)]
  have hB : ∑ x ∈ Finset.range d \ {i}, iterB m (armOf l) (legOf l) i 1 x =
      ∑ x ∈ Finset.range d \ {i}, legOf l x :=
    Finset.sum_congr rfl fun x hx => by
      simp only [iterB]; rw [Function.update_of_ne (by simpa using (Finset.mem_sdiff.1 hx).2)]
  rw [hA, hB]
  simp only [iterA, iterB, Function.update_self, Function.iterate_one]
  have key := two_rot hm (armOf l i)
  push_cast [Nat.cast_sub hle]
  linear_combination key

/-! ### The rank cycle on `Nat.Partition n` -/

/-- The parts of `p`, largest first. -/
def sortedParts {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)

theorem sortedParts_sorted {n : ℕ} (p : Nat.Partition n) : (sortedParts p).Sorted (· ≥ ·) :=
  Multiset.sort_sorted _ _

theorem coe_sortedParts {n : ℕ} (p : Nat.Partition n) : ((sortedParts p : List ℕ) : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

theorem sortedParts_pos {n : ℕ} (p : Nat.Partition n) : ∀ x ∈ sortedParts p, 0 < x := fun x hx =>
  p.parts_pos (by rw [← coe_sortedParts p]; exact Multiset.mem_coe.2 hx)

theorem sortedParts_sum {n : ℕ} (p : Nat.Partition n) : (sortedParts p).sum = n := by
  rw [← Multiset.sum_coe, coe_sortedParts, p.parts_sum]

theorem sortedParts_toPartition {n : ℕ} {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) : sortedParts (toPartition l hpos hsum) = l := by
  unfold sortedParts toPartition
  simp only
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ hs]

theorem toPartition_sortedParts {n : ℕ} (p : Nat.Partition n) :
    toPartition (sortedParts p) (sortedParts_pos p) (sortedParts_sum p) = p :=
  Nat.Partition.ext (coe_sortedParts p)

theorem rank_eq_lrank {n : ℕ} (p : Nat.Partition n) : rank p = lrank (sortedParts p) := by
  conv_lhs => rw [← toPartition_sortedParts p]
  exact rank_toPartition _ _ _

/-- The Durfee block rule on partitions of `n`. -/
def blockFun (m n : ℕ) (hm : 0 < m) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (blockMove m (sortedParts p))
    (blockMove_valid hm (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(blockMove_valid hm (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_blockFun {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) :
    sortedParts (blockFun m n hm p) = blockMove m (sortedParts p) :=
  sortedParts_toPartition (blockMove_valid hm (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem sortedParts_blockFun_iterate {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) (j : ℕ) :
    sortedParts ((blockFun m n hm)^[j] p) = (blockMove m)^[j] (sortedParts p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sortedParts_blockFun, ih]

theorem blockFun_iterate_self {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) :
    (blockFun m n hm)^[m] p = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_blockFun_iterate,
    blockMove_iterate_self hm (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

/-- **The Durfee block permutation** of the partitions of `n`. -/
def blockPerm (m n : ℕ) (hm : 0 < m) : Equiv.Perm (Nat.Partition n) where
  toFun := blockFun m n hm
  invFun := (blockFun m n hm)^[m - 1]
  left_inv p := by
    show (blockFun m n hm)^[m - 1] (blockFun m n hm p) = p
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
      blockFun_iterate_self]
  right_inv p := by
    show blockFun m n hm ((blockFun m n hm)^[m - 1] p) = p
    rw [← Function.iterate_succ_apply' (blockFun m n hm) (m - 1) p, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, blockFun_iterate_self]

/-- The partitions the rule moves: some arm multiplicity lies in a complete block. -/
def BlockDomain (m : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ i, BlockAt m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) i

/-- **Order `m`.** -/
theorem blockPerm_pow (m n : ℕ) (hm : 0 < m) : blockPerm m n hm ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  exact blockFun_iterate_self hm p

/-- **Rank.** For odd `m`, on its domain the permutation raises Dyson's rank by `1` mod `m`. -/
theorem rank_blockPerm {m n : ℕ} (hm : Odd m) {p : Nat.Partition n} (h : BlockDomain m p) :
    ((rank (blockPerm m n hm.pos p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  show ((rank (blockFun m n hm.pos p) : ℤ) : ZMod m) = _
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_blockFun]
  exact lrank_blockMove hm (sortedParts_sorted p) (sortedParts_pos p) h

/-- Off its domain the permutation is the identity. -/
theorem blockPerm_of_not {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n} (h : ¬ BlockDomain m p) :
    blockPerm m n hm p = p := by
  show blockFun m n hm p = p
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_blockFun, blockMove_of_not h, coe_sortedParts]

instance (m : ℕ) {n : ℕ} : DecidablePred (BlockDomain m (n := n)) := fun _ =>
  inferInstanceAs (Decidable (∃ i, BlockAt m _ _ _ i))

/-- The rule maps its domain into itself. -/
theorem blockDomain_blockPerm {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n} (h : BlockDomain m p) :
    BlockDomain m (blockPerm m n hm p) := by
  show BlockDomain m (blockFun m n hm p)
  unfold BlockDomain at h ⊢
  rw [sortedParts_blockFun]
  set l := sortedParts p
  set d := durf l
  have hmin : ∀ j < Nat.find h, ¬ BlockAt m d (armOf l) (legOf l) j := fun j hj => Nat.find_min h hj
  have hi : BlockAt m d (armOf l) (legOf l) (Nat.find h) := Nat.find_spec h
  have e1 := blockMove_iterate_dlist hm (armOf_supp l) (legOf_supp l) hi hmin 1
  rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p)] at e1
  have hA : Supp d (iterA m (armOf l) (Nat.find h) 1) := supp_update (armOf_supp l) hi.1 _
  have hB : Supp d (iterB m (armOf l) (legOf l) (Nat.find h) 1) := supp_update (legOf_supp l) hi.1 _
  rw [e1, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
  refine ⟨Nat.find h, hi.1, ?_⟩
  have hle := rot_le' hm hi.2 1
  simp only [Function.iterate_one] at hle
  simp only [iterA, iterB, Function.iterate_one, Function.update_self]
  rw [show rot m (armOf l (Nat.find h)) + (armOf l (Nat.find h) + legOf l (Nat.find h) -
      rot m (armOf l (Nat.find h))) = armOf l (Nat.find h) + legOf l (Nat.find h) by omega]
  exact inBlock_rot hm hi.2

theorem blockDomain_blockPerm_iff {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) :
    BlockDomain m p ↔ BlockDomain m (blockPerm m n hm p) := by
  refine ⟨blockDomain_blockPerm hm, fun h => ?_⟩
  by_contra hp
  rw [blockPerm_of_not hm hp] at h
  exact hp h

/-- **Equidistribution on the domain, for every `n`.** For odd `m`, the partitions moved by
the Durfee block rule are split equally among the `m` rank classes. So for every `n`, all of
the deviation from equidistribution, and for `n = 5k + 4` all of the content of the
Atkin–Swinnerton-Dyer theorem, lies in the partitions the rule leaves fixed. -/
theorem blockDomain_equidistributed {m : ℕ} (hm : Odd m) (n : ℕ) (a b : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // BlockDomain m p} =>
        ((rank p.1 : ℤ) : ZMod m) = a).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // BlockDomain m p} =>
        ((rank p.1 : ℤ) : ZMod m) = b).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  let σ : Equiv.Perm {p : Nat.Partition n // BlockDomain m p} :=
    (blockPerm m n hm.pos).subtypePerm (blockDomain_blockPerm_iff hm.pos)
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ
    (fun p => rank_blockPerm hm p.2) a b

end OPAC001
