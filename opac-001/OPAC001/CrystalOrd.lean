/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The crystal rule with the factors in another order

`OPAC001.Crystal` reads the leftover box `⊗_j B(r j)` with the factors in the order of part
sizes. Any other order gives another valid crystal structure on the same box. Here the order is
a bijection `σ d` of `{0, …, d−1}` (position ↦ part index) with inverse `τ d`. Every result of
`OPAC001.Crystal` holds again: the rule is a permutation of order `m` that raises Dyson's rank by
`1` modulo `m` on its domain. `OPAC001.GlaisherStar` uses an order in which every Glaisher pair
is adjacent, so that the rule never leaves a union of two-factor strings
(`OPAC001.CrystalBlock`).
-/
import OPAC001.CrystalBlock

namespace OPAC001

open Finset

/-- An order of the factors for every Durfee size. -/
structure DOrder where
  σ : ℕ → ℕ → ℕ
  τ : ℕ → ℕ → ℕ
  σ_lt : ∀ {d j}, j < d → σ d j < d
  τ_lt : ∀ {d x}, x < d → τ d x < d
  στ : ∀ {d x}, x < d → σ d (τ d x) = x
  τσ : ∀ {d j}, j < d → τ d (σ d j) = j

variable (O : DOrder)

theorem DOrder.sum_τ {d : ℕ} (f : ℕ → ℤ) : ∑ j ∈ range d, f (O.τ d j) = ∑ j ∈ range d, f j :=
  Finset.sum_nbij' (O.τ d) (O.σ d) (fun _ hx => Finset.mem_range.2 (O.τ_lt (Finset.mem_range.1 hx)))
    (fun _ hx => Finset.mem_range.2 (O.σ_lt (Finset.mem_range.1 hx)))
    (fun _ hx => O.στ (Finset.mem_range.1 hx)) (fun _ hx => O.τσ (Finset.mem_range.1 hx))
    (fun _ _ => rfl)

theorem DOrder.sum_σ {d : ℕ} (f : ℕ → ℤ) : ∑ j ∈ range d, f (O.σ d j) = ∑ j ∈ range d, f j :=
  Finset.sum_nbij' (O.σ d) (O.τ d) (fun _ hx => Finset.mem_range.2 (O.σ_lt (Finset.mem_range.1 hx)))
    (fun _ hx => Finset.mem_range.2 (O.τ_lt (Finset.mem_range.1 hx)))
    (fun _ hx => O.τσ (Finset.mem_range.1 hx)) (fun _ hx => O.στ (Finset.mem_range.1 hx))
    (fun _ _ => rfl)

def rrO (m d : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ := rr m a b (O.σ d j)
def ccO (m d : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ := cc m a b (O.σ d j)
theorem ccO_apply (m d : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ccO O m d a b j = cc m a b (O.σ d j) := rfl

def sigO (m d : ℕ) (a b : ℕ → ℕ) : ℕ × ℕ := scan (rrO O m d a b) (ccO O m d a b) d

/-- The reordered crystal condition. -/
def CrystalAtO (m d : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧
    InBlock m ((sigO O m d a b).1 + (sigO O m d a b).2) (sigO O m d a b).2

instance (m d : ℕ) (a b : ℕ → ℕ) : Decidable (CrystalAtO O m d a b) := by
  unfold CrystalAtO InBlock; infer_instance

def armAtO (m d : ℕ) (a b : ℕ → ℕ) (k j : ℕ) : ℕ :=
  if j < d then base m (a j + b j) + cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j) else a j

def legAtO (m d : ℕ) (a b : ℕ → ℕ) (k j : ℕ) : ℕ :=
  if j < d then a j + b j - (base m (a j + b j) + cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j))
  else b j

/-- **The reordered crystal rule.** -/
def crystalMoveO (m : ℕ) (l : List ℕ) : List ℕ :=
  if CrystalAtO O m (durf l) (armOf l) (legOf l) then
    dlist (durf l)
      (armAtO O m (durf l) (armOf l) (legOf l) (rot m (sigO O m (durf l) (armOf l) (legOf l)).2))
      (legAtO O m (durf l) (armOf l) (legOf l) (rot m (sigO O m (durf l) (armOf l) (legOf l)).2))
  else l

section box

variable {m d : ℕ} {a b : ℕ → ℕ}

theorem ccO_le_rrO (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    ∀ j < d, ccO O m d a b j ≤ rrO O m d a b j := fun j hj =>
  cc_le_rr hnb (O.σ d j) (O.σ_lt hj)

theorem cmoveO_le (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) {j : ℕ} (hj : j < d) :
    base m (a j + b j) + cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j) ≤ a j + b j := by
  have h1 := cmove_le (rrO O m d a b) k (ccO_le_rrO O hnb) (O.τ d j) (O.τ_lt hj)
  have h2 := base_le_of_not (hnb j hj)
  rw [rrO, O.στ hj, rr_apply] at h1; omega

theorem armAtO_of_lt {k j : ℕ} (hj : j < d) :
    armAtO O m d a b k j = base m (a j + b j) + cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j) := by
  simp only [armAtO, if_pos hj]

theorem legAtO_of_lt {k j : ℕ} (hj : j < d) :
    legAtO O m d a b k j =
      a j + b j - (base m (a j + b j) + cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j)) := by
  simp only [legAtO, if_pos hj]

theorem armAtO_add_legAtO (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) {j : ℕ}
    (hj : j < d) : armAtO O m d a b k j + legAtO O m d a b k j = a j + b j := by
  have := cmoveO_le O hnb k hj
  rw [armAtO_of_lt O hj, legAtO_of_lt O hj]; omega

theorem armAtO_add_legAtO_all (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k j : ℕ) :
    armAtO O m d a b k j + legAtO O m d a b k j = a j + b j := by
  by_cases hj : j < d
  · exact armAtO_add_legAtO O hnb k hj
  · simp only [armAtO, legAtO, if_neg hj]

theorem supp_armAtO (ha : Supp d a) (k : ℕ) : Supp d (armAtO O m d a b k) := fun j hj => by
  simp only [armAtO, if_neg (show ¬ j < d by omega)]; exact ha j hj

theorem supp_legAtO (hb : Supp d b) (k : ℕ) : Supp d (legAtO O m d a b k) := fun j hj => by
  simp only [legAtO, if_neg (show ¬ j < d by omega)]; exact hb j hj

theorem armAtO_self (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    armAtO O m d a b (sigO O m d a b).2 = a := by
  funext j
  unfold armAtO sigO
  rw [cmove_self _ (ccO_le_rrO O hnb)]
  split_ifs with hj
  · have := base_le_of_not (hnb j hj); rw [ccO, O.στ hj, cc_apply]; omega
  · rfl

theorem legAtO_self (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    legAtO O m d a b (sigO O m d a b).2 = b := by
  funext j
  unfold legAtO sigO
  rw [cmove_self _ (ccO_le_rrO O hnb)]
  split_ifs with hj
  · have := base_le_of_not (hnb j hj); rw [ccO, O.στ hj, cc_apply]; omega
  · rfl

theorem notInBlock_atO (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) :
    ∀ j < d, ¬ InBlock m (armAtO O m d a b k j + legAtO O m d a b k j) (armAtO O m d a b k j) := by
  intro j hj
  rw [armAtO_add_legAtO O hnb k hj]
  unfold InBlock
  rw [armAtO_of_lt O hj]
  unfold base; omega

theorem rrO_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) :
    ∀ j < d, rrO O m d (armAtO O m d a b k) (legAtO O m d a b k) j = rrO O m d a b j :=
  fun j hj => by unfold rrO; rw [rr_apply, rr_apply, armAtO_add_legAtO O hnb k (O.σ_lt hj)]

theorem ccO_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) :
    ∀ j < d, ccO O m d (armAtO O m d a b k) (legAtO O m d a b k) j =
      cmove (rrO O m d a b) d (ccO O m d a b) k j := fun j hj => by
  rw [ccO_apply, cc_apply, armAtO_add_legAtO O hnb k (O.σ_lt hj), armAtO_of_lt O (O.σ_lt hj), O.τσ hj]
  omega

theorem sigO_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2) :
    sigO O m d (armAtO O m d a b k) (legAtO O m d a b k) =
      ((sigO O m d a b).1 + (sigO O m d a b).2 - k, k) := by
  unfold sigO
  rw [scan_congr₂ (rrO_at O hnb k) (ccO_at O hnb k)]
  exact scan_cmove _ (ccO_le_rrO O hnb) hk

theorem armAtO_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k k' : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2)
    (hk' : k' ≤ (sigO O m d a b).1 + (sigO O m d a b).2) :
    armAtO O m d (armAtO O m d a b k) (legAtO O m d a b k) k' = armAtO O m d a b k' := by
  funext j
  by_cases hj : j < d
  · have e := cmove_congr₂ k' (rrO_at O hnb k) (ccO_at O hnb k) (O.τ d j) (O.τ_lt hj)
    rw [armAtO_of_lt O (a := armAtO O m d a b k) (b := legAtO O m d a b k) hj,
      armAtO_add_legAtO O hnb k hj, e, cmove_cmove _ (ccO_le_rrO O hnb) hk hk', armAtO_of_lt O hj]
  · simp only [armAtO, if_neg hj]

theorem legAtO_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k k' : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2)
    (hk' : k' ≤ (sigO O m d a b).1 + (sigO O m d a b).2) :
    legAtO O m d (armAtO O m d a b k) (legAtO O m d a b k) k' = legAtO O m d a b k' := by
  funext j
  by_cases hj : j < d
  · have e := cmove_congr₂ k' (rrO_at O hnb k) (ccO_at O hnb k) (O.τ d j) (O.τ_lt hj)
    rw [legAtO_of_lt O (a := armAtO O m d a b k) (b := legAtO O m d a b k) hj,
      armAtO_add_legAtO O hnb k hj, e, cmove_cmove _ (ccO_le_rrO O hnb) hk hk', legAtO_of_lt O hj]
  · simp only [legAtO, if_neg hj]

theorem crystalMoveO_at (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hc : CrystalAtO O m d a b)
    {k : ℕ} (hk : InBlock m ((sigO O m d a b).1 + (sigO O m d a b).2) k) :
    crystalMoveO O m (dlist d (armAtO O m d a b k) (legAtO O m d a b k)) =
      dlist d (armAtO O m d a b (rot m k)) (legAtO O m d a b (rot m k)) := by
  have hk0 := le_of_inBlock hk
  have hA := supp_armAtO O (b := b) (m := m) ha k
  have hB := supp_legAtO O (a := a) (m := m) hb k
  have hsig := sigO_at O hc.1 hk0
  have hc' : CrystalAtO O m d (armAtO O m d a b k) (legAtO O m d a b k) := by
    refine ⟨notInBlock_atO O hc.1 k, ?_⟩
    rw [hsig]; simp only
    rw [show (sigO O m d a b).1 + (sigO O m d a b).2 - k + k = (sigO O m d a b).1 + (sigO O m d a b).2 by
      omega]
    exact hk
  unfold crystalMoveO
  rw [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB, if_pos hc', hsig]
  simp only
  rw [armAtO_at O hc.1 hk0 (le_of_inBlock (inBlock_rot hm hk)),
    legAtO_at O hc.1 hk0 (le_of_inBlock (inBlock_rot hm hk))]

theorem crystalMoveO_iterate_dlist (hm : 0 < m) (ha : Supp d a) (hb : Supp d b)
    (hc : CrystalAtO O m d a b) (j : ℕ) :
    (crystalMoveO O m)^[j] (dlist d a b) =
      dlist d (armAtO O m d a b ((rot m)^[j] (sigO O m d a b).2))
        (legAtO O m d a b ((rot m)^[j] (sigO O m d a b).2)) := by
  induction j with
  | zero => simp only [Function.iterate_zero, id, armAtO_self O hc.1, legAtO_self O hc.1]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, crystalMoveO_at O hm ha hb hc (iterate_inBlock hm hc.2 j),
      Function.iterate_succ_apply']

theorem lrank_atO (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2) :
    (lrank (dlist d (armAtO O m d a b k) (legAtO O m d a b k)) : ℤ) =
      ∑ j ∈ range d, (2 * (base m (a j + b j) : ℤ) - ((a j + b j : ℕ) : ℤ)) +
        2 * ((∑ j ∈ range d, (cc m a b j : ℤ)) + k - (sigO O m d a b).2) := by
  have hS0 : ∑ j ∈ range d, (cmove (rrO O m d a b) d (ccO O m d a b) k j : ℤ) =
      ∑ j ∈ range d, (ccO O m d a b j : ℤ) + k - (sigO O m d a b).2 :=
    sum_cmove (rrO O m d a b) (ccO_le_rrO O hnb) hk
  have hS : ∑ j ∈ range d, (cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j) : ℤ) =
      ∑ j ∈ range d, (cc m a b j : ℤ) + k - (sigO O m d a b).2 := by
    rw [O.sum_τ (fun j => (cmove (rrO O m d a b) d (ccO O m d a b) k j : ℤ)), hS0]
    unfold ccO
    rw [O.sum_σ (fun j => (cc m a b j : ℤ))]
  have hA : ∑ j ∈ range d, (armAtO O m d a b k j : ℤ) =
      ∑ j ∈ range d, (base m (a j + b j) : ℤ) +
        ∑ j ∈ range d, (cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [armAtO_of_lt O (Finset.mem_range.1 hj)]; push_cast; ring
  have hB : ∑ j ∈ range d, (legAtO O m d a b k j : ℤ) =
      ∑ j ∈ range d, ((a j + b j : ℕ) : ℤ) - ∑ j ∈ range d, (base m (a j + b j) : ℤ) -
        ∑ j ∈ range d, (cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d j) : ℤ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := cmoveO_le O hnb k (Finset.mem_range.1 hj)
    rw [legAtO_of_lt O (Finset.mem_range.1 hj), Nat.cast_sub this]; push_cast; ring
  rw [lrank_dlist, Nat.cast_sum, Nat.cast_sum, hA, hB, Finset.sum_sub_distrib, ← Finset.mul_sum, hS]
  ring

end box

theorem crystalMoveO_iterate_self {m : ℕ} (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : (crystalMoveO O m)^[m] l = l := by
  by_cases h : CrystalAtO O m (durf l) (armOf l) (legOf l)
  · conv_lhs => rw [← dlist_data hs hpos]
    rw [crystalMoveO_iterate_dlist O hm (armOf_supp l) (legOf_supp l) h m, rot_iterate_self hm,
      armAtO_self O h.1, legAtO_self O h.1, dlist_data hs hpos]
  · have : ∀ j, (crystalMoveO O m)^[j] l = l := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]; unfold crystalMoveO; rw [if_neg h]
    exact this m

theorem crystalMoveO_valid {m : ℕ} {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (crystalMoveO O m l).Sorted (· ≥ ·) ∧ (∀ x ∈ crystalMoveO O m l, 0 < x) ∧
      (crystalMoveO O m l).sum = l.sum := by
  unfold crystalMoveO
  split_ifs with h
  · refine ⟨dlist_sorted _ _ _, fun x hx => dlist_pos hx, ?_⟩
    conv_rhs => rw [← dlist_data hs hpos]
    rw [dlist_sum, dlist_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [armAtO_add_legAtO O h.1 _ (Finset.mem_range.1 hk)]
  · exact ⟨hs, hpos, rfl⟩

theorem lrank_crystalMoveO {m : ℕ} (hm : Odd m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (h : CrystalAtO O m (durf l) (armOf l) (legOf l)) :
    ((lrank (crystalMoveO O m l) : ℤ) : ZMod m) = ((lrank l : ℤ) : ZMod m) + 1 := by
  have hm0 : 0 < m := hm.pos
  set d := durf l
  set F := (sigO O m d (armOf l) (legOf l)).2
  have hF : F ≤ (sigO O m d (armOf l) (legOf l)).1 + F := Nat.le_add_left _ _
  have hR : rot m F ≤ (sigO O m d (armOf l) (legOf l)).1 + F := le_of_inBlock (inBlock_rot hm0 h.2)
  have e1 : crystalMoveO O m l = dlist d (armAtO O m d (armOf l) (legOf l) (rot m F))
      (legAtO O m d (armOf l) (legOf l) (rot m F)) := by
    unfold crystalMoveO; rw [if_pos h]
  have e0 : l = dlist d (armAtO O m d (armOf l) (legOf l) F) (legAtO O m d (armOf l) (legOf l) F) := by
    rw [armAtO_self O h.1, legAtO_self O h.1, dlist_data hs hpos]
  have r1 := lrank_atO O h.1 hR
  have r0 := lrank_atO O h.1 hF
  rw [e1]
  conv_rhs => rw [e0]
  rw [r1, r0]
  push_cast
  linear_combination two_rot hm F

/-- The reordered crystal rule on partitions of `n`. -/
def crystalFunO (m n : ℕ) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (crystalMoveO O m (sortedParts p))
    (crystalMoveO_valid O (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(crystalMoveO_valid O (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_crystalFunO (m : ℕ) {n : ℕ} (p : Nat.Partition n) :
    sortedParts (crystalFunO O m n p) = crystalMoveO O m (sortedParts p) :=
  sortedParts_toPartition (crystalMoveO_valid O (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem sortedParts_crystalFunO_iterate (m : ℕ) {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    sortedParts ((crystalFunO O m n)^[j] p) = (crystalMoveO O m)^[j] (sortedParts p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sortedParts_crystalFunO, ih]

theorem crystalFunO_iterate_self {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) :
    (crystalFunO O m n)^[m] p = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_crystalFunO_iterate,
    crystalMoveO_iterate_self O hm (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

/-- **The reordered crystal permutation.** -/
def crystalPermO (m n : ℕ) (hm : 0 < m) : Equiv.Perm (Nat.Partition n) where
  toFun := crystalFunO O m n
  invFun := (crystalFunO O m n)^[m - 1]
  left_inv p := by
    show (crystalFunO O m n)^[m - 1] (crystalFunO O m n p) = p
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
      crystalFunO_iterate_self O hm]
  right_inv p := by
    show crystalFunO O m n ((crystalFunO O m n)^[m - 1] p) = p
    rw [← Function.iterate_succ_apply' (crystalFunO O m n) (m - 1) p, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, crystalFunO_iterate_self O hm]

def CrystalDomainO (m : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  CrystalAtO O m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p))

instance (m : ℕ) {n : ℕ} : DecidablePred (CrystalDomainO O m (n := n)) := fun _ =>
  inferInstanceAs (Decidable (CrystalAtO _ _ _ _ _))

theorem crystalPermO_pow (m n : ℕ) (hm : 0 < m) : crystalPermO O m n hm ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  exact crystalFunO_iterate_self O hm p

theorem rank_crystalPermO {m n : ℕ} (hm : Odd m) {p : Nat.Partition n} (h : CrystalDomainO O m p) :
    ((rank (crystalPermO O m n hm.pos p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  show ((rank (crystalFunO O m n p) : ℤ) : ZMod m) = _
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_crystalFunO]
  exact lrank_crystalMoveO O hm (sortedParts_sorted p) (sortedParts_pos p) h

theorem crystalPermO_of_not {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n}
    (h : ¬ CrystalDomainO O m p) : crystalPermO O m n hm p = p := by
  show crystalFunO O m n p = p
  have h' : ¬ CrystalAtO O m (durf (sortedParts p)) (armOf (sortedParts p))
      (legOf (sortedParts p)) := h
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_crystalFunO]
  unfold crystalMoveO; rw [if_neg h', coe_sortedParts]

theorem crystalDomainO_crystalPermO {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n}
    (h : CrystalDomainO O m p) : CrystalDomainO O m (crystalPermO O m n hm p) := by
  show CrystalDomainO O m (crystalFunO O m n p)
  unfold CrystalDomainO at h ⊢
  rw [sortedParts_crystalFunO]
  set l := sortedParts p
  have e1 := crystalMoveO_iterate_dlist O hm (armOf_supp l) (legOf_supp l) h 1
  rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p)] at e1
  have hk := inBlock_rot hm h.2
  have hA := supp_armAtO O (m := m) (b := legOf l) (armOf_supp l)
    (rot m (sigO O m (durf l) (armOf l) (legOf l)).2)
  have hB := supp_legAtO O (m := m) (a := armOf l) (legOf_supp l)
    (rot m (sigO O m (durf l) (armOf l) (legOf l)).2)
  rw [e1, Function.iterate_one, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
  refine ⟨notInBlock_atO O h.1 _, ?_⟩
  rw [sigO_at O h.1 (le_of_inBlock hk)]
  simp only
  rw [show (sigO O m (durf l) (armOf l) (legOf l)).1 + (sigO O m (durf l) (armOf l) (legOf l)).2 -
      rot m (sigO O m (durf l) (armOf l) (legOf l)).2 + rot m (sigO O m (durf l) (armOf l) (legOf l)).2 =
      (sigO O m (durf l) (armOf l) (legOf l)).1 + (sigO O m (durf l) (armOf l) (legOf l)).2 by
    have := le_of_inBlock hk; omega]
  exact hk

theorem not_blockDomain_of_crystalDomainO {m n : ℕ} {p : Nat.Partition n}
    (h : CrystalDomainO O m p) : ¬ BlockDomain m p := fun ⟨i, hi, hb⟩ => h.1 i hi hb

end OPAC001
