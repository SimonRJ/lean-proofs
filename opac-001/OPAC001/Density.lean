/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The Durfee block rule moves almost every partition

Let `U(n)` be the number of partitions of `n` that the Durfee block rule leaves fixed
(`¬ BlockDomain m p`). Look at the chain for parts of size `1`: `s₀ = a₀ + b₀`, with
`Q = ⌊(s₀ + 1)/m⌋`.

* If `Q ≥ K`, lowering `a₀` by `m j` (`j = 0, …, K`) gives `K + 1` distinct partitions of `n`,
  and different fixed partitions give disjoint groups. So there are at most `p(n)/(K + 1)`
  such partitions (`card_fixed_large_mul`).
* If `Q < K`, the partition has fewer than `m K` parts equal to `1`, and there are at most
  `p(n) - p(n - m K)` such partitions (`card_fixed_small`).

So `(K + 1) U(n) ≤ p(n) + (K + 1) (p(n) - p(n - m K))` (`card_fixed_le`), for every `n`.
With the classical fact `p(n - c)/p(n) → 1` (Hardy–Ramanujan; not in Mathlib and taken here
as the explicit hypothesis `PartitionRatioLimit`), `U(n)/p(n) → 0` (`fixed_density_zero`).
-/
import OPAC001.DurfeeBlocks
import Mathlib.Analysis.SpecificLimits.Basic

namespace OPAC001

open Finset

/-- `p(n)`, the number of partitions of `n`. -/
abbrev pnum (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The partitions of `n` fixed by the Durfee block rule. -/
def fixedSet (m n : ℕ) : Finset (Nat.Partition n) := univ.filter fun p => ¬ BlockDomain m p

/-! ### Partitions with few parts equal to `1` -/

/-- Add `M` parts equal to `1`. -/
def addOnes {k n : ℕ} (M : ℕ) (h : k + M = n) (q : Nat.Partition k) : Nat.Partition n where
  parts := q.parts + Multiset.replicate M 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.1 hi with h | h
    · exact q.parts_pos h
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  parts_sum := by simp [q.parts_sum, ← h]

theorem card_few_ones (n M : ℕ) (hM : M ≤ n) :
    (univ.filter fun p : Nat.Partition n => p.parts.count 1 < M).card ≤ pnum n - pnum (n - M) := by
  have hn : n - M + M = n := Nat.sub_add_cancel hM
  -- partitions with at least `M` ones contain a copy of every partition of `n - M`
  have hinj : pnum (n - M) ≤ (univ.filter fun p : Nat.Partition n => ¬ p.parts.count 1 < M).card := by
    rw [pnum, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun q => addOnes M hn q) ?_ ?_
    · intro q _
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      show ¬ (q.parts + Multiset.replicate M 1).count 1 < M
      rw [Multiset.count_add, Multiset.count_replicate_self]; omega
    · intro q _ q' _ h
      have := congrArg Nat.Partition.parts h
      simp only [addOnes] at this
      exact Nat.Partition.ext (add_right_cancel this)
  have htot := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (Nat.Partition n))) (fun p : Nat.Partition n => p.parts.count 1 < M)
  rw [Finset.card_univ] at htot
  unfold pnum at hinj ⊢
  omega

/-! ### Data of a partition -/

theorem one_le_durf {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) : 1 ≤ durf (sortedParts p) := by
  set l := sortedParts p
  have hlen : 1 ≤ l.length := by
    by_contra h
    have h0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs := sortedParts_sum p
    rw [show sortedParts p = l from rfl, h0] at hs
    simp at hs
    omega
  have hhead : 1 ≤ l.getD 0 0 := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact sortedParts_pos p _ (List.getElem_mem _)
  exact Nat.le_findGreatest (P := fun j => j ≤ l.getD (j - 1) 0) hlen hhead

theorem dlist_sortedParts {n : ℕ} (p : Nat.Partition n) :
    dlist (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) = sortedParts p :=
  dlist_data (sortedParts_sorted p) (sortedParts_pos p)

/-- For a fixed partition (with `d ≥ 1`), `a₀` lies in the remainder of its chain. -/
theorem fixed_a0 {m n : ℕ} {p : Nat.Partition n} (hp : ¬ BlockDomain m p)
    (hd : 1 ≤ durf (sortedParts p)) :
    m * ((armOf (sortedParts p) 0 + legOf (sortedParts p) 0 + 1) / m) ≤ armOf (sortedParts p) 0 := by
  by_contra h
  exact hp ⟨0, by omega, by unfold InBlock; omega⟩

/-- The count of `1`s is at most `b₀ + 1`. -/
theorem count_one_le {n : ℕ} (p : Nat.Partition n) (hd : 1 ≤ durf (sortedParts p)) :
    p.parts.count 1 ≤ legOf (sortedParts p) 0 + 1 := by
  have hc : p.parts.count 1 = (sortedParts p).count 1 := by
    rw [← coe_sortedParts p, Multiset.coe_count]
  have hcount : (sortedParts p).count 1 =
      (topList (durf (sortedParts p)) (armOf (sortedParts p))).count 1 + legOf (sortedParts p) 0 := by
    conv_lhs => rw [← dlist_sortedParts p]
    rw [dlist, List.count_append, count_legList, if_pos ⟨le_rfl, hd⟩]
  have htop : (topList (durf (sortedParts p)) (armOf (sortedParts p))).count 1 ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hd with h | h
    · calc _ ≤ (topList (durf (sortedParts p)) (armOf (sortedParts p))).length :=
            List.count_le_length
        _ = 1 := by rw [topList_length]; omega
    · rw [List.count_eq_zero.2]
      · omega
      · intro hmem
        simp only [topList, List.mem_map, List.mem_range] at hmem
        obtain ⟨j, -, hj⟩ := hmem
        have := le_topRow (durf (sortedParts p)) (armOf (sortedParts p)) j
        omega
  omega

/-! ### Lowering `a₀` by multiples of `m` -/

/-- Move `m j` parts of size `1` from the arm to the leg (when possible). -/
def lowerA (m : ℕ) {n : ℕ} (p : Nat.Partition n) (j : ℕ) : Nat.Partition n :=
  if h : m * j ≤ armOf (sortedParts p) 0 ∧ 1 ≤ durf (sortedParts p) then
    toPartition
      (dlist (durf (sortedParts p))
        (Function.update (armOf (sortedParts p)) 0 (armOf (sortedParts p) 0 - m * j))
        (Function.update (legOf (sortedParts p)) 0 (legOf (sortedParts p) 0 + m * j)))
      (fun _ hx => dlist_pos hx)
      (by
        have h1 := sortedParts_sum p
        rw [← dlist_sortedParts p, dlist_sum] at h1
        rw [dlist_sum]
        refine Eq.trans ?_ h1
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; simp only [Function.update_self]; congr 1; omega
        · simp only [Function.update_of_ne hi])
  else p

theorem sortedParts_lowerA {m n : ℕ} {p : Nat.Partition n} {j : ℕ}
    (h : m * j ≤ armOf (sortedParts p) 0 ∧ 1 ≤ durf (sortedParts p)) :
    sortedParts (lowerA m p j) =
      dlist (durf (sortedParts p))
        (Function.update (armOf (sortedParts p)) 0 (armOf (sortedParts p) 0 - m * j))
        (Function.update (legOf (sortedParts p)) 0 (legOf (sortedParts p) 0 + m * j)) := by
  unfold lowerA; rw [dif_pos h]; exact sortedParts_toPartition (dlist_sorted _ _ _) _ _

/-- The fixed partitions whose chain for `1` has at least `K` complete blocks. -/
def fixedLarge (m n K : ℕ) : Finset (Nat.Partition n) :=
  (fixedSet m n).filter fun p =>
    K ≤ (armOf (sortedParts p) 0 + legOf (sortedParts p) 0 + 1) / m

/-- Injectivity of lowering, at the level of Durfee data. -/
theorem lower_data_inj {m d d' j j' : ℕ} (hm : 0 < m) {a b a' b' : ℕ → ℕ}
    (hd : 1 ≤ d) (hd' : 1 ≤ d') (ha : Supp d a) (hb : Supp d b) (ha' : Supp d' a') (hb' : Supp d' b')
    (hfix : m * ((a 0 + b 0 + 1) / m) ≤ a 0) (hfix' : m * ((a' 0 + b' 0 + 1) / m) ≤ a' 0)
    (hmj : m * j ≤ a 0) (hmj' : m * j' ≤ a' 0)
    (e : dlist d (Function.update a 0 (a 0 - m * j)) (Function.update b 0 (b 0 + m * j)) =
      dlist d' (Function.update a' 0 (a' 0 - m * j')) (Function.update b' 0 (b' 0 + m * j'))) :
    d = d' ∧ a = a' ∧ b = b' ∧ j = j' := by
  have hD : d = d' := by
    have := congrArg durf e; rwa [durf_dlist, durf_dlist] at this
  subst hD
  have hA := congrArg armOf e
  have hB := congrArg legOf e
  rw [armOf_dlist _ (supp_update ha (by omega) _), armOf_dlist _ (supp_update ha' (by omega) _)] at hA
  rw [legOf_dlist _ (supp_update hb (by omega) _), legOf_dlist _ (supp_update hb' (by omega) _)] at hB
  have hA0 := congrFun hA 0
  have hB0 := congrFun hB 0
  simp only [Function.update_self] at hA0 hB0
  have hs : a 0 + b 0 = a' 0 + b' 0 := by omega
  have hQ : (a' 0 + b' 0 + 1) / m = (a 0 + b 0 + 1) / m := by rw [hs]
  rw [hQ] at hfix'
  have hlt : a 0 + b 0 + 1 < m * ((a 0 + b 0 + 1) / m + 1) := Nat.lt_mul_div_succ _ hm
  rw [Nat.mul_succ] at hlt
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with h | h | h
    · have := Nat.mul_le_mul_left m (show j + 1 ≤ j' by omega); rw [Nat.mul_succ] at this; omega
    · exact h
    · have := Nat.mul_le_mul_left m (show j' + 1 ≤ j by omega); rw [Nat.mul_succ] at this; omega
  subst hjj
  refine ⟨rfl, ?_, ?_, rfl⟩
  · funext i
    by_cases hi : i = 0
    · subst hi; omega
    · have := congrFun hA i; simpa [Function.update_of_ne hi] using this
  · funext i
    by_cases hi : i = 0
    · subst hi; omega
    · have := congrFun hB i; simpa [Function.update_of_ne hi] using this

theorem card_fixedLarge_mul {m n K : ℕ} (hm : 0 < m) (hn : 1 ≤ n) :
    (fixedLarge m n K).card * (K + 1) ≤ pnum n := by
  rw [← Finset.card_range (K + 1), ← Finset.card_product, pnum, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x => lowerA m x.1 x.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨p, j⟩ hpj ⟨p', j'⟩ hpj' heq
  simp only [coe_product, Set.mem_prod, mem_coe, fixedLarge, fixedSet, mem_filter, mem_univ,
    true_and, mem_range] at hpj hpj'
  obtain ⟨⟨hfix, hK⟩, hj⟩ := hpj
  obtain ⟨⟨hfix', hK'⟩, hj'⟩ := hpj'
  simp only at heq
  have hd := one_le_durf hn p
  have hd' := one_le_durf hn p'
  have ha := fixed_a0 hfix hd
  have ha' := fixed_a0 hfix' hd'
  have hmj : m * j ≤ armOf (sortedParts p) 0 :=
    le_trans (Nat.mul_le_mul_left m (by omega)) (le_trans (Nat.mul_le_mul_left m hK) ha)
  have hmj' : m * j' ≤ armOf (sortedParts p') 0 :=
    le_trans (Nat.mul_le_mul_left m (by omega)) (le_trans (Nat.mul_le_mul_left m hK') ha')
  have e := congrArg sortedParts heq
  rw [sortedParts_lowerA ⟨hmj, hd⟩, sortedParts_lowerA ⟨hmj', hd'⟩] at e
  obtain ⟨hD, hA, hB, hJ⟩ := lower_data_inj hm hd hd' (armOf_supp _) (legOf_supp _)
    (armOf_supp _) (legOf_supp _) ha ha' hmj hmj' e
  have hl : sortedParts p = sortedParts p' := by
    rw [← dlist_sortedParts p, ← dlist_sortedParts p', hD, hA, hB]
  have : p = p' := by
    apply Nat.Partition.ext
    rw [← coe_sortedParts p, ← coe_sortedParts p', hl]
  simp [this, hJ]

/-- `p(n - c) ≤ p(n)`. -/
theorem pnum_sub_le (n c : ℕ) : pnum (n - c) ≤ pnum n := by
  by_cases hc : c ≤ n
  · rw [pnum, pnum, ← Finset.card_univ, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun q => addOnes c (Nat.sub_add_cancel hc) q)
      (fun _ _ => mem_univ _) ?_
    intro q _ q' _ h
    have := congrArg Nat.Partition.parts h
    simp only [addOnes] at this
    exact Nat.Partition.ext (add_right_cancel this)
  · rw [show n - c = 0 by omega]
    exact Fintype.card_pos_iff.2 ⟨Nat.Partition.indiscrete n⟩

theorem pnum_pos (n : ℕ) : 0 < pnum n := Fintype.card_pos_iff.2 ⟨Nat.Partition.indiscrete n⟩

theorem card_fixed_small {m n K : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (hK : m * K ≤ n) :
    ((fixedSet m n).filter fun p =>
        ¬ K ≤ (armOf (sortedParts p) 0 + legOf (sortedParts p) 0 + 1) / m).card ≤
      pnum n - pnum (n - m * K) := by
  refine le_trans (Finset.card_le_card ?_) (card_few_ones n (m * K) hK)
  intro p hp
  simp only [fixedSet, mem_filter, mem_univ, true_and, not_le] at hp ⊢
  have hd := one_le_durf hn p
  have h1 := count_one_le p hd
  have h2 := (Nat.div_lt_iff_lt_mul hm).1 hp.2
  rw [Nat.mul_comm] at h2
  omega

/-- **The counting inequality, for every `n`.** For `m ≥ 1`, `K ≥ 0` and `m K ≤ n`:
`(K + 1) · U(n) ≤ p(n) + (K + 1) · (p(n) - p(n - m K))`. -/
theorem card_fixed_le {m n K : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (hK : m * K ≤ n) :
    (K + 1) * (fixedSet m n).card ≤ pnum n + (K + 1) * (pnum n - pnum (n - m * K)) := by
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := fixedSet m n)
    (fun p => K ≤ (armOf (sortedParts p) 0 + legOf (sortedParts p) 0 + 1) / m)
  have hL := card_fixedLarge_mul (m := m) (K := K) hm hn
  have hS := card_fixed_small hm hn hK
  unfold fixedLarge at hL
  rw [← hsplit, Nat.mul_add]
  have := Nat.mul_le_mul_left (K + 1) hS
  nlinarith

/-- The classical limit `p(n - c)/p(n) → 1` for each fixed `c` (a consequence of the
Hardy–Ramanujan asymptotic formula; not proved in this project). -/
def PartitionRatioLimit : Prop :=
  ∀ c : ℕ, Filter.Tendsto (fun n => (pnum (n - c) : ℝ) / pnum n) Filter.atTop (nhds 1)

/-- **Density one.** Assuming the classical limit `p(n - c)/p(n) → 1`, the share of partitions
of `n` fixed by the Durfee block rule tends to `0`. -/
theorem fixed_density_zero {m : ℕ} (hm : 0 < m) (hlim : PartitionRatioLimit) :
    Filter.Tendsto (fun n => ((fixedSet m n).card : ℝ) / pnum n) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hKε⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim (m * K)) (ε / 2) (half_pos hε)
  refine ⟨max N (m * K + 1), fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : m * K + 1 ≤ n := le_of_max_le_right hn
  have hineq := card_fixed_le (m := m) (n := n) (K := K) hm (by omega) (by omega)
  have hle := pnum_sub_le n (m * K)
  have hp : (0 : ℝ) < pnum n := by exact_mod_cast pnum_pos n
  have hr := hN n hnN
  rw [Real.dist_eq] at hr ⊢
  have hcast : ((K + 1) * (fixedSet m n).card : ℝ) ≤
      pnum n + (K + 1) * ((pnum n : ℝ) - pnum (n - m * K)) := by
    have := (Nat.cast_le (α := ℝ)).2 hineq
    push_cast [Nat.cast_sub hle] at this
    linarith
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hU : ((fixedSet m n).card : ℝ) / pnum n ≤
      1 / (K + 1) + (1 - (pnum (n - m * K) : ℝ) / pnum n) := by
    rw [div_le_iff₀ hp]
    have : ((fixedSet m n).card : ℝ) ≤ pnum n / (K + 1) + ((pnum n : ℝ) - pnum (n - m * K)) := by
      rw [div_add' _ _ _ hK1.ne', le_div_iff₀ hK1]; linarith
    calc ((fixedSet m n).card : ℝ) ≤ pnum n / (K + 1) + ((pnum n : ℝ) - pnum (n - m * K)) := this
      _ = (1 / (K + 1) + (1 - (pnum (n - m * K) : ℝ) / pnum n)) * pnum n := by
        field_simp
        ring
  have h0 : (0 : ℝ) ≤ ((fixedSet m n).card : ℝ) / pnum n := by positivity
  rw [sub_zero, abs_of_nonneg h0]
  have : 1 - (pnum (n - m * K) : ℝ) / pnum n < ε / 2 := by
    have := abs_lt.1 hr; linarith
  linarith

end OPAC001
