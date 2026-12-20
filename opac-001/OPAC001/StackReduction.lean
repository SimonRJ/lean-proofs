/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The stack reduction: OPAC-001 reduces to pairing complementary string tails

For odd `m` and every `n`, the block rule (`DurfeeBlocks`) and the crystal rule (`Crystal`)
are rank-raising permutations of order `m`. A partition moved by neither lies at the top of an
`sl₂` string of the leftover box: the string has length `L = E + F + 1`, the partition sits at
position `F ≥ m ⌊L/m⌋`, i.e. in the top `ℓ = L mod m` positions (the *tail*). The top of the
string is a *highest-weight* partition (`IsHW`: no complete block and `E = 0`); its *type* is
`ℓ = ty`.

The rank classes of a tail of type `ℓ` are `ℓ - 1, ℓ - 3, …, 1 - ℓ` (mod `m`), so a tail of type
`ℓ` and a tail of type `m - ℓ` together contain every rank class once.

**Theorem (`stackRP_total`).** Suppose `τ` is an involution on the highest-weight partitions of
`n` of nonzero type that sends type `ℓ` to type `m - ℓ` (a `Partner`). Then there is a
rank-raising permutation of order `m` of the partitions of `n` that moves **every** partition:
the block rule, the crystal rule, and one `m`-cycle through each pair of tails `h`, `τ h`.

So a natural, explicit `τ` (for `m = 5`, `n = 5k + 4`, and `m = 7`, `n = 7k + 5`) would solve
OPAC-001. Nothing here assumes the theorem of Atkin and Swinnerton-Dyer: `τ` is a hypothesis.
-/
import OPAC001.Crystal
import OPAC001.FullSeven
import OPAC001.GenSplit
import OPAC001.Density

namespace OPAC001

open Finset

/-! ### Weight along the signature scan -/

/-- `F - E` is the weight `∑ (2 c - r)`. -/
theorem scan_weight (r c : ℕ → ℕ) : ∀ i : ℕ, (∀ j < i, c j ≤ r j) →
    ((scan r c i).2 : ℤ) - (scan r c i).1 = ∑ j ∈ range i, (2 * (c j : ℤ) - r j)
  | 0, _ => by simp [scan]
  | i + 1, hc => by
    have ih := scan_weight r c i (fun j hj => hc j (by omega))
    have hci := hc i (by omega)
    rw [scan_succ, sum_range_succ, ← ih]
    simp only [sstep]
    have h1 : min (scan r c i).2 (r i - c i) ≤ (scan r c i).2 := min_le_left _ _
    have h2 : min (scan r c i).2 (r i - c i) ≤ r i - c i := min_le_right _ _
    generalize min (scan r c i).2 (r i - c i) = μ at h1 h2 ⊢
    omega

section box

variable {m d : ℕ} {a b : ℕ → ℕ}

/-- The rank modulo `m` of a partition without complete blocks is `F - E`. -/
theorem lrank_zmod (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    ((lrank (dlist d a b) : ℤ) : ZMod m) = (((sig m d a b).2 : ℤ) - (sig m d a b).1 : ℤ) := by
  have hw := scan_weight (rr m a b) (cc m a b) d (cc_le_rr hnb)
  have key : (lrank (dlist d a b) : ℤ) =
      (∑ j ∈ range d, (base m (a j + b j) : ℤ)) + (((sig m d a b).2 : ℤ) - (sig m d a b).1) := by
    rw [lrank_dlist, sig, hw, ← sum_add_distrib]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := base_le_of_not (hnb j (mem_range.1 hj))
    unfold cc rr
    omega
  rw [key]
  push_cast
  rw [sum_eq_zero (fun j _ => by unfold base; push_cast; simp), zero_add]

end box

/-! ### Data of a partition, and moving along its string -/

section strings

variable (m : ℕ) {n : ℕ}

/-- `(E, F)` of the leftover-box string through `p`. -/
def psg (p : Nat.Partition n) : ℕ × ℕ :=
  sig m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p))

/-- No complete block in any factor. -/
def NoBlock (p : Nat.Partition n) : Prop :=
  ∀ j < durf (sortedParts p),
    ¬ InBlock m (armOf (sortedParts p) j + legOf (sortedParts p) j) (armOf (sortedParts p) j)

instance (p : Nat.Partition n) : Decidable (NoBlock m p) := by unfold NoBlock; infer_instance

theorem noBlock_iff (p : Nat.Partition n) : NoBlock m p ↔ ¬ BlockDomain m p := by
  constructor
  · rintro h ⟨j, hj, hb⟩; exact h j hj hb
  · intro h j hj hb; exact h ⟨j, hj, hb⟩

/-- The list at position `K` of the string through `p`. -/
def ptL (p : Nat.Partition n) (K : ℕ) : List ℕ :=
  dlist (durf (sortedParts p))
    (armAt m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) K)
    (legAt m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) K)

variable {m}

theorem ptL_sum {p : Nat.Partition n} (h : NoBlock m p) (K : ℕ) : (ptL m p K).sum = n := by
  have e : (sortedParts p).sum = n := sortedParts_sum p
  rw [← dlist_sortedParts p, dlist_sum] at e
  unfold ptL
  rw [dlist_sum]
  refine Eq.trans ?_ e
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [armAt_add_legAt h K (mem_range.1 hj)]

variable (m)

/-- The partition at position `K` of the string through `p` (or `p` itself if `p` has a
complete block). -/
def ptP (p : Nat.Partition n) (K : ℕ) : Nat.Partition n :=
  if h : NoBlock m p then toPartition (ptL m p K) (fun _ hx => dlist_pos hx) (ptL_sum h K)
  else p

variable {m}

theorem sortedParts_ptP {p : Nat.Partition n} (h : NoBlock m p) (K : ℕ) :
    sortedParts (ptP m p K) = ptL m p K := by
  unfold ptP; rw [dif_pos h]
  exact sortedParts_toPartition (dlist_sorted _ _ _) _ _

theorem durf_ptP {p : Nat.Partition n} (h : NoBlock m p) (K : ℕ) :
    durf (sortedParts (ptP m p K)) = durf (sortedParts p) := by
  rw [sortedParts_ptP h, ptL, durf_dlist]

theorem armOf_ptP {p : Nat.Partition n} (h : NoBlock m p) (K : ℕ) :
    armOf (sortedParts (ptP m p K)) =
      armAt m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) K := by
  rw [sortedParts_ptP h, ptL, armOf_dlist _ (supp_armAt (armOf_supp _) K)]

theorem legOf_ptP {p : Nat.Partition n} (h : NoBlock m p) (K : ℕ) :
    legOf (sortedParts (ptP m p K)) =
      legAt m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) K := by
  rw [sortedParts_ptP h, ptL, legOf_dlist _ (supp_legAt (legOf_supp _) K)]

theorem noBlock_ptP {p : Nat.Partition n} (h : NoBlock m p) (K : ℕ) : NoBlock m (ptP m p K) := by
  unfold NoBlock
  rw [durf_ptP h, armOf_ptP h, legOf_ptP h]
  exact notInBlock_at h K

theorem psg_ptP {p : Nat.Partition n} (h : NoBlock m p) {K : ℕ}
    (hK : K ≤ (psg m p).1 + (psg m p).2) :
    psg m (ptP m p K) = ((psg m p).1 + (psg m p).2 - K, K) := by
  unfold psg
  rw [durf_ptP h, armOf_ptP h, legOf_ptP h]
  exact sig_at h hK

theorem ptP_ptP {p : Nat.Partition n} (h : NoBlock m p) {K K' : ℕ}
    (hK : K ≤ (psg m p).1 + (psg m p).2) (hK' : K' ≤ (psg m p).1 + (psg m p).2) :
    ptP m (ptP m p K) K' = ptP m p K' := by
  apply sortedParts_injective
  rw [sortedParts_ptP (noBlock_ptP h K), sortedParts_ptP h]
  unfold ptL
  rw [durf_ptP h, armOf_ptP h, legOf_ptP h, armAt_at h hK hK', legAt_at h hK hK']

theorem ptP_self {p : Nat.Partition n} (h : NoBlock m p) : ptP m p (psg m p).2 = p := by
  apply sortedParts_injective
  rw [sortedParts_ptP h]
  unfold ptL psg
  rw [armAt_self h, legAt_self h, dlist_sortedParts]

/-- **Rank along the string**: at position `K` the rank is `K - (E + F - K)` modulo `m`. -/
theorem rank_ptP {p : Nat.Partition n} (h : NoBlock m p) {K : ℕ}
    (hK : K ≤ (psg m p).1 + (psg m p).2) :
    ((rank (ptP m p K) : ℤ) : ZMod m) =
      (((K : ℤ) - (((psg m p).1 + (psg m p).2 - K : ℕ) : ℤ) : ℤ) : ZMod m) := by
  rw [rank_eq_lrank]
  have hq := noBlock_ptP h K
  have e := lrank_zmod (m := m) hq
  rw [← psg, dlist_sortedParts] at e
  rw [e, psg_ptP h hK]

theorem rank_self {p : Nat.Partition n} (h : NoBlock m p) :
    ((rank p : ℤ) : ZMod m) = ((((psg m p).2 : ℤ) - (psg m p).1 : ℤ) : ZMod m) := by
  rw [rank_eq_lrank]
  have e := lrank_zmod (m := m) h
  rw [← psg, dlist_sortedParts] at e
  exact e

/-- The crystal rule moves the point at position `K` exactly when `K` is in a complete block. -/
theorem crystalDomain_ptP {p : Nat.Partition n} (h : NoBlock m p) {K : ℕ}
    (hK : K ≤ (psg m p).1 + (psg m p).2) :
    CrystalDomain m (ptP m p K) ↔ InBlock m ((psg m p).1 + (psg m p).2) K := by
  have hq := noBlock_ptP h K
  have hs := psg_ptP h hK
  have e : CrystalDomain m (ptP m p K) ↔ NoBlock m (ptP m p K) ∧
      InBlock m ((psg m (ptP m p K)).1 + (psg m (ptP m p K)).2) (psg m (ptP m p K)).2 := Iff.rfl
  rw [e, hs]
  simp only
  rw [show (psg m p).1 + (psg m p).2 - K + K = (psg m p).1 + (psg m p).2 by omega]
  exact ⟨fun h' => h'.2, fun h' => ⟨hq, h'⟩⟩

end strings

/-! ### Highest-weight partitions, types and tails -/

section tails

variable {m : ℕ} {n : ℕ}

/-- Moved by neither the block rule nor the crystal rule. -/
def Left (m : ℕ) (p : Nat.Partition n) : Prop := NoBlock m p ∧ ¬ CrystalDomain m p

instance (p : Nat.Partition n) : Decidable (Left m p) := by unfold Left; infer_instance

/-- Top of its leftover-box string. -/
def IsHW (m : ℕ) (p : Nat.Partition n) : Prop := NoBlock m p ∧ (psg m p).1 = 0

/-- The type: string length modulo `m`. -/
def ty (m : ℕ) (p : Nat.Partition n) : ℕ := ((psg m p).1 + (psg m p).2 + 1) % m

/-- The top of the string through `p`. -/
def hwP (m : ℕ) (p : Nat.Partition n) : Nat.Partition n := ptP m p ((psg m p).1 + (psg m p).2)

theorem psg_hwP {p : Nat.Partition n} (h : NoBlock m p) :
    psg m (hwP m p) = (0, (psg m p).1 + (psg m p).2) := by
  unfold hwP; rw [psg_ptP h le_rfl]; simp

theorem isHW_hwP {p : Nat.Partition n} (h : NoBlock m p) : IsHW m (hwP m p) :=
  ⟨noBlock_ptP h _, by rw [psg_hwP h]⟩

theorem ty_hwP {p : Nat.Partition n} (h : NoBlock m p) : ty m (hwP m p) = ty m p := by
  unfold ty; rw [psg_hwP h]; simp

/-- A leftover partition is in the tail: its distance `E` from the top is below the type. -/
theorem left_tail (hm : 0 < m) {p : Nat.Partition n} (h : Left m p) :
    (psg m p).1 < ty m p := by
  have hnb := h.1
  have hc : ¬ InBlock m ((psg m p).1 + (psg m p).2) (psg m p).2 := by
    intro hb
    apply h.2
    have := (crystalDomain_ptP hnb (K := (psg m p).2) (by omega)).2 hb
    rwa [ptP_self hnb] at this
  unfold InBlock at hc
  unfold ty
  have := Nat.div_add_mod ((psg m p).1 + (psg m p).2 + 1) m
  have := Nat.mod_lt ((psg m p).1 + (psg m p).2 + 1) hm
  omega

/-- The point at distance `s` below the top of the string of a highest-weight `k`. -/
def tailP (m : ℕ) (k : Nat.Partition n) (s : ℕ) : Nat.Partition n := ptP m k ((psg m k).2 - s)

theorem left_tailP (hm : 0 < m) {k : Nat.Partition n} (hk : IsHW m k) {s : ℕ}
    (hs : s < ty m k) : Left m (tailP m k s) := by
  have hE := hk.2
  refine ⟨noBlock_ptP hk.1 _, fun hc => ?_⟩
  rw [tailP, crystalDomain_ptP hk.1 (by omega)] at hc
  unfold InBlock at hc
  unfold ty at hs
  rw [hE] at hs hc
  have := Nat.div_add_mod (0 + (psg m k).2 + 1) m
  have := Nat.mod_lt (0 + (psg m k).2 + 1) hm
  omega

theorem psg_tailP {k : Nat.Partition n} (hk : IsHW m k) {s : ℕ} (hs : s ≤ (psg m k).2) :
    psg m (tailP m k s) = (s, (psg m k).2 - s) := by
  have hE := hk.2
  unfold tailP
  rw [psg_ptP hk.1 (by omega), hE]
  ext <;> simp <;> omega

theorem hwP_tailP {k : Nat.Partition n} (hk : IsHW m k) {s : ℕ} (hs : s ≤ (psg m k).2) :
    hwP m (tailP m k s) = k := by
  have hE := hk.2
  unfold hwP
  rw [psg_tailP hk hs, show s + ((psg m k).2 - s) = (psg m k).2 by omega]
  unfold tailP
  rw [ptP_ptP hk.1 (by omega) (by omega), ptP_self hk.1]

theorem ty_tailP {k : Nat.Partition n} (hk : IsHW m k) {s : ℕ} (hs : s ≤ (psg m k).2) :
    ty m (tailP m k s) = ty m k := by
  unfold ty
  rw [psg_tailP hk hs, hk.2, show s + ((psg m k).2 - s) = 0 + (psg m k).2 by omega]

theorem tailP_hwP {p : Nat.Partition n} (h : NoBlock m p) :
    tailP m (hwP m p) (psg m p).1 = p := by
  unfold tailP
  rw [psg_hwP h]
  simp only
  unfold hwP
  rw [show (psg m p).1 + (psg m p).2 - (psg m p).1 = (psg m p).2 by omega,
    ptP_ptP h le_rfl (by omega), ptP_self h]

/-- Rank on a tail. -/
theorem rank_tailP {k : Nat.Partition n} (hk : IsHW m k) {s : ℕ} (hs : s ≤ (psg m k).2) :
    ((rank (tailP m k s) : ℤ) : ZMod m) = (((psg m k).2 : ℤ) - 2 * s : ℤ) := by
  have hE := hk.2
  unfold tailP
  rw [rank_ptP hk.1 (by omega), show (psg m k).1 + (psg m k).2 - ((psg m k).2 - s) = s by omega,
    Nat.cast_sub hs]
  push_cast
  ring

/-- The rank of a highest-weight partition is its type minus one, modulo `m`. -/
theorem F_zmod {k : Nat.Partition n} (hk : IsHW m k) :
    (((psg m k).2 : ℤ) : ZMod m) = ((ty m k : ℤ) : ZMod m) - 1 := by
  unfold ty
  rw [hk.2, zero_add]
  have : (((((psg m k).2 + 1) % m : ℕ) : ℤ) : ZMod m) = ((((psg m k).2 + 1 : ℕ) : ℤ) : ZMod m) := by
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod]
  rw [this]
  push_cast
  ring

end tails

/-! ### Gluing complementary tails -/

/-- **Partner data** for `n`: an involution on the highest-weight partitions of nonzero type
that sends type `ℓ` to type `m - ℓ`. -/
structure Partner (m n : ℕ) where
  τ : Nat.Partition n → Nat.Partition n
  hw : ∀ h, IsHW m h → ty m h ≠ 0 → IsHW m (τ h)
  ty_τ : ∀ h, IsHW m h → ty m h ≠ 0 → ty m (τ h) + ty m h = m
  inv : ∀ h, IsHW m h → ty m h ≠ 0 → τ (τ h) = h

namespace Partner

variable {m n : ℕ} (P : Partner m n)

/-- The first string of the glued pair through a leftover partition (the one of smaller type). -/
def key (p : Nat.Partition n) : Nat.Partition n :=
  if 2 * ty m p < m then hwP m p else P.τ (hwP m p)

/-- The position of a leftover partition in its glued cycle (`0 ≤ step < m`). -/
def step (m : ℕ) (p : Nat.Partition n) : ℕ :=
  if 2 * ty m p < m then (psg m p).1 else (m - ty m p) + (psg m p).1

/-- The point at position `s` of the glued cycle with first string `k`. -/
def elem (k : Nat.Partition n) (s : ℕ) : Nat.Partition n :=
  if s < ty m k then tailP m k s else tailP m (P.τ k) (s - ty m k)

/-- A valid first string. -/
def Key (m : ℕ) (k : Nat.Partition n) : Prop := IsHW m k ∧ ty m k ≠ 0 ∧ 2 * ty m k < m

theorem ty_lt (hm : 0 < m) (p : Nat.Partition n) : ty m p < m := Nat.mod_lt _ hm

theorem key_valid (hm : Odd m) {p : Nat.Partition n} (h : Left m p) : Key m (P.key p) := by
  have hm0 := hm.pos
  have hl := left_tail hm0 h
  have hlt := ty_lt hm0 p
  have hhw := isHW_hwP h.1
  have hty := ty_hwP h.1
  have hne : ty m (hwP m p) ≠ 0 := by rw [hty]; omega
  unfold key
  split_ifs with h2
  · exact ⟨hhw, hne, by rw [hty]; exact h2⟩
  · have e := P.ty_τ _ hhw hne
    obtain ⟨t, ht⟩ := hm
    refine ⟨P.hw _ hhw hne, by omega, by omega⟩

theorem step_lt (hm : Odd m) {p : Nat.Partition n} (h : Left m p) : step m p < m := by
  have hl := left_tail hm.pos h
  have := ty_lt hm.pos p
  unfold step; split_ifs <;> omega

theorem elem_key (hm : Odd m) {p : Nat.Partition n} (h : Left m p) :
    P.elem (P.key p) (step m p) = p := by
  have hm0 := hm.pos
  have hl := left_tail hm0 h
  have hhw := isHW_hwP h.1
  have hty := ty_hwP h.1
  have hne : ty m (hwP m p) ≠ 0 := by rw [hty]; omega
  unfold key step elem
  split_ifs with h2 h3 h3
  · exact tailP_hwP h.1
  · omega
  · have e := P.ty_τ _ hhw hne
    omega
  · have e := P.ty_τ _ hhw hne
    rw [P.inv _ hhw hne]
    rw [show m - ty m p + (psg m p).1 - ty m (P.τ (hwP m p)) = (psg m p).1 by omega]
    exact tailP_hwP h.1

/-- Facts about the point at position `s` of a glued cycle. -/
theorem elem_facts (hm : Odd m) {k : Nat.Partition n} (hk : Key m k) {s : ℕ} (hs : s < m) :
    Left m (P.elem k s) ∧ P.key (P.elem k s) = k ∧ step m (P.elem k s) = s ∧
      ((rank (P.elem k s) : ℤ) : ZMod m) = ((ty m k : ℤ) : ZMod m) - 1 - 2 * (s : ℤ) := by
  have hm0 := hm.pos
  obtain ⟨hkw, hkne, hk2⟩ := hk
  have hFk : ty m k ≤ (psg m k).2 + 1 := by
    unfold ty; rw [hkw.2, zero_add]; exact Nat.mod_le _ _
  by_cases h1 : s < ty m k
  · have hsF : s ≤ (psg m k).2 := by omega
    have e1 : P.elem k s = tailP m k s := by unfold elem; rw [if_pos h1]
    rw [e1]
    refine ⟨left_tailP hm0 hkw h1, ?_, ?_, ?_⟩
    · unfold key
      rw [ty_tailP hkw hsF, if_pos hk2, hwP_tailP hkw hsF]
    · unfold step
      rw [ty_tailP hkw hsF, if_pos hk2, psg_tailP hkw hsF]
    · rw [rank_tailP hkw hsF, Int.cast_sub, F_zmod hkw]
      push_cast; ring
  · have hkw' := P.hw k hkw hkne
    have e := P.ty_τ k hkw hkne
    have hinv := P.inv k hkw hkne
    have hs' : s - ty m k < ty m (P.τ k) := by omega
    have hFk' : ty m (P.τ k) ≤ (psg m (P.τ k)).2 + 1 := by
      unfold ty; rw [hkw'.2, zero_add]; exact Nat.mod_le _ _
    have hsF : s - ty m k ≤ (psg m (P.τ k)).2 := by omega
    have e1 : P.elem k s = tailP m (P.τ k) (s - ty m k) := by unfold elem; rw [if_neg h1]
    rw [e1]
    have hty' : ty m (tailP m (P.τ k) (s - ty m k)) = ty m (P.τ k) := ty_tailP hkw' hsF
    have hnot : ¬ 2 * ty m (P.τ k) < m := by obtain ⟨t, ht⟩ := hm; omega
    refine ⟨left_tailP hm0 hkw' hs', ?_, ?_, ?_⟩
    · unfold key
      rw [hty', if_neg hnot, hwP_tailP hkw' hsF, hinv]
    · unfold step
      rw [hty', if_neg hnot, psg_tailP hkw' hsF]
      simp only
      omega
    · rw [rank_tailP hkw' hsF, Int.cast_sub, F_zmod hkw']
      have e' : ((ty m (P.τ k) : ℤ) : ZMod m) = (m : ZMod m) - (ty m k : ℤ) := by
        have : (ty m (P.τ k) : ℤ) = (m : ℤ) - ty m k := by omega
        rw [this]; push_cast; ring
      rw [e', ZMod.natCast_self, Nat.cast_sub (by omega)]
      push_cast; ring

/-- The glued move: one step around the glued cycle. -/
def gFun (p : Nat.Partition n) : Nat.Partition n :=
  if Left m p then P.elem (P.key p) ((step m p + (m - 1) / 2) % m) else p

theorem gFun_iter (hm : Odd m) {p : Nat.Partition n} (h : Left m p) (j : ℕ) :
    (P.gFun)^[j] p = P.elem (P.key p) ((step m p + j * ((m - 1) / 2)) % m) := by
  have hm0 := hm.pos
  have hk := P.key_valid hm h
  induction j with
  | zero =>
    rw [Function.iterate_zero, id, zero_mul, add_zero, Nat.mod_eq_of_lt (step_lt hm h),
      P.elem_key hm h]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have hs : (step m p + j * ((m - 1) / 2)) % m < m := Nat.mod_lt _ hm0
    obtain ⟨hL, hkey, hstep, -⟩ := P.elem_facts hm hk hs
    unfold gFun
    rw [if_pos hL, hkey, hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 2
    ring

theorem gFun_self (hm : Odd m) (p : Nat.Partition n) : (P.gFun)^[m] p = p := by
  by_cases h : Left m p
  · rw [P.gFun_iter hm h m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (step_lt hm h),
      P.elem_key hm h]
  · have : ∀ j, (P.gFun)^[j] p = p := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; unfold gFun; rw [if_neg h]
    exact this m

/-- The glued cycles as a rank-raising permutation of order `m`, on the leftover partitions. -/
def glueRP (hm : Odd m) : RankPermM m n where
  perm :=
    { toFun := P.gFun
      invFun := (P.gFun)^[m - 1]
      left_inv := fun p => by
        show (P.gFun)^[m - 1] (P.gFun p) = p
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm.pos,
          P.gFun_self hm]
      right_inv := fun p => by
        show P.gFun ((P.gFun)^[m - 1] p) = p
        rw [← Function.iterate_succ_apply' P.gFun (m - 1) p, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hm.pos, P.gFun_self hm] }
  dom := Left m
  decDom := inferInstance
  rank_up := by
    intro p h
    show ((rank (P.gFun p) : ℤ) : ZMod m) = _
    have hk := P.key_valid hm h
    have hs : (step m p + (m - 1) / 2) % m < m := Nat.mod_lt _ hm.pos
    have r1 := (P.elem_facts hm hk hs).2.2.2
    have r0 := (P.elem_facts hm hk (step_lt hm h)).2.2.2
    rw [P.elem_key hm h] at r0
    unfold gFun
    rw [if_pos h, r1, r0]
    have e : ((((step m p + (m - 1) / 2) % m : ℕ) : ℤ) : ZMod m) =
        (((step m p : ℕ) : ℤ) : ZMod m) + ((((m - 1) / 2 : ℕ) : ℤ) : ZMod m) := by
      rw [Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod]; push_cast; ring
    have h2 : (2 : ZMod m) * ((((m - 1) / 2 : ℕ) : ℤ) : ZMod m) = -1 := by
      rw [Int.cast_natCast]
      obtain ⟨t, ht⟩ := hm
      subst ht
      rw [show (2 * t + 1 - 1) / 2 = t by omega]
      have : (((2 * t + 1 : ℕ)) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self _
      push_cast at this
      linear_combination this
    rw [e]
    linear_combination (-1 : ZMod m) * h2
  dom_iff := by
    intro p
    constructor
    · intro h
      have hk := P.key_valid hm h
      have hs : (step m p + (m - 1) / 2) % m < m := Nat.mod_lt _ hm.pos
      show Left m (P.gFun p)
      unfold gFun; rw [if_pos h]
      exact (P.elem_facts hm hk hs).1
    · intro h
      change Left m (P.gFun p) at h
      by_cases hp : Left m p
      · exact hp
      · exfalso
        have e : P.gFun p = p := by unfold gFun; rw [if_neg hp]
        rw [e] at h
        exact hp h
  fix := fun p h => by show P.gFun p = p; unfold gFun; rw [if_neg h]
  pow := by
    refine Equiv.ext fun p => ?_
    rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
    exact P.gFun_self hm p

end Partner

/-! ### The block and crystal rules as rank-raising permutations -/

/-- The block rule. -/
def blockRP {m : ℕ} (hm : Odd m) (n : ℕ) : RankPermM m n where
  perm := blockPerm m n hm.pos
  dom := BlockDomain m
  decDom := inferInstance
  rank_up := fun _ h => rank_blockPerm hm h
  dom_iff := blockDomain_blockPerm_iff hm.pos
  fix := fun _ h => blockPerm_of_not hm.pos h
  pow := blockPerm_pow m n hm.pos

/-- The crystal rule. -/
def crystalRP {m : ℕ} (hm : Odd m) (n : ℕ) : RankPermM m n where
  perm := crystalPerm m n hm.pos
  dom := CrystalDomain m
  decDom := inferInstance
  rank_up := fun _ h => rank_crystalPerm hm h
  dom_iff := crystalDomain_crystalPerm_iff hm.pos
  fix := fun _ h => crystalPerm_of_not hm.pos h
  pow := crystalPerm_pow m n hm.pos

/-- Block rule, then crystal rule. -/
def bcRP {m : ℕ} (hm : Odd m) (n : ℕ) : RankPermM m n :=
  (blockRP hm n).union (crystalRP hm n) fun _ h => not_blockDomain_of_crystalDomain h

/-- **The rule built from partner data**: block rule, crystal rule, glued tails. -/
def stackRP {m n : ℕ} (hm : Odd m) (P : Partner m n) : RankPermM m n :=
  (bcRP hm n).union (P.glueRP hm) fun p h hr => by
    rcases hr with hb | hc
    · exact (noBlock_iff m p).1 h.1 hb
    · exact h.2 hc

/-- **The stack reduction.** Partner data for `n` gives a rank-raising permutation of order `m`
that moves every partition of `n`. -/
theorem stackRP_total {m n : ℕ} (hm : Odd m) (P : Partner m n) (p : Nat.Partition n) :
    (stackRP hm P).dom p := by
  show (BlockDomain m p ∨ CrystalDomain m p) ∨ Left m p
  by_cases hb : BlockDomain m p
  · exact Or.inl (Or.inl hb)
  by_cases hc : CrystalDomain m p
  · exact Or.inl (Or.inr hc)
  exact Or.inr ⟨(noBlock_iff m p).2 hb, hc⟩

/-- So partner data makes the rank classes of the partitions of `n` equally large. -/
theorem equidistributed_of_partner {m n : ℕ} (hm : Odd m) (P : Partner m n) (x y : ZMod m) :
    (Finset.univ.filter fun p : Nat.Partition n => ((rank p : ℤ) : ZMod m) = x).card =
      (Finset.univ.filter fun p : Nat.Partition n => ((rank p : ℤ) : ZMod m) = y).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  have h := (stackRP hm P).equidistributed x y
  have e : ∀ z : ZMod m, (Finset.univ.filter fun p : {p : Nat.Partition n // (stackRP hm P).dom p} =>
      ((rank p.1 : ℤ) : ZMod m) = z).card =
      (Finset.univ.filter fun p : Nat.Partition n => ((rank p : ℤ) : ZMod m) = z).card := by
    intro z
    refine Finset.card_bij (fun p _ => p.1) (by simp) (fun a _ b _ hab => Subtype.ext hab) ?_
    intro p hp
    exact ⟨⟨p, stackRP_total hm P p⟩, by simpa using hp, rfl⟩
  rw [← e x, ← e y]
  exact h

end OPAC001
