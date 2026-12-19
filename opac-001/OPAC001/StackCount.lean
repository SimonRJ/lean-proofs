/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The stack reduction is exact

`StackReduction.lean` shows that partner data (an involution pairing highest-weight partitions of
complementary types `ℓ`, `m - ℓ`) gives a rank-raising permutation of order `m` that moves every
partition of `n`. This file proves the converse and the counting identity behind it.

**Counting identity (`hw_balance`).** For odd `m`, every `n` and every class `x`,
`N(x + 1, m, n) + h(x) = N(x - 1, m, n) + h(-x)`, where `N(x, m, n)` counts partitions of `n` with
rank `≡ x` and `h(c)` counts highest-weight partitions of `n` of type `≡ c` (mod `m`).

So the numbers of highest-weight partitions of complementary types differ by exactly the rank
difference `N(x - 1) - N(x + 1)`. The proof: the block and crystal rules move the partitions they
move in rank-raising `m`-cycles, so they contribute equally to every class; what is left is the
tails, and a tail of type `ℓ` contributes `[x ≡ -ℓ] - [x ≡ ℓ]` to `N(x + 1) - N(x - 1)`.

**Exactness (`nonempty_partner_iff`).** Partner data for `n` exists if and only if the rank classes
modulo `m` of the partitions of `n` are equally large. So the stack reduction loses nothing: an
explicit `τ` is exactly an explicit form of the theorem of Atkin and Swinnerton-Dyer at the level
of highest-weight partitions. (The converse direction uses a non-constructive choice of `τ`; it is
an existence statement, not a solution.)
-/
import OPAC001.StackReduction

namespace OPAC001

open Finset

section count

variable {m n : ℕ}

instance (h : Nat.Partition n) : Decidable (IsHW m h) := by unfold IsHW; infer_instance

/-- `N(x, m, n)`: the number of partitions of `n` with rank `≡ x (mod m)`. -/
def rcnt (m n : ℕ) (x : ZMod m) : ℕ :=
  (univ.filter fun p : Nat.Partition n => ((rank p : ℤ) : ZMod m) = x).card

/-- The number of highest-weight partitions of `n` of type `≡ c (mod m)`. -/
def hcnt (m n : ℕ) (c : ZMod m) : ℕ :=
  (univ.filter fun h : Nat.Partition n => IsHW m h ∧ ((ty m h : ℕ) : ZMod m) = c).card

theorem le_of_lt_ty {k : Nat.Partition n} (hk : IsHW m k) {s : ℕ} (hs : s < ty m k) :
    s ≤ (psg m k).2 := by
  unfold ty at hs
  rw [hk.2, zero_add] at hs
  have := Nat.mod_le ((psg m k).2 + 1) m
  omega

/-- Rank on a tail, in terms of the type. -/
theorem rank_tailP' {k : Nat.Partition n} (hk : IsHW m k) {s : ℕ} (hs : s ≤ (psg m k).2) :
    ((rank (tailP m k s) : ℤ) : ZMod m) = (((ty m k : ℤ) - 1 - 2 * s : ℤ) : ZMod m) := by
  rw [rank_tailP hk hs]
  have e := F_zmod hk
  push_cast at e ⊢
  linear_combination e

/-- The partitions moved by the block or crystal rule contribute equally to every class. -/
theorem notLeft_shift (hm : Odd m) (x y : ZMod m) :
    (univ.filter fun p : Nat.Partition n => ¬ Left m p ∧ ((rank p : ℤ) : ZMod m) = x).card =
    (univ.filter fun p : Nat.Partition n => ¬ Left m p ∧ ((rank p : ℤ) : ZMod m) = y).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  have h := (bcRP hm n).equidistributed x y
  have hd : ∀ p, (bcRP hm n).dom p ↔ ¬ Left m p := by
    intro p
    show (BlockDomain m p ∨ CrystalDomain m p) ↔ ¬ (NoBlock m p ∧ ¬ CrystalDomain m p)
    rw [noBlock_iff]
    tauto
  have e : ∀ z : ZMod m, (univ.filter fun p : {p : Nat.Partition n // (bcRP hm n).dom p} =>
      ((rank p.1 : ℤ) : ZMod m) = z).card =
      (univ.filter fun p : Nat.Partition n => ¬ Left m p ∧ ((rank p : ℤ) : ZMod m) = z).card := by
    intro z
    refine Finset.card_bij (fun p _ => p.1) ?_ (fun a _ b _ hab => Subtype.ext hab) ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨(hd p.1).1 p.2, hp⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨⟨p, (hd p).2 hp.1⟩, by simpa using hp.2, rfl⟩
  rw [← e x, ← e y]
  exact h

/-- The leftover partitions are the tails `tailP h s`, `s < ty h`, of the highest-weight `h`. -/
theorem left_count (hm : Odd m) (x : ZMod m) :
    (univ.filter fun p : Nat.Partition n => Left m p ∧ ((rank p : ℤ) : ZMod m) = x).card =
    ∑ h ∈ univ.filter (fun h : Nat.Partition n => IsHW m h),
      ((range (ty m h)).filter fun s : ℕ => (((ty m h : ℤ) - 1 - 2 * (s : ℤ) : ℤ) : ZMod m) = x).card := by
  have hs := Finset.card_sigma (univ.filter fun h : Nat.Partition n => IsHW m h)
    (fun h => (range (ty m h)).filter fun s : ℕ => (((ty m h : ℤ) - 1 - 2 * (s : ℤ) : ℤ) : ZMod m) = x)
  rw [← hs]
  symm
  refine Finset.card_bij (fun q _ => tailP m q.1 q.2) ?_ ?_ ?_
  · rintro ⟨h, s⟩ hq
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_range] at hq ⊢
    refine ⟨left_tailP hm.pos hq.1 hq.2.1, ?_⟩
    rw [rank_tailP' hq.1 (le_of_lt_ty hq.1 hq.2.1)]
    exact hq.2.2
  · rintro ⟨h, s⟩ hq ⟨h', s'⟩ hq' he
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_range] at hq hq'
    simp only at he
    have e1 : h = h' := by
      rw [← hwP_tailP hq.1 (le_of_lt_ty hq.1 hq.2.1), he,
        hwP_tailP hq'.1 (le_of_lt_ty hq'.1 hq'.2.1)]
    subst e1
    have a1 := psg_tailP hq.1 (le_of_lt_ty hq.1 hq.2.1)
    have a2 := psg_tailP hq'.1 (le_of_lt_ty hq'.1 hq'.2.1)
    rw [he, a2] at a1
    have e2 : s = s' := (congrArg Prod.fst a1).symm
    subst e2
    rfl
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hnb := hp.1.1
    have hlt : (psg m p).1 < ty m (hwP m p) := by rw [ty_hwP hnb]; exact left_tail hm.pos hp.1
    refine ⟨⟨hwP m p, (psg m p).1⟩, ?_, tailP_hwP hnb⟩
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_range]
    refine ⟨isHW_hwP hnb, hlt, ?_⟩
    rw [← rank_tailP' (isHW_hwP hnb) (le_of_lt_ty (isHW_hwP hnb) hlt), tailP_hwP hnb]
    exact hp.2

/-- One tail of type `ℓ`: moving the class window by 2 trades the end points `ℓ` and `-ℓ`. -/
theorem tail_shift (ℓ : ℕ) (x : ZMod m) :
    ((range ℓ).filter fun s : ℕ => (((ℓ : ℤ) - 1 - 2 * (s : ℤ) : ℤ) : ZMod m) = x + 1).card +
      (if ((ℓ : ℕ) : ZMod m) = x then 1 else 0) =
    ((range ℓ).filter fun s : ℕ => (((ℓ : ℤ) - 1 - 2 * (s : ℤ) : ℤ) : ZMod m) = x - 1).card +
      (if ((ℓ : ℕ) : ZMod m) = -x then 1 else 0) := by
  rw [card_filter, card_filter]
  set f : ℕ → ℕ := fun s : ℕ => if (((ℓ : ℤ) - 1 - 2 * (s : ℤ) : ℤ) : ZMod m) = x - 1 then 1 else 0
    with hf
  have h1 : ∀ s : ℕ, (if (((ℓ : ℤ) - 1 - 2 * (s : ℤ) : ℤ) : ZMod m) = x + 1 then 1 else 0) =
      f (s + 1) := by
    intro s
    simp only [hf]
    apply if_congr _ rfl rfl
    push_cast
    constructor <;> intro h <;> linear_combination h
  have h0 : (if ((ℓ : ℕ) : ZMod m) = x then 1 else 0) = f 0 := by
    simp only [hf]
    apply if_congr _ rfl rfl
    push_cast
    constructor <;> intro h <;> linear_combination h
  have hl : (if ((ℓ : ℕ) : ZMod m) = -x then 1 else 0) = f ℓ := by
    simp only [hf]
    apply if_congr _ rfl rfl
    push_cast
    constructor <;> intro h <;> linear_combination -h
  rw [sum_congr rfl fun s _ => h1 s, h0, hl, ← sum_range_succ', sum_range_succ]

/-- **The counting identity.** `N(x + 1) + h(x) = N(x - 1) + h(-x)` for odd `m`. -/
theorem hw_balance (hm : Odd m) (x : ZMod m) :
    rcnt m n (x + 1) + hcnt m n x = rcnt m n (x - 1) + hcnt m n (-x) := by
  have split : ∀ y : ZMod m, rcnt m n y =
      (univ.filter fun p : Nat.Partition n => ¬ Left m p ∧ ((rank p : ℤ) : ZMod m) = y).card +
      (univ.filter fun p : Nat.Partition n => Left m p ∧ ((rank p : ℤ) : ZMod m) = y).card := by
    intro y
    unfold rcnt
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : ((rank p : ℤ) : ZMod m) = y <;> by_cases h2 : Left m p <;> simp [h1, h2]
  have hc : ∀ c : ZMod m, hcnt m n c = ∑ h ∈ univ.filter (fun h : Nat.Partition n => IsHW m h),
      (if ((ty m h : ℕ) : ZMod m) = c then 1 else 0) := by
    intro c
    unfold hcnt
    rw [card_filter, sum_filter]
    exact sum_congr rfl fun h _ => ite_and _ _ _ _
  rw [split, split, left_count hm, left_count hm, hc, hc, notLeft_shift hm (x + 1) (x - 1),
    add_assoc, add_assoc, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun h _ => tail_shift (ty m h) x

/-- For odd `m`, equal neighbours two apart force all classes equal. -/
theorem rcnt_const_of_shift (hm : Odd m) (H : ∀ x : ZMod m, rcnt m n (x + 1) = rcnt m n (x - 1))
    (x y : ZMod m) : rcnt m n x = rcnt m n y := by
  obtain ⟨t, rfl⟩ := hm
  haveI : NeZero (2 * t + 1) := ⟨by omega⟩
  have H2 : ∀ z : ZMod (2 * t + 1), rcnt (2 * t + 1) n (z + 2) = rcnt (2 * t + 1) n z := by
    intro z
    have := H (z + 1)
    rwa [show z + 1 + 1 = z + 2 by ring, show z + 1 - 1 = z by ring] at this
  have hk : ∀ (k : ℕ) (z : ZMod (2 * t + 1)),
      rcnt (2 * t + 1) n (z + 2 * (k : ZMod (2 * t + 1))) = rcnt (2 * t + 1) n z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [show z + 2 * ((k + 1 : ℕ) : ZMod (2 * t + 1)) = (z + 2 * (k : ZMod (2 * t + 1))) + 2 by
        push_cast; ring, H2, ih]
  have h1 : ∀ z : ZMod (2 * t + 1), rcnt (2 * t + 1) n (z + 1) = rcnt (2 * t + 1) n z := by
    intro z
    have e : (2 : ZMod (2 * t + 1)) * ((t + 1 : ℕ) : ZMod (2 * t + 1)) = 1 := by
      have : (((2 * t + 1 : ℕ)) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self _
      push_cast at this ⊢
      linear_combination this
    rw [← e, hk]
  have hn : ∀ (k : ℕ) (z : ZMod (2 * t + 1)),
      rcnt (2 * t + 1) n (z + (k : ZMod (2 * t + 1))) = rcnt (2 * t + 1) n z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [show z + ((k + 1 : ℕ) : ZMod (2 * t + 1)) = (z + (k : ZMod (2 * t + 1))) + 1 by
        push_cast; ring, h1, ih]
  have : y = x + (((y - x).val : ℕ) : ZMod (2 * t + 1)) := by
    rw [ZMod.natCast_zmod_val]; ring
  rw [this, hn]

/-- **Equidistribution is exactly the complementary balance of highest-weight partitions.** -/
theorem equidistributed_iff_hw (hm : Odd m) :
    (∀ x y : ZMod m, rcnt m n x = rcnt m n y) ↔ ∀ c : ZMod m, hcnt m n c = hcnt m n (-c) := by
  constructor
  · intro H c
    have := hw_balance (n := n) hm c
    rw [H (c + 1) (c - 1)] at this
    omega
  · intro H
    apply rcnt_const_of_shift hm
    intro x
    have := hw_balance (n := n) hm x
    rw [H x] at this
    omega

end count

/-! ### Partner data from the balance (non-constructive) -/

section partner

variable {m n : ℕ}

/-- Highest-weight, type `ℓ` with `0 < 2 ℓ < m`. -/
def HwA (m : ℕ) (h : Nat.Partition n) : Prop := IsHW m h ∧ ty m h ≠ 0 ∧ 2 * ty m h < m

/-- Highest-weight, type `ℓ` with `m < 2 ℓ`. -/
def HwB (m : ℕ) (h : Nat.Partition n) : Prop := IsHW m h ∧ m < 2 * ty m h

instance (h : Nat.Partition n) : Decidable (HwA m h) := by unfold HwA; infer_instance
instance (h : Nat.Partition n) : Decidable (HwB m h) := by unfold HwB; infer_instance

theorem natCast_inj_lt {a b : ℕ} (ha : a < m) (hb : b < m) :
    ((a : ℕ) : ZMod m) = (b : ZMod m) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem natCast_eq_neg_iff {a c : ℕ} (ha : a < m) (hc0 : 0 < c) (hc : c < m) :
    ((a : ℕ) : ZMod m) = -((c : ℕ) : ZMod m) ↔ a = m - c := by
  have e : ((m - c : ℕ) : ZMod m) = -((c : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hc.le, ZMod.natCast_self, zero_sub]
  rw [← e, natCast_inj_lt ha (by omega)]

theorem card_fiberA (c : ℕ) :
    Fintype.card {a : {h : Nat.Partition n // HwA m h} // ty m a.1 = c} =
      (univ.filter fun h : Nat.Partition n => HwA m h ∧ ty m h = c).card := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun h => HwA m h)
    (fun h => ty m h = c)), Fintype.card_subtype]

theorem card_fiberB (c : ℕ) :
    Fintype.card {b : {h : Nat.Partition n // HwB m h} // m - ty m b.1 = c} =
      (univ.filter fun h : Nat.Partition n => HwB m h ∧ m - ty m h = c).card := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun h => HwB m h)
    (fun h => m - ty m h = c)), Fintype.card_subtype]

theorem card_fiber_eq (hm : Odd m) (H : ∀ c : ZMod m, hcnt m n c = hcnt m n (-c)) (c : ℕ) :
    Fintype.card {a : {h : Nat.Partition n // HwA m h} // ty m a.1 = c} =
      Fintype.card {b : {h : Nat.Partition n // HwB m h} // m - ty m b.1 = c} := by
  rw [card_fiberA, card_fiberB]
  by_cases hc : 0 < c ∧ 2 * c < m
  · have hA : (univ.filter fun h : Nat.Partition n => HwA m h ∧ ty m h = c) =
        univ.filter fun h : Nat.Partition n => IsHW m h ∧ ((ty m h : ℕ) : ZMod m) = c := by
      refine filter_congr fun h _ => ?_
      have := Partner.ty_lt hm.pos (n := n) (m := m) h
      rw [natCast_inj_lt this (by omega)]
      unfold HwA
      constructor
      · rintro ⟨⟨h1, _, _⟩, h4⟩; exact ⟨h1, h4⟩
      · rintro ⟨h1, h4⟩; exact ⟨⟨h1, by omega, by omega⟩, h4⟩
    have hB : (univ.filter fun h : Nat.Partition n => HwB m h ∧ m - ty m h = c) =
        univ.filter fun h : Nat.Partition n => IsHW m h ∧ ((ty m h : ℕ) : ZMod m) = -(c : ZMod m) := by
      refine filter_congr fun h _ => ?_
      have := Partner.ty_lt hm.pos (n := n) (m := m) h
      rw [natCast_eq_neg_iff this hc.1 (by omega)]
      unfold HwB
      constructor
      · rintro ⟨⟨h1, _⟩, h4⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h4⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    rw [hA, hB]
    exact H (c : ZMod m)
  · have e1 : (univ.filter fun h : Nat.Partition n => HwA m h ∧ ty m h = c) = ∅ := by
      refine filter_eq_empty_iff.2 fun h _ ⟨⟨_, h2, h3⟩, h4⟩ => hc ⟨by omega, by omega⟩
    have e2 : (univ.filter fun h : Nat.Partition n => HwB m h ∧ m - ty m h = c) = ∅ := by
      refine filter_eq_empty_iff.2 fun h _ ⟨⟨_, h2⟩, h4⟩ => ?_
      have := Partner.ty_lt hm.pos (n := n) (m := m) h
      exact hc ⟨by omega, by omega⟩
    rw [e1, e2]

/-- A type-respecting matching of the two halves (chosen, not constructed). -/
noncomputable def fibE (hm : Odd m) (H : ∀ c : ZMod m, hcnt m n c = hcnt m n (-c)) :
    {h : Nat.Partition n // HwA m h} ≃ {h : Nat.Partition n // HwB m h} :=
  Equiv.ofFiberEquiv (f := fun a => ty m a.1) (g := fun b => m - ty m b.1)
    fun c => Fintype.equivOfCardEq (card_fiber_eq hm H c)

theorem fibE_map (hm : Odd m) (H : ∀ c : ZMod m, hcnt m n c = hcnt m n (-c))
    (a : {h : Nat.Partition n // HwA m h}) : m - ty m (fibE hm H a).1 = ty m a.1 :=
  Equiv.ofFiberEquiv_map (f := fun a : {h : Nat.Partition n // HwA m h} => ty m a.1)
    (g := fun b : {h : Nat.Partition n // HwB m h} => m - ty m b.1)
    (fun c => Fintype.equivOfCardEq (card_fiber_eq hm H c)) a

/-- The chosen involution. -/
noncomputable def tauB (hm : Odd m) (H : ∀ c : ZMod m, hcnt m n c = hcnt m n (-c))
    (h : Nat.Partition n) : Nat.Partition n :=
  if hA : HwA m h then (fibE hm H ⟨h, hA⟩).1
  else if hB : HwB m h then ((fibE hm H).symm ⟨h, hB⟩).1 else h

theorem tauB_of_A (hm : Odd m) (H : ∀ c : ZMod m, hcnt m n c = hcnt m n (-c))
    {h : Nat.Partition n} (hA : HwA m h) : tauB hm H h = (fibE hm H ⟨h, hA⟩).1 := by
  unfold tauB; rw [dif_pos hA]

theorem tauB_of_B (hm : Odd m) (H : ∀ c : ZMod m, hcnt m n c = hcnt m n (-c))
    {h : Nat.Partition n} (hA : ¬ HwA m h) (hB : HwB m h) :
    tauB hm H h = ((fibE hm H).symm ⟨h, hB⟩).1 := by
  unfold tauB; rw [dif_neg hA, dif_pos hB]

theorem hwB_of (hm : Odd m) {h : Nat.Partition n} (hh : IsHW m h) (h0 : ty m h ≠ 0)
    (hA : ¬ HwA m h) : HwB m h := by
  refine ⟨hh, ?_⟩
  obtain ⟨t, ht⟩ := hm
  by_contra hc
  exact hA ⟨hh, h0, by omega⟩

theorem not_hwA_of_B {h : Nat.Partition n} (hB : HwB m h) : ¬ HwA m h :=
  fun hA => by have := hA.2.2; have := hB.2; omega

/-- **Partner data from the balance** (non-constructive). -/
noncomputable def partnerOfBalance (hm : Odd m) (H : ∀ c : ZMod m, hcnt m n c = hcnt m n (-c)) :
    Partner m n where
  τ := tauB hm H
  hw := by
    intro h hh h0
    by_cases hA : HwA m h
    · rw [tauB_of_A hm H hA]; exact (fibE hm H ⟨h, hA⟩).2.1
    · have hB := hwB_of hm hh h0 hA
      rw [tauB_of_B hm H hA hB]; exact ((fibE hm H).symm ⟨h, hB⟩).2.1
  ty_τ := by
    intro h hh h0
    by_cases hA : HwA m h
    · rw [tauB_of_A hm H hA]
      have e := fibE_map hm H ⟨h, hA⟩
      have h1 := (fibE hm H ⟨h, hA⟩).2.2
      have h2 := Partner.ty_lt hm.pos (fibE hm H ⟨h, hA⟩).1
      simp only at e
      omega
    · have hB := hwB_of hm hh h0 hA
      rw [tauB_of_B hm H hA hB]
      have e := fibE_map hm H ((fibE hm H).symm ⟨h, hB⟩)
      rw [Equiv.apply_symm_apply] at e
      have h1 := hB.2
      have h2 := Partner.ty_lt hm.pos h
      simp only at e
      omega
  inv := by
    intro h hh h0
    by_cases hA : HwA m h
    · have hB' : HwB m (fibE hm H ⟨h, hA⟩).1 := (fibE hm H ⟨h, hA⟩).2
      rw [tauB_of_A hm H hA, tauB_of_B hm H (not_hwA_of_B hB') hB', Subtype.coe_eta,
        Equiv.symm_apply_apply]
    · have hB := hwB_of hm hh h0 hA
      have hA' : HwA m ((fibE hm H).symm ⟨h, hB⟩).1 := ((fibE hm H).symm ⟨h, hB⟩).2
      rw [tauB_of_B hm H hA hB, tauB_of_A hm H hA', Subtype.coe_eta, Equiv.apply_symm_apply]

/-- **The stack reduction is exact.** Partner data for `n` exists if and only if the rank classes
modulo `m` of the partitions of `n` are equally large. -/
theorem nonempty_partner_iff (hm : Odd m) :
    Nonempty (Partner m n) ↔ ∀ x y : ZMod m, rcnt m n x = rcnt m n y := by
  constructor
  · rintro ⟨P⟩ x y
    exact equidistributed_of_partner hm P x y
  · intro H
    exact ⟨partnerOfBalance hm ((equidistributed_iff_hw hm).1 H)⟩

end partner

end OPAC001
