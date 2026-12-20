/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# String pairing across Glaisher groups

The zero-sum Glaisher groups of `OPAC001.Glaisher` are not needed. Every admissible pair
`(i, c·i)` defines a group of families for *any* `M`. The member pair boxes `B(rᵢ) ⊗ B(r)`
split into `sl₂` strings, determined by `r` and the local cancellation
`μ = min cᵢ (r − c_{ci})`. A table (`STable`) cycles a union of whole strings: those of length
`≡ 0 (mod m)` and pairs of strings with complementary lengths. The partitions it leaves go to
the reordered crystal rule (`OPAC001.CrystalOrd`) with every pair adjacent, which never moves
them into a cycled string (`OPAC001.CrystalBlock`).

The selection of the pair now depends on the `U`-coordinate, not only on the family. This file
proves everything for every `m` and every layer; the tables are in `GlaisherStarFive` and
`GlaisherStarSeven`.
-/
import OPAC001.Glaisher
import OPAC001.CrystalOrd

namespace OPAC001

open Finset

/-- The string of an element of `U(M)` in its member's pair box. -/
def strOf (e : ℕ × ℕ × ℕ) : ℕ × ℕ := (e.1, min e.2.1 (e.1 - e.2.2))

/-- A rank-raising `m`-cycle structure on a union `C(M)` of pair-box strings. -/
structure STable (m c : ℕ) where
  CM : ℕ → ℕ × ℕ × ℕ → Prop
  decCM : ∀ M e, Decidable (CM M e)
  nxt : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  sub : ∀ M e, CM M e → UMem m c M e
  mem : ∀ M e, CM M e → CM M (nxt M e)
  res : ∀ M e, CM M e → ures m c M (nxt M e) = ures m c M e + 1
  per : ∀ M e, CM M e → (nxt M)^[m] e = e
  str : ∀ M e e', UMem m c M e → UMem m c M e' → strOf e = strOf e' → (CM M e ↔ CM M e')

attribute [instance] STable.decCM

/-- A string-pairing layer. -/
structure SLayer (m : ℕ) where
  c : ℕ
  hc : 2 ≤ c
  T : STable m c
  cand : ℕ → ℕ → Prop
  decCand : ∀ d, DecidablePred (cand d)
  guard : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  decGuard : ∀ d a b, Decidable (guard d a b)
  lt : ∀ {d p}, cand d p → pq c p < d
  disj : ∀ {d p p'}, cand d p → cand d p' → p ≠ p' → p ≠ pq c p' ∧ pq c p ≠ pq c p'
  guard_upd : ∀ {d p} (a b : ℕ → ℕ) (x y x' y' : ℕ), cand d p →
    (guard d (Function.update (Function.update a p x) (pq c p) y)
      (Function.update (Function.update b p x') (pq c p) y') ↔ guard d a b)

attribute [instance] SLayer.decCand SLayer.decGuard

def GPs {m : ℕ} (L : SLayer m) (d : ℕ) (a b : ℕ → ℕ) (p : ℕ) : Prop :=
  L.cand d p ∧ L.T.CM (gMs m L.c (sz a b) p) (gE0 m L.c a b p)

instance {m : ℕ} (L : SLayer m) (d : ℕ) (a b : ℕ → ℕ) : DecidablePred (GPs L d a b) :=
  fun _ => by unfold GPs; infer_instance

def GAts {m : ℕ} (L : SLayer m) (d : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧ L.guard d a b ∧ ∃ p, GPs L d a b p

instance {m : ℕ} (L : SLayer m) (d : ℕ) (a b : ℕ → ℕ) : Decidable (GAts L d a b) :=
  decidable_of_iff ((∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧ L.guard d a b ∧
      ∃ p ∈ Finset.range d, GPs L d a b p)
    ⟨fun ⟨h1, h2, p, _, hp⟩ => ⟨h1, h2, p, hp⟩, fun ⟨h1, h2, p, hp⟩ =>
      ⟨h1, h2, p, Finset.mem_range.2 (lt_trans (lt_pq L.hc p) (L.lt hp.1)), hp⟩⟩

/-- **The string-pairing rule of a layer** on a weakly decreasing list. -/
def gMoveS {m : ℕ} (L : SLayer m) (l : List ℕ) : List ℕ :=
  if h : GAts L (durf l) (armOf l) (legOf l) then
    dlist (durf l)
      (gA m L.c (armOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))))
      (gB m L.c (legOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))))
  else l

theorem gMoveS_eq {m : ℕ} (L : SLayer m) (l : List ℕ) (h : GAts L (durf l) (armOf l) (legOf l)) :
    gMoveS L l = dlist (durf l)
      (gA m L.c (armOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))))
      (gB m L.c (legOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2)))) := by
  unfold gMoveS; rw [dif_pos h]

theorem gMoveS_of_not {m : ℕ} (L : SLayer m) {l : List ℕ}
    (h : ¬ GAts L (durf l) (armOf l) (legOf l)) : gMoveS L l = l := by
  unfold gMoveS; rw [dif_neg h]

section layer

variable {m : ℕ} (L : SLayer m) {d : ℕ} {a b : ℕ → ℕ} {p M t : ℕ} {e : ℕ × ℕ × ℕ}

theorem gE0_g_of_ne {q : ℕ} (hq : L.cand d q) (hp : L.cand d p) (hqp : q ≠ p) :
    gE0 m L.c (gA m L.c a p M t e) (gB m L.c b p M e) q = gE0 m L.c a b q := by
  obtain ⟨d1, d2⟩ := L.disj hq hp hqp
  obtain ⟨d3, -⟩ := L.disj hp hq (Ne.symm hqp)
  unfold gE0
  rw [sz_g_of_ne hqp d1, sz_g_of_ne (Ne.symm d3) d2, gA_of_ne hqp d1, gA_of_ne (Ne.symm d3) d2]

theorem gMs_g_of_ne {q : ℕ} (hq : L.cand d q) (hp : L.cand d p) (hqp : q ≠ p) :
    gMs m L.c (sz (gA m L.c a p M t e) (gB m L.c b p M e)) q = gMs m L.c (sz a b) q := by
  obtain ⟨d1, d2⟩ := L.disj hq hp hqp
  obtain ⟨d3, -⟩ := L.disj hp hq (Ne.symm hqp)
  unfold gMs; rw [sz_g_of_ne hqp d1, sz_g_of_ne (Ne.symm d3) d2]

/-- The pair-selecting predicate along an orbit of the table. -/
theorem GPs_g (hm : 0 < m) (hp : L.cand d p) (he : L.T.CM M e)
    (he0 : L.T.CM M (gE0 m L.c a b p)) (hM : gMs m L.c (sz a b) p = M) (q : ℕ) :
    GPs L d (gA m L.c a p M t e) (gB m L.c b p M e) q ↔ GPs L d a b q := by
  unfold GPs
  have hU := L.T.sub _ _ he
  by_cases hqp : q = p
  · subst hqp
    rw [gM_g L.hc hm hU, gE0_g L.hc hm hU, hM]
    exact ⟨fun h => ⟨h.1, he0⟩, fun h => ⟨h.1, he⟩⟩
  · constructor
    · rintro ⟨hq, hQ⟩
      exact ⟨hq, by rwa [gMs_g_of_ne L hq hp hqp, gE0_g_of_ne L hq hp hqp] at hQ⟩
    · rintro ⟨hq, hQ⟩
      exact ⟨hq, by rwa [gMs_g_of_ne L hq hp hqp, gE0_g_of_ne L hq hp hqp]⟩

theorem guard_gs (hp : L.cand d p) :
    L.guard d (gA m L.c a p M t e) (gB m L.c b p M e) ↔ L.guard d a b := by
  unfold gA gB; exact L.guard_upd _ _ _ _ _ _ hp

theorem gMoveS_at (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hg : GAts L d a b)
    (he : L.T.CM (gMs m L.c (sz a b) (Nat.find hg.2.2)) e) :
    gMoveS L (dlist d (gA m L.c a (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
        (sz a b (pq L.c (Nat.find hg.2.2)) / m) e)
        (gB m L.c b (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2)) e)) =
      dlist d (gA m L.c a (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          (sz a b (pq L.c (Nat.find hg.2.2)) / m) (L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)) e))
        (gB m L.c b (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          (L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)) e)) := by
  set p := Nat.find hg.2.2 with hpdef
  set M := gMs m L.c (sz a b) p with hMdef
  set t := sz a b (pq L.c p) / m with htdef
  have hpc : GPs L d a b p := Nat.find_spec hg.2.2
  have hlt := L.lt hpc.1
  have hU := L.T.sub _ _ he
  have hA := supp_gA (m := m) (e := e) (M := M) (t := t) L.hc ha hlt
  have hB := supp_gB (m := m) (e := e) (M := M) L.hc hb hlt
  have hiff := GPs_g L hm hpc.1 he hpc.2 hMdef.symm (t := t)
  have hg' : GAts L d (gA m L.c a p M t e) (gB m L.c b p M e) :=
    ⟨notInBlock_g L.hc hm hU hg.1, (guard_gs L hpc.1).2 hg.2.1, p, (hiff p).2 hpc⟩
  have h0 : GAts L (durf (dlist d (gA m L.c a p M t e) (gB m L.c b p M e)))
      (armOf (dlist d (gA m L.c a p M t e) (gB m L.c b p M e)))
      (legOf (dlist d (gA m L.c a p M t e) (gB m L.c b p M e))) := by
    rw [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]; exact hg'
  have hfind : Nat.find h0.2.2 = p := by
    rw [Nat.find_eq_iff]
    simp only [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
    refine ⟨(hiff p).2 hpc, fun q hq => ?_⟩
    rw [hiff q]; exact Nat.find_min hg.2.2 hq
  rw [gMoveS_eq L _ h0, hfind, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
  rw [gM_g L.hc hm hU, t_g hm hU, gE0_g L.hc hm hU]
  have hne := (lt_pq L.hc p).ne'
  congr 1
  · funext k; unfold gA
    by_cases k2 : k = pq L.c p
    · subst k2; simp only [Function.update_self]
    · rw [Function.update_of_ne k2, Function.update_of_ne k2]
      by_cases k1 : k = p
      · subst k1; simp only [Function.update_self]
      · rw [Function.update_of_ne k1, Function.update_of_ne k1, Function.update_of_ne k2,
          Function.update_of_ne k1]
  · funext k; unfold gB
    by_cases k2 : k = pq L.c p
    · subst k2; simp only [Function.update_self]
    · rw [Function.update_of_ne k2, Function.update_of_ne k2]
      by_cases k1 : k = p
      · subst k1; simp only [Function.update_self]
      · rw [Function.update_of_ne k1, Function.update_of_ne k1, Function.update_of_ne k2,
          Function.update_of_ne k1]

theorem gMoveS_iterate_dlist (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hg : GAts L d a b)
    (k : ℕ) :
    (gMoveS L)^[k] (dlist d a b) =
      dlist d (gA m L.c a (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          (sz a b (pq L.c (Nat.find hg.2.2)) / m)
          ((L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)))^[k] (gE0 m L.c a b (Nat.find hg.2.2))))
        (gB m L.c b (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          ((L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)))^[k] (gE0 m L.c a b (Nat.find hg.2.2)))) := by
  have hpc : GPs L d a b (Nat.find hg.2.2) := Nat.find_spec hg.2.2
  have hlt := L.lt hpc.1
  have hmem : ∀ k, L.T.CM (gMs m L.c (sz a b) (Nat.find hg.2.2))
      ((L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)))^[k] (gE0 m L.c a b (Nat.find hg.2.2))) := by
    intro k
    induction k with
    | zero => exact hpc.2
    | succ k ih => rw [Function.iterate_succ_apply']; exact L.T.mem _ _ ih
  induction k with
  | zero => simp only [Function.iterate_zero, id, gA_self L.hc hm hg.1 hlt, gB_self L.hc hm hg.1 hlt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, gMoveS_at L hm ha hb hg (hmem k),
      Function.iterate_succ_apply']

end layer

section partitions

variable {m : ℕ} (L : SLayer m)

theorem gMoveS_iterate_self (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : (gMoveS L)^[m] l = l := by
  by_cases h : GAts L (durf l) (armOf l) (legOf l)
  · have hpc : GPs L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
    have hlt := L.lt hpc.1
    conv_lhs => rw [← dlist_data hs hpos]
    rw [gMoveS_iterate_dlist L hm (armOf_supp l) (legOf_supp l) h m, L.T.per _ _ hpc.2,
      gA_self L.hc hm h.1 hlt, gB_self L.hc hm h.1 hlt, dlist_data hs hpos]
  · have : ∀ j, (gMoveS L)^[j] l = l := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, gMoveS_of_not L h]
    exact this m

theorem gMoveS_valid (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (gMoveS L l).Sorted (· ≥ ·) ∧ (∀ x ∈ gMoveS L l, 0 < x) ∧ (gMoveS L l).sum = l.sum := by
  by_cases h : GAts L (durf l) (armOf l) (legOf l)
  · have hpc : GPs L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
    have hlt := L.lt hpc.1
    have he := L.T.sub _ _ (L.T.mem _ _ hpc.2)
    rw [gMoveS_eq L l h]
    refine ⟨dlist_sorted _ _ _, fun x hx => dlist_pos hx, ?_⟩
    conv_rhs => rw [← dlist_data hs hpos]
    rw [dlist_sum, dlist_sum, sum_g L.hc hlt he rfl rfl]
  · rw [gMoveS_of_not L h]; exact ⟨hs, hpos, rfl⟩

theorem lrank_gMoveS (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : GAts L (durf l) (armOf l) (legOf l)) :
    ((lrank (gMoveS L l) : ℤ) : ZMod m) = ((lrank l : ℤ) : ZMod m) + 1 := by
  have hpc : GPs L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
  have hlt := L.lt hpc.1
  have he0 := L.T.sub _ _ hpc.2
  have he := L.T.sub _ _ (L.T.mem _ _ hpc.2)
  have hres := L.T.res _ _ hpc.2
  have e0 : l = dlist (durf l)
      (gA m L.c (armOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
        (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2)))
      (gB m L.c (legOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))) := by
    rw [gA_self L.hc hm h.1 hlt, gB_self L.hc hm h.1 hlt, dlist_data hs hpos]
  rw [gMoveS_eq L l h]
  conv_rhs => rw [e0]
  rw [lrank_g L.hc hlt, lrank_g L.hc hlt]
  have x1 := X_res (t := sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m) he
  have x0 := X_res (t := sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m) he0
  push_cast at x1 x0 ⊢
  linear_combination x1 - x0 + hres

def gFunS (hm : 0 < m) (n : ℕ) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (gMoveS L (sortedParts p))
    (gMoveS_valid L hm (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(gMoveS_valid L hm (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_gFunS (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    sortedParts (gFunS L hm n p) = gMoveS L (sortedParts p) :=
  sortedParts_toPartition (gMoveS_valid L hm (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem sortedParts_gFunS_iterate (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    sortedParts ((gFunS L hm n)^[j] p) = (gMoveS L)^[j] (sortedParts p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sortedParts_gFunS, ih]

theorem gFunS_iterate_self (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    (gFunS L hm n)^[m] p = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_gFunS_iterate,
    gMoveS_iterate_self L hm (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

def gPermS (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) where
  toFun := gFunS L hm n
  invFun := (gFunS L hm n)^[m - 1]
  left_inv p := by
    show (gFunS L hm n)^[m - 1] (gFunS L hm n p) = p
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
      gFunS_iterate_self]
  right_inv p := by
    show gFunS L hm n ((gFunS L hm n)^[m - 1] p) = p
    rw [← Function.iterate_succ_apply' (gFunS L hm n) (m - 1) p, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, gFunS_iterate_self]

def GDomainS {n : ℕ} (p : Nat.Partition n) : Prop :=
  GAts L (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p))

instance {n : ℕ} : DecidablePred (GDomainS L (n := n)) := fun _ =>
  inferInstanceAs (Decidable (GAts _ _ _ _))

theorem gPermS_pow (hm : 0 < m) (n : ℕ) : gPermS L hm n ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  exact gFunS_iterate_self L hm p

theorem rank_gPermS (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomainS L p) :
    ((rank (gPermS L hm n p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  show ((rank (gFunS L hm n p) : ℤ) : ZMod m) = _
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_gFunS]
  exact lrank_gMoveS L hm (sortedParts_sorted p) (sortedParts_pos p) h

theorem gPermS_of_not (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : ¬ GDomainS L p) :
    gPermS L hm n p = p := by
  show gFunS L hm n p = p
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_gFunS, gMoveS_of_not L h, coe_sortedParts]

theorem gDomainS_gPermS (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomainS L p) :
    GDomainS L (gPermS L hm n p) := by
  show GDomainS L (gFunS L hm n p)
  unfold GDomainS at h ⊢
  rw [sortedParts_gFunS]
  set l := sortedParts p
  have e1 := gMoveS_iterate_dlist L hm (armOf_supp l) (legOf_supp l) h 1
  rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p)] at e1
  have hpc : GPs L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
  have hlt := L.lt hpc.1
  have hC := L.T.mem _ _ hpc.2
  have he := L.T.sub _ _ hC
  rw [Function.iterate_one] at e1
  rw [e1, durf_dlist, armOf_dlist _ (supp_gA L.hc (armOf_supp l) hlt),
    legOf_dlist _ (supp_gB L.hc (legOf_supp l) hlt)]
  have hiff := GPs_g L hm hpc.1 hC hpc.2 rfl
    (t := sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
  exact ⟨notInBlock_g L.hc hm he h.1, (guard_gs L hpc.1).2 h.2.1, _, (hiff _).2 hpc⟩

theorem gDomainS_gPermS_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    GDomainS L p ↔ GDomainS L (gPermS L hm n p) := by
  refine ⟨gDomainS_gPermS L hm, fun h => ?_⟩
  by_contra hp
  rw [gPermS_of_not L hm hp] at h
  exact hp h

theorem not_blockDomain_of_gDomainS {n : ℕ} {p : Nat.Partition n} (h : GDomainS L p) :
    ¬ BlockDomain m p := fun ⟨i, hi, hb⟩ => h.1 i hi hb

end partitions

/-! ### The doubling and tripling string layers -/

def layerS2 {m : ℕ} (T : STable m 2) : SLayer m where
  c := 2
  hc := le_refl 2
  T := T
  cand := cand2
  decCand := inferInstance
  guard := fun _ _ _ => True
  decGuard := fun _ _ _ => inferInstance
  lt := fun {d p} h => by unfold cand2 at h; unfold pq; omega
  disj := fun {d p p'} h h' hne => by unfold cand2 at h h'; unfold pq; omega
  guard_upd := fun _ _ _ _ _ _ _ => Iff.rfl

/-- No doubling pair selects the partition. -/
def guardS3 {m : ℕ} (T2 : STable m 2) (d : ℕ) (a b : ℕ → ℕ) : Prop :=
  ¬ ∃ p ∈ Finset.range d, GPs (layerS2 T2) d a b p

instance {m : ℕ} (T2 : STable m 2) (d : ℕ) (a b : ℕ → ℕ) : Decidable (guardS3 T2 d a b) := by
  unfold guardS3; infer_instance

def layerS3 {m : ℕ} (T3 : STable m 3) (T2 : STable m 2) : SLayer m where
  c := 3
  hc := by norm_num
  T := T3
  cand := cand3
  decCand := inferInstance
  guard := guardS3 T2
  decGuard := fun _ _ _ => inferInstance
  lt := fun {d p} h => by unfold cand3 at h; unfold pq; omega
  disj := fun {d p p'} h h' hne => by unfold cand3 at h h'; unfold pq; omega
  guard_upd := fun {d p} a b x y x' y' hp => by
    unfold guardS3
    refine not_congr (exists_congr fun q => and_congr_right fun hqd => ?_)
    unfold GPs
    refine and_congr_right fun hq => ?_
    have hq' : cand2 d q := hq
    have hp' : cand3 d p := hp
    unfold cand3 at hp'; unfold cand2 at hq'
    have n1 : q ≠ p := by omega
    have n2 : q ≠ pq 3 p := by unfold pq; omega
    have n3 : pq 2 q ≠ p := by unfold pq; omega
    have n4 : pq 2 q ≠ pq 3 p := by unfold pq; omega
    show T2.CM (gMs m 2 (sz _ _) q) (gE0 m 2 _ _ q) ↔ T2.CM (gMs m 2 (sz a b) q) (gE0 m 2 a b q)
    unfold gMs gE0 sz
    simp only [Function.update_of_ne n1, Function.update_of_ne n2, Function.update_of_ne n3,
      Function.update_of_ne n4]

theorem gAts3_not_2 {m : ℕ} (T3 : STable m 3) (T2 : STable m 2) {d : ℕ} {a b : ℕ → ℕ}
    (h : GAts (layerS3 T3 T2) d a b) : ¬ GAts (layerS2 T2) d a b := by
  rintro ⟨-, -, p, hp⟩
  have hp' : cand2 d p := hp.1
  exact h.2.1 ⟨p, Finset.mem_range.2 (by unfold cand2 at hp'; omega), hp⟩

/-! ### The reordered crystal rule keeps every pair's string -/

theorem base_eq_of_nb {m s x : ℕ} (hm : 0 < m) (hx : x ≤ s) (h : ¬ InBlock m s x) :
    base m s = m * (s / m) := by
  unfold base; rw [div_succ_of_mod_ne hm (mod_ne_of_not_inBlock hm hx h)]

theorem gE0_eq_rr_cc {m c d : ℕ} {a b : ℕ → ℕ} (hm : 0 < m)
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {q : ℕ} (hq : q < d) (hq' : pq c q < d) :
    gE0 m c a b q = (rr m a b (pq c q), cc m a b q, cc m a b (pq c q)) := by
  have b1 := base_eq_of_nb hm (Nat.le_add_right _ _) (hnb q hq)
  have b2 := base_eq_of_nb hm (Nat.le_add_right _ _) (hnb (pq c q) hq')
  have h3 := Nat.div_add_mod (a (pq c q) + b (pq c q)) m
  unfold gE0; rw [rr_apply, cc_apply, cc_apply, b1, b2]; simp only [sz]
  ext <;> simp only <;> omega

theorem strOf_gE0_crystalO (O : DOrder) {m c d : ℕ} {a b : ℕ → ℕ} (hm : 0 < m)
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2) {q : ℕ} (hc : 2 ≤ c) (hq' : pq c q < d)
    (hadj : O.τ d (pq c q) = O.τ d q + 1) :
    strOf (gE0 m c (armAtO O m d a b k) (legAtO O m d a b k) q) = strOf (gE0 m c a b q) := by
  have hq : q < d := lt_trans (lt_pq hc q) hq'
  have hnb' := notInBlock_atO O hnb k
  rw [gE0_eq_rr_cc hm hnb' hq hq', gE0_eq_rr_cc hm hnb hq hq']
  have r1 : rr m (armAtO O m d a b k) (legAtO O m d a b k) (pq c q) = rr m a b (pq c q) := by
    rw [rr_apply, rr_apply, armAtO_add_legAtO O hnb k hq']
  have c1 : cc m (armAtO O m d a b k) (legAtO O m d a b k) q =
      cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d q) := by
    rw [cc_apply, armAtO_add_legAtO O hnb k hq, armAtO_of_lt O hq]; omega
  have c2 : cc m (armAtO O m d a b k) (legAtO O m d a b k) (pq c q) =
      cmove (rrO O m d a b) d (ccO O m d a b) k (O.τ d q + 1) := by
    rw [cc_apply, armAtO_add_legAtO O hnb k hq', armAtO_of_lt O hq', hadj]; omega
  have hP : O.τ d q + 2 ≤ d := by have := O.τ_lt hq'; omega
  have key := cmove_block (rrO O m d a b) (ccO O m d a b) hP (ccO_le_rrO O hnb) hk
  have s1 : rrO O m d a b (O.τ d q + 1) = rr m a b (pq c q) := by
    rw [rrO, ← hadj, O.στ hq']
  have s2 : ccO O m d a b (O.τ d q) = cc m a b q := by rw [ccO_apply, O.στ hq]
  have s3 : ccO O m d a b (O.τ d q + 1) = cc m a b (pq c q) := by rw [ccO_apply, ← hadj, O.στ hq']
  rw [s1, s2, s3] at key
  unfold strOf; simp only
  rw [r1, c1, c2, key]

theorem GPs_crystalO (O : DOrder) {m : ℕ} (L : SLayer m) {d : ℕ} {a b : ℕ → ℕ} (hm : 0 < m)
    (hadj : ∀ q, L.cand d q → O.τ d (pq L.c q) = O.τ d q + 1)
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2) (q : ℕ) :
    GPs L d (armAtO O m d a b k) (legAtO O m d a b k) q ↔ GPs L d a b q := by
  unfold GPs
  refine and_congr_right fun hq => ?_
  have hlt := L.lt hq
  have hsz : sz (armAtO O m d a b k) (legAtO O m d a b k) = sz a b :=
    funext fun j => armAtO_add_legAtO_all O hnb k j
  rw [hsz]
  exact L.T.str _ _ _ (by rw [← hsz]; exact gE0_mem L.hc hm (notInBlock_atO O hnb k) hlt)
    (gE0_mem L.hc hm hnb hlt) (strOf_gE0_crystalO O hm hnb hk L.hc hlt (hadj q hq))

/-! ### Block rule, string layers and the reordered crystal rule -/

section stage

variable {m : ℕ} (T2 : STable m 2) (T3 : STable m 3) (O : DOrder)
  (hadj2 : ∀ d q, cand2 d q → O.τ d (pq 2 q) = O.τ d q + 1)
  (hadj3 : ∀ d q, cand3 d q → O.τ d (pq 3 q) = O.τ d q + 1)

include hadj2 in
theorem gAts2_crystalO (hm : 0 < m) {d : ℕ} {a b : ℕ → ℕ}
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2) :
    GAts (layerS2 T2) d (armAtO O m d a b k) (legAtO O m d a b k) ↔ GAts (layerS2 T2) d a b := by
  unfold GAts
  have h := GPs_crystalO O (layerS2 T2) hm (fun q hq => hadj2 d q hq) hnb hk
  simp only [h]
  exact ⟨fun ⟨_, h2⟩ => ⟨hnb, h2⟩, fun ⟨_, h2⟩ => ⟨notInBlock_atO O hnb k, h2⟩⟩

include hadj2 hadj3 in
theorem gAts3_crystalO (hm : 0 < m) {d : ℕ} {a b : ℕ → ℕ}
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sigO O m d a b).1 + (sigO O m d a b).2) :
    GAts (layerS3 T3 T2) d (armAtO O m d a b k) (legAtO O m d a b k) ↔
      GAts (layerS3 T3 T2) d a b := by
  unfold GAts
  have h3 := GPs_crystalO O (layerS3 T3 T2) hm (fun q hq => hadj3 d q hq) hnb hk
  have h2 := GPs_crystalO O (layerS2 T2) hm (fun q hq => hadj2 d q hq) hnb hk
  have hg : (layerS3 T3 T2).guard d (armAtO O m d a b k) (legAtO O m d a b k) ↔
      (layerS3 T3 T2).guard d a b := by
    show guardS3 T2 d _ _ ↔ guardS3 T2 d a b
    unfold guardS3; simp only [h2]
  simp only [h3, hg]
  exact ⟨fun ⟨_, h⟩ => ⟨hnb, h⟩, fun ⟨_, h⟩ => ⟨notInBlock_atO O hnb k, h⟩⟩

/-- Both string layers, as one predicate. -/
def GSAny {n : ℕ} (p : Nat.Partition n) : Prop :=
  GDomainS (layerS2 T2) p ∨ GDomainS (layerS3 T3 T2) p

include hadj2 hadj3 in
theorem gsAny_crystalPermO_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    GSAny T2 T3 p ↔ GSAny T2 T3 (crystalPermO O m n hm p) := by
  by_cases hc : CrystalDomainO O m p
  · show _ ↔ GSAny T2 T3 (crystalFunO O m n p)
    unfold GSAny GDomainS
    rw [sortedParts_crystalFunO]
    set l := sortedParts p
    have e1 := crystalMoveO_iterate_dlist O hm (armOf_supp l) (legOf_supp l) hc 1
    rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p),
      Function.iterate_one] at e1
    set k := rot m (sigO O m (durf l) (armOf l) (legOf l)).2
    have hk : k ≤ (sigO O m (durf l) (armOf l) (legOf l)).1 +
        (sigO O m (durf l) (armOf l) (legOf l)).2 := le_of_inBlock (inBlock_rot hm hc.2)
    have hA := supp_armAtO O (m := m) (b := legOf l) (armOf_supp l) k
    have hB := supp_legAtO O (m := m) (a := armOf l) (legOf_supp l) k
    rw [e1, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB,
      gAts2_crystalO T2 O hadj2 hm hc.1 hk, gAts3_crystalO T2 T3 O hadj2 hadj3 hm hc.1 hk]
  · rw [crystalPermO_of_not O hm hc]

instance {n : ℕ} : DecidablePred (GSAny T2 T3 (n := n)) := fun p =>
  inferInstanceAs (Decidable (GDomainS (layerS2 T2) p ∨ GDomainS (layerS3 T3 T2) p))

/-- The reordered crystal rule, acting only outside both string layers. -/
def crystalPermOS (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  Equiv.Perm.ofSubtype ((crystalPermO O m n hm).subtypePerm (p := fun q => ¬ GSAny T2 T3 q)
    (fun q => (gsAny_crystalPermO_iff T2 T3 O hadj2 hadj3 hm q).not))

theorem crystalPermOS_of_g (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GSAny T2 T3 p) :
    crystalPermOS T2 T3 O hadj2 hadj3 hm n p = p :=
  Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun q => ¬ GSAny T2 T3 q) _ (fun hn => hn h)

theorem crystalPermOS_of_not_g (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : ¬ GSAny T2 T3 p) :
    crystalPermOS T2 T3 O hadj2 hadj3 hm n p = crystalPermO O m n hm p := by
  unfold crystalPermOS
  rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun q => ¬ GSAny T2 T3 q) _ h]
  rfl

/-- **Block rule, then string pairing (doubling, tripling), then the reordered crystal rule.** -/
def starPerm (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  (blockPerm m n hm).trans ((gPermS (layerS2 T2) hm n).trans
    ((gPermS (layerS3 T3 T2) hm n).trans (crystalPermOS T2 T3 O hadj2 hadj3 hm n)))

/-- Where `starPerm` acts. -/
def StarDomain {n : ℕ} (p : Nat.Partition n) : Prop :=
  BlockDomain m p ∨ GDomainS (layerS2 T2) p ∨ GDomainS (layerS3 T3 T2) p ∨
    (CrystalDomainO O m p ∧ ¬ GSAny T2 T3 p)

instance {n : ℕ} : DecidablePred (StarDomain T2 T3 O (n := n)) := fun p =>
  inferInstanceAs (Decidable (BlockDomain m p ∨ GDomainS (layerS2 T2) p ∨
    GDomainS (layerS3 T3 T2) p ∨ (CrystalDomainO O m p ∧ ¬ GSAny T2 T3 p)))

theorem gDomainS3_not_2 {n : ℕ} {p : Nat.Partition n} (h : GDomainS (layerS3 T3 T2) p) :
    ¬ GDomainS (layerS2 T2) p := gAts3_not_2 T3 T2 h

theorem star_of_block (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : BlockDomain m p) :
    starPerm T2 T3 O hadj2 hadj3 hm n p = blockPerm m n hm p := by
  have h1 := blockDomain_blockPerm hm h
  have h2 : ¬ GDomainS (layerS2 T2) (blockPerm m n hm p) :=
    fun hg => not_blockDomain_of_gDomainS _ hg h1
  have h3 : ¬ GDomainS (layerS3 T3 T2) (blockPerm m n hm p) :=
    fun hg => not_blockDomain_of_gDomainS _ hg h1
  show crystalPermOS T2 T3 O hadj2 hadj3 hm n (gPermS (layerS3 T3 T2) hm n
    (gPermS (layerS2 T2) hm n (blockPerm m n hm p))) = _
  rw [gPermS_of_not _ hm h2, gPermS_of_not _ hm h3,
    crystalPermOS_of_not_g T2 T3 O hadj2 hadj3 hm (by unfold GSAny; tauto),
    crystalPermO_of_not O hm (fun hc => not_blockDomain_of_crystalDomainO O hc h1)]

theorem star_of_g2 (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomainS (layerS2 T2) p) :
    starPerm T2 T3 O hadj2 hadj3 hm n p = gPermS (layerS2 T2) hm n p := by
  have h1 := gDomainS_gPermS _ hm h
  have h2 : ¬ GDomainS (layerS3 T3 T2) (gPermS (layerS2 T2) hm n p) :=
    fun hg => gDomainS3_not_2 T2 T3 hg h1
  show crystalPermOS T2 T3 O hadj2 hadj3 hm n (gPermS (layerS3 T3 T2) hm n
    (gPermS (layerS2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_gDomainS _ h), gPermS_of_not _ hm h2,
    crystalPermOS_of_g T2 T3 O hadj2 hadj3 hm (Or.inl h1)]

theorem star_of_g3 (hm : 0 < m) {n : ℕ} {p : Nat.Partition n}
    (h : GDomainS (layerS3 T3 T2) p) :
    starPerm T2 T3 O hadj2 hadj3 hm n p = gPermS (layerS3 T3 T2) hm n p := by
  show crystalPermOS T2 T3 O hadj2 hadj3 hm n (gPermS (layerS3 T3 T2) hm n
    (gPermS (layerS2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_gDomainS _ h),
    gPermS_of_not _ hm (gDomainS3_not_2 T2 T3 h),
    crystalPermOS_of_g T2 T3 O hadj2 hadj3 hm (Or.inr (gDomainS_gPermS _ hm h))]

theorem star_of_crystal (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : CrystalDomainO O m p)
    (hg : ¬ GSAny T2 T3 p) :
    starPerm T2 T3 O hadj2 hadj3 hm n p = crystalPermO O m n hm p := by
  show crystalPermOS T2 T3 O hadj2 hadj3 hm n (gPermS (layerS3 T3 T2) hm n
    (gPermS (layerS2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_crystalDomainO O h),
    gPermS_of_not _ hm (fun h' => hg (Or.inl h')), gPermS_of_not _ hm (fun h' => hg (Or.inr h')),
    crystalPermOS_of_not_g T2 T3 O hadj2 hadj3 hm hg]

theorem star_of_not (hm : 0 < m) {n : ℕ} {p : Nat.Partition n}
    (h : ¬ StarDomain T2 T3 O p) : starPerm T2 T3 O hadj2 hadj3 hm n p = p := by
  unfold StarDomain at h
  push_neg at h
  obtain ⟨hb, h2, h3, hc⟩ := h
  have hg : ¬ GSAny T2 T3 p := by unfold GSAny; tauto
  show crystalPermOS T2 T3 O hadj2 hadj3 hm n (gPermS (layerS3 T3 T2) hm n
    (gPermS (layerS2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm hb, gPermS_of_not _ hm h2, gPermS_of_not _ hm h3,
    crystalPermOS_of_not_g T2 T3 O hadj2 hadj3 hm hg, crystalPermO_of_not O hm (fun h' => hg (hc h'))]

theorem starDomain_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    StarDomain T2 T3 O p ↔ StarDomain T2 T3 O (starPerm T2 T3 O hadj2 hadj3 hm n p) := by
  constructor
  · rintro (h | h | h | ⟨h, hg⟩)
    · rw [star_of_block T2 T3 O hadj2 hadj3 hm h]; exact Or.inl (blockDomain_blockPerm hm h)
    · rw [star_of_g2 T2 T3 O hadj2 hadj3 hm h]; exact Or.inr (Or.inl (gDomainS_gPermS _ hm h))
    · rw [star_of_g3 T2 T3 O hadj2 hadj3 hm h]
      exact Or.inr (Or.inr (Or.inl (gDomainS_gPermS _ hm h)))
    · rw [star_of_crystal T2 T3 O hadj2 hadj3 hm h hg]
      exact Or.inr (Or.inr (Or.inr ⟨crystalDomainO_crystalPermO O hm h,
        fun h' => hg ((gsAny_crystalPermO_iff T2 T3 O hadj2 hadj3 hm p).2 h')⟩))
  · intro h
    by_contra hp
    rw [star_of_not T2 T3 O hadj2 hadj3 hm hp] at h
    exact hp h

theorem starPerm_pow (hm : 0 < m) (n : ℕ) : starPerm T2 T3 O hadj2 hadj3 hm n ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  by_cases hb : BlockDomain m p
  · rw [iterate_agree (f := blockPerm m n hm) (g := starPerm T2 T3 O hadj2 hadj3 hm n)
      (P := BlockDomain m) (fun x hx => star_of_block T2 T3 O hadj2 hadj3 hm hx)
      (fun x hx => blockDomain_blockPerm hm hx) hb m,
      Equiv.Perm.iterate_eq_pow, blockPerm_pow, Equiv.Perm.one_apply]
  by_cases h2 : GDomainS (layerS2 T2) p
  · rw [iterate_agree (f := gPermS (layerS2 T2) hm n) (g := starPerm T2 T3 O hadj2 hadj3 hm n)
      (P := GDomainS (layerS2 T2)) (fun x hx => star_of_g2 T2 T3 O hadj2 hadj3 hm hx)
      (fun x hx => gDomainS_gPermS _ hm hx) h2 m,
      Equiv.Perm.iterate_eq_pow, gPermS_pow, Equiv.Perm.one_apply]
  by_cases h3 : GDomainS (layerS3 T3 T2) p
  · rw [iterate_agree (f := gPermS (layerS3 T3 T2) hm n)
      (g := starPerm T2 T3 O hadj2 hadj3 hm n)
      (P := GDomainS (layerS3 T3 T2)) (fun x hx => star_of_g3 T2 T3 O hadj2 hadj3 hm hx)
      (fun x hx => gDomainS_gPermS _ hm hx) h3 m,
      Equiv.Perm.iterate_eq_pow, gPermS_pow, Equiv.Perm.one_apply]
  have hg : ¬ GSAny T2 T3 p := by unfold GSAny; tauto
  by_cases hc : CrystalDomainO O m p
  · rw [iterate_agree (f := crystalPermO O m n hm) (g := starPerm T2 T3 O hadj2 hadj3 hm n)
      (P := fun x => CrystalDomainO O m x ∧ ¬ GSAny T2 T3 x)
      (fun x hx => star_of_crystal T2 T3 O hadj2 hadj3 hm hx.1 hx.2)
      (fun x hx => ⟨crystalDomainO_crystalPermO O hm hx.1,
        fun h' => hx.2 ((gsAny_crystalPermO_iff T2 T3 O hadj2 hadj3 hm x).2 h')⟩)
      ⟨hc, hg⟩ m, Equiv.Perm.iterate_eq_pow, crystalPermO_pow, Equiv.Perm.one_apply]
  · have hn : ¬ StarDomain T2 T3 O p := by
      rintro (h | h | h | ⟨h, _⟩) <;> contradiction
    have key : ∀ k, (starPerm T2 T3 O hadj2 hadj3 hm n)^[k] p = p := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, star_of_not T2 T3 O hadj2 hadj3 hm hn]
    exact key m

theorem rank_starPerm (hm : Odd m) {n : ℕ} {p : Nat.Partition n} (h : StarDomain T2 T3 O p) :
    ((rank (starPerm T2 T3 O hadj2 hadj3 hm.pos n p) : ℤ) : ZMod m) =
      ((rank p : ℤ) : ZMod m) + 1 := by
  rcases h with h | h | h | ⟨h, hg⟩
  · rw [star_of_block T2 T3 O hadj2 hadj3 hm.pos h]; exact rank_blockPerm hm h
  · rw [star_of_g2 T2 T3 O hadj2 hadj3 hm.pos h]; exact rank_gPermS _ hm.pos h
  · rw [star_of_g3 T2 T3 O hadj2 hadj3 hm.pos h]; exact rank_gPermS _ hm.pos h
  · rw [star_of_crystal T2 T3 O hadj2 hadj3 hm.pos h hg]; exact rank_crystalPermO O hm h

set_option maxHeartbeats 2000000 in
include hadj2 hadj3 in
theorem starDomain_equidistributed (hm : Odd m) (n : ℕ) (x y : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // StarDomain T2 T3 O p} =>
        ((rank p.1 : ℤ) : ZMod m) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // StarDomain T2 T3 O p} =>
        ((rank p.1 : ℤ) : ZMod m) = y).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  let σ : Equiv.Perm {p : Nat.Partition n // StarDomain T2 T3 O p} :=
    (starPerm T2 T3 O hadj2 hadj3 hm.pos n).subtypePerm (starDomain_iff T2 T3 O hadj2 hadj3 hm.pos)
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod m) = ((rank q.1 : ℤ) : ZMod m) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact rank_starPerm T2 T3 O hadj2 hadj3 hm q.2
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ hσ x y

end stage

/-! ### A factor order with every pair adjacent -/

/-- A factor order from lists `ord d`, each a duplicate-free listing of `{0, …, d−1}`. -/
def DOrder.ofLists (ord : ℕ → List ℕ) (hnd : ∀ d, (ord d).Nodup) (hmem : ∀ d x, x ∈ ord d ↔ x < d) :
    DOrder :=
  have hlen : ∀ d, (ord d).length = d := fun d => by
    have h1 : (ord d).toFinset = Finset.range d := by
      ext x; rw [List.mem_toFinset, Finset.mem_range, hmem]
    rw [← List.toFinset_card_of_nodup (hnd d), h1, Finset.card_range]
  { σ := fun d j => (ord d).getD j 0
    τ := fun d x => (ord d).idxOf x
    σ_lt := fun {d j} hj => by
      have hj' : j < (ord d).length := by rw [hlen]; exact hj
      rw [List.getD_eq_getElem _ _ hj']; exact (hmem d _).1 (List.getElem_mem hj')
    τ_lt := fun {d x} hx => by
      have := List.idxOf_lt_length_iff.2 ((hmem d x).2 hx); rwa [hlen] at this
    στ := fun {d x} hx => by
      have h := List.idxOf_lt_length_iff.2 ((hmem d x).2 hx)
      rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf h]
    τσ := fun {d j} hj => by
      have hj' : j < (ord d).length := by rw [hlen]; exact hj
      rw [List.getD_eq_getElem _ _ hj', List.idxOf_getElem (hnd d)] }

theorem DOrder.ofLists_adj (ord : ℕ → List ℕ) (hnd : ∀ d, (ord d).Nodup)
    (hmem : ∀ d x, x ∈ ord d ↔ x < d) {d q y : ℕ} {pre rest : List ℕ}
    (h : ord d = pre ++ q :: y :: rest) :
    (DOrder.ofLists ord hnd hmem).τ d y = (DOrder.ofLists ord hnd hmem).τ d q + 1 := by
  show (ord d).idxOf y = (ord d).idxOf q + 1
  have hn := hnd d
  rw [h] at hn ⊢
  rw [List.nodup_append] at hn
  obtain ⟨-, hn2, hdisj⟩ := hn
  have hq : q ∉ pre := fun hm => hdisj hm List.mem_cons_self
  have hy : y ∉ pre := fun hm => hdisj hm (List.mem_cons_of_mem _ List.mem_cons_self)
  have hqy : q ≠ y := by
    intro e; rw [List.nodup_cons] at hn2; exact hn2.1 (e ▸ List.mem_cons_self)
  rw [List.idxOf_append_of_not_mem hq, List.idxOf_append_of_not_mem hy, List.idxOf_cons_self,
    List.idxOf_cons_ne _ hqy, List.idxOf_cons_self]

/-- Coordinates belonging to some doubling or tripling pair. -/
def pairedAt (d x : ℕ) : Prop :=
  (∃ q ∈ Finset.range d, cand2 d q ∧ (x = q ∨ x = pq 2 q)) ∨
    (∃ q ∈ Finset.range d, cand3 d q ∧ (x = q ∨ x = pq 3 q))

instance (d x : ℕ) : Decidable (pairedAt d x) := by unfold pairedAt; infer_instance

/-- Other coordinates in increasing order, then the doubling pairs, then the tripling pairs. -/
def starOrd (d : ℕ) : List ℕ :=
  ((List.range d).filter fun x => !decide (pairedAt d x)) ++
    (((List.range d).filter fun q => decide (cand2 d q)).flatMap fun q => [q, pq 2 q]) ++
    (((List.range d).filter fun q => decide (cand3 d q)).flatMap fun q => [q, pq 3 q])

theorem pairwise_filter_range {d : ℕ} {P : ℕ → Prop} [DecidablePred P] {R : ℕ → ℕ → Prop}
    (h : ∀ x y, P x → P y → x < y → R x y) :
    ((List.range d).filter fun q => decide (P q)).Pairwise R := by
  rw [List.pairwise_filter]
  exact (List.pairwise_lt_range).imp (fun {x y} hxy hx hy =>
    h x y (by simpa using hx) (by simpa using hy) hxy)

theorem starOrd_nodup (d : ℕ) : (starOrd d).Nodup := by
  unfold starOrd
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨(List.nodup_range).filter _, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, pairwise_filter_range fun x y hx hy hxy => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hq
      have := hq.2; unfold cand2 at this
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_false_eq_true]
      unfold pq; omega
    · intro z hz1 hz2
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz1 hz2
      unfold cand2 at hx hy; unfold pq at hz1 hz2; omega
  · intro x hx hy
    simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    obtain ⟨q, ⟨hqd, hq⟩, hxq⟩ := hy
    exact hx.2 (Or.inl ⟨q, Finset.mem_range.2 hqd, hq, hxq⟩)
  · rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, pairwise_filter_range fun x y hx hy hxy => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hq
      have := hq.2; unfold cand3 at this
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_false_eq_true]
      unfold pq; omega
    · intro z hz1 hz2
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz1 hz2
      unfold cand3 at hx hy; unfold pq at hz1 hz2; omega
  · intro x hx hy
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    obtain ⟨q, ⟨hqd, hq⟩, hxq⟩ := hy
    simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true',
      decide_eq_false_iff_not, List.mem_flatMap, decide_eq_true_eq, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨-, hx⟩ | ⟨q', ⟨hqd', hq'⟩, hxq'⟩
    · exact hx (Or.inr ⟨q, Finset.mem_range.2 hqd, hq, hxq⟩)
    · unfold cand2 at hq'; unfold cand3 at hq; unfold pq at hxq hxq'; omega

theorem mem_starOrd (d x : ℕ) : x ∈ starOrd d ↔ x < d := by
  unfold starOrd
  simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_flatMap, decide_eq_true_eq, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨h, -⟩ | ⟨q, ⟨hqd, hq⟩, hxq⟩) | ⟨q, ⟨hqd, hq⟩, hxq⟩)
    · exact h
    · unfold cand2 at hq; unfold pq at hxq; omega
    · unfold cand3 at hq; unfold pq at hxq; omega
  · intro hx
    by_cases hp : pairedAt d x
    · rcases hp with ⟨q, hqd, hq, hxq⟩ | ⟨q, hqd, hq, hxq⟩
      · exact Or.inl (Or.inr ⟨q, ⟨Finset.mem_range.1 hqd, hq⟩, hxq⟩)
      · exact Or.inr ⟨q, ⟨Finset.mem_range.1 hqd, hq⟩, hxq⟩
    · exact Or.inl (Or.inl ⟨hx, hp⟩)

/-- **The order used by `starPerm`.** -/
def starOrder : DOrder := DOrder.ofLists starOrd starOrd_nodup mem_starOrd

theorem starOrder_adj2 (d q : ℕ) (hq : cand2 d q) :
    starOrder.τ d (pq 2 q) = starOrder.τ d q + 1 := by
  have hmem : q ∈ (List.range d).filter fun q => decide (cand2 d q) := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by unfold cand2 at hq; omega, hq⟩
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hmem
  refine DOrder.ofLists_adj starOrd starOrd_nodup mem_starOrd (pre :=
    ((List.range d).filter fun x => !decide (pairedAt d x)) ++ X.flatMap fun q => [q, pq 2 q])
    (rest := (Y.flatMap fun q => [q, pq 2 q]) ++
      (((List.range d).filter fun q => decide (cand3 d q)).flatMap fun q => [q, pq 3 q])) ?_
  unfold starOrd; rw [hXY]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.cons_append,
    List.nil_append, List.singleton_append]

theorem starOrder_adj3 (d q : ℕ) (hq : cand3 d q) :
    starOrder.τ d (pq 3 q) = starOrder.τ d q + 1 := by
  have hmem : q ∈ (List.range d).filter fun q => decide (cand3 d q) := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by unfold cand3 at hq; omega, hq⟩
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hmem
  refine DOrder.ofLists_adj starOrd starOrd_nodup mem_starOrd (pre :=
    ((List.range d).filter fun x => !decide (pairedAt d x)) ++
      (((List.range d).filter fun q => decide (cand2 d q)).flatMap fun q => [q, pq 2 q]) ++
      X.flatMap fun q => [q, pq 3 q])
    (rest := Y.flatMap fun q => [q, pq 3 q]) ?_
  unfold starOrd; rw [hXY]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.cons_append,
    List.nil_append, List.singleton_append]

/-! ### Finite string tables -/

/-- The member `r` exists in `U(K)`. -/
def memberOK (m c K r : ℕ) : Prop := r ≤ m - 2 ∧ c * r ≤ K ∧ (K - c * r) % m ≠ m - 1

instance (m c K r : ℕ) : Decidable (memberOK m c K r) := by unfold memberOK; infer_instance

/-- Length of the string `(r, μ)` of member `r`. -/
def strLen (m c K : ℕ) (s : ℕ × ℕ) : ℕ := (K - c * s.1) % m + s.1 + 1 - 2 * s.2

/-- All strings `(r, μ)`, ordered by `r`, then `μ`. -/
def strList (m c K : ℕ) : List (ℕ × ℕ) :=
  (List.range (m - 1)).flatMap fun r =>
    if memberOK m c K r then (List.range (min ((K - c * r) % m) r + 1)).map fun μ => (r, μ) else []

/-- The strings whose length is `ρ` modulo `m`. -/
def strClass (m c K ρ : ℕ) : List (ℕ × ℕ) :=
  (strList m c K).filter fun s => strLen m c K s % m = ρ

/-- The cycled group of strings containing `s`: itself if its length is `≡ 0`, otherwise the
string of complementary length with the same index in its class, if there is one. -/
def strGroup (m c K : ℕ) (s : ℕ × ℕ) : Option (List (ℕ × ℕ)) :=
  if strLen m c K s % m = 0 then some [s]
  else
    let ρ := strLen m c K s % m
    let i := (strClass m c K ρ).idxOf s
    if ρ < m - ρ then
      (if i < (strClass m c K (m - ρ)).length then some [s, (strClass m c K (m - ρ)).getD i s]
        else none)
    else
      (if i < (strClass m c K (m - ρ)).length then some [(strClass m c K (m - ρ)).getD i s, s]
        else none)

/-- Cycled elements of `U(K)`. -/
def CMt (m c K : ℕ) (e : ℕ × ℕ × ℕ) : Prop := UMem m c K e ∧ (strGroup m c K (strOf e)).isSome

instance (m c K : ℕ) (e : ℕ × ℕ × ℕ) : Decidable (CMt m c K e) := by unfold CMt; infer_instance

/-- The elements of a group of strings, in lexicographic order. -/
def grpElems (m c K : ℕ) (G : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (boxList m).filter fun e => decide (UMem m c K e) && decide (strOf e ∈ G)

/-- Inside its group, the `k`-th element of residue `ρ` goes to the `k`-th of residue `ρ + 1`. -/
def nxtt (m c K : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match strGroup m c K (strOf e) with
  | some G =>
    ((grpElems m c K G).filter fun x => decide (ures m c K x = ures m c K e + 1)).getD
      (((grpElems m c K G).filter fun x => decide (ures m c K x = ures m c K e)).idxOf e) e
  | none => e

/-- The finite check for one key. -/
def STabOK (m c K : ℕ) : Prop :=
  ∀ e ∈ boxList m, CMt m c K e →
    CMt m c K (nxtt m c K e) ∧ ures m c K (nxtt m c K e) = ures m c K e + 1 ∧
      (nxtt m c K)^[m] e = e

instance (m c K : ℕ) : Decidable (STabOK m c K) := by unfold STabOK; infer_instance

/-- From finitely many checked keys to a string table for every `M`. -/
def STable.ofKeys (m c : ℕ) (hm : 0 < m) (canon : ℕ → ℕ) (keys : List ℕ)
    (hk : ∀ M, canon M ∈ keys) (hok : ∀ K ∈ keys, STabOK m c K)
    (hmem : ∀ M e, UMem m c M e ↔ UMem m c (canon M) e)
    (hres : ∀ M e, UMem m c M e → ures m c M e = ures m c (canon M) e) : STable m c where
  CM M e := CMt m c (canon M) e
  decCM := fun _ _ => inferInstance
  nxt M := nxtt m c (canon M)
  sub M e he := (hmem M e).2 he.1
  mem M e he := (hok _ (hk M) e (mem_boxList hm he.1) he).1
  res M e he := by
    obtain ⟨h1, h2, -⟩ := hok _ (hk M) e (mem_boxList hm he.1) he
    rw [hres M e ((hmem M e).2 he.1), hres M _ ((hmem M _).2 h1.1), h2]
  per M e he := (hok _ (hk M) e (mem_boxList hm he.1) he).2.2
  str M e e' he he' hs := by
    unfold CMt
    rw [hs]
    exact ⟨fun h => ⟨(hmem M e').1 he', h.2⟩, fun h => ⟨(hmem M e).1 he, h.2⟩⟩

end OPAC001
