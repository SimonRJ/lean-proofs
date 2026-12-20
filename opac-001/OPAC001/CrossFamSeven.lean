/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Cross-size cycle families for the `m = 7` starPerm residual

The `m = 7` version of `CrossFam.lean`. A family has seven region keys (corner ranks
`0, 1, …, 6` in order, possibly different Durfee sizes) and, for each position `i`, a linear map
`phi i` from a parameter vector `p` to the quotient vector of that region, with a left inverse
`psi i`. The move sends the point with parameter `p` at position `i` to the point with the same
parameter at position `i + 1 mod 7`.
-/
import OPAC001.FullSeven

namespace OPAC001
namespace InertSeven

open Finset

structure Fam where
  key : ℕ → ℕ
  np : ℕ
  phi : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  psi : ℕ → (ℕ → ℕ) → (ℕ → ℕ)

/-- Block quotients of a list. -/
def tq (l : List ℕ) (j : ℕ) : ℕ := (armOf l j + legOf l j) / 7

def Fam.dd (F : Fam) (i : ℕ) : ℕ := dig (F.key i) 0

def Fam.size (F : Fam) (i : ℕ) (p : ℕ → ℕ) : ℕ :=
  F.dd i * F.dd i + ∑ j ∈ range (F.dd i), (j + 1) * (7 * F.phi i p j) + CS (F.key i)

/-- A good region code with Durfee size at most 9. -/
def GoodKey9 (x : ℕ) : Prop :=
  dig x 0 ≤ 9 ∧ Res7 (dig x 0) (decA x) (decB x) ∧ codeOf (dig x 0) (decA x) (decB x) = x

instance (x : ℕ) : Decidable (GoodKey9 x) := by unfold GoodKey9; infer_instance

structure Fam.Good (F : Fam) : Prop where
  key : ∀ i < 7, GoodKey9 (F.key i)
  dist : ∀ i < 7, ∀ j < 7, F.key i = F.key j → i = j
  rank : ∀ i < 7, (RK (F.key ((i + 1) % 7)) - RK (F.key i)) % 7 = 1
  psi_phi : ∀ i < 7, ∀ p, Supp F.np p → F.psi i (F.phi i p) = p
  supp_psi : ∀ i < 7, ∀ t, Supp F.np (F.psi i t)
  supp_phi : ∀ i < 7, ∀ p, Supp (F.dd i) (F.phi i p)
  low_phi : ∀ i < 7, ∀ p j, InertFive.Low (F.dd i) j → F.phi i p j = 0
  size : ∀ i < 7, ∀ p, Supp F.np p → F.size i p = F.size 0 p

def InPiece (F : Fam) (i : ℕ) (l : List ℕ) : Prop :=
  durf l ≤ 9 ∧ Res7 (durf l) (armOf l) (legOf l) ∧ codeOf (durf l) (armOf l) (legOf l) = F.key i ∧
    ∀ j < durf l, F.phi i (F.psi i (tq l)) j = tq l j

instance (F : Fam) (i : ℕ) : DecidablePred (InPiece F i) := fun l => by
  unfold InPiece; infer_instance

def InFam (F : Fam) (l : List ℕ) : Prop := ∃ i, i < 7 ∧ InPiece F i l

instance (F : Fam) : DecidablePred (InFam F) := fun l => by unfold InFam; infer_instance

def famMove (F : Fam) (l : List ℕ) : List ℕ :=
  if h : InFam F l then
    pt (F.key ((Nat.find h + 1) % 7)) (F.phi ((Nat.find h + 1) % 7) (F.psi (Nat.find h) (tq l)))
  else l

variable {F : Fam}

theorem pt_data {x : ℕ} {t : ℕ → ℕ} (ht : Supp (dig x 0) t) :
    durf (pt x t) = dig x 0 ∧ armOf (pt x t) = (fun j => 7 * t j + decA x j) ∧
      legOf (pt x t) = decB x ∧ tq (pt x t) = t := by
  have hA := supp_ptA ht
  refine ⟨durf_dlist _ _ _, armOf_dlist _ hA, legOf_dlist _ (supp_decB x), ?_⟩
  funext j
  unfold tq pt
  rw [armOf_dlist _ hA, legOf_dlist _ (supp_decB x)]
  have := decAB_le x j
  show (7 * t j + decA x j + decB x j) / 7 = t j
  omega

theorem piece_pt (hF : F.Good) {i : ℕ} (hi : i < 7) {p : ℕ → ℕ} (hp : Supp F.np p) :
    InPiece F i (pt (F.key i) (F.phi i p)) ∧
      famMove F (pt (F.key i) (F.phi i p)) =
        pt (F.key ((i + 1) % 7)) (F.phi ((i + 1) % 7) p) := by
  obtain ⟨hd, hres, hcode⟩ := hF.key i hi
  have ht : Supp (dig (F.key i) 0) (F.phi i p) := hF.supp_phi i hi p
  obtain ⟨e1, e2, e3, e4⟩ := pt_data ht
  have hcd : codeOf (durf (pt (F.key i) (F.phi i p))) (armOf (pt (F.key i) (F.phi i p)))
      (legOf (pt (F.key i) (F.phi i p))) = F.key i := by
    rw [e1, e2, e3, codeOf_add7, hcode]
  have hin : InPiece F i (pt (F.key i) (F.phi i p)) := by
    refine ⟨by rw [e1]; exact hd, ?_, hcd, ?_⟩
    · rw [e1, e2, e3]
      exact (res7_region (decA (F.key i)) (decB (F.key i)) _ _ rfl ht
        (hF.low_phi i hi p)).2 hres
    · intro j _; rw [e4, hF.psi_phi i hi p hp]
  refine ⟨hin, ?_⟩
  have h : InFam F (pt (F.key i) (F.phi i p)) := ⟨i, hi, hin⟩
  have hfind : Nat.find h = i := by
    obtain ⟨h5, hpc⟩ := Nat.find_spec h
    exact hF.dist _ h5 _ hi (hpc.2.2.1.symm.trans hcd)
  unfold famMove
  rw [dif_pos h, hfind, e4, hF.psi_phi i hi p hp]

theorem pt_of_piece (hF : F.Good) {i : ℕ} (hi : i < 7) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (h : InPiece F i l) :
    l = pt (F.key i) (F.phi i (F.psi i (tq l))) := by
  obtain ⟨hd, hres, hk, hrt⟩ := h
  obtain ⟨h0, ha, hb⟩ := rep hd (armOf_supp l) (legOf_supp l) hres
  rw [hk] at h0 ha hb
  have heq : F.phi i (F.psi i (tq l)) = tq l := by
    funext j
    by_cases hj : j < durf l
    · exact hrt j hj
    · have h1 := hF.supp_phi i hi (F.psi i (tq l)) j (by unfold Fam.dd; omega)
      rw [h1]; unfold tq
      rw [armOf_supp l j (by omega), legOf_supp l j (by omega)]
  rw [heq]
  conv_lhs => rw [← dlist_data hs hpos]
  unfold pt
  rw [h0]
  congr 1

theorem famMove_iter (hF : F.Good) {i : ℕ} (hi : i < 7) {p : ℕ → ℕ} (hp : Supp F.np p) :
    ∀ k, (famMove F)^[k] (pt (F.key i) (F.phi i p)) =
      pt (F.key ((i + k) % 7)) (F.phi ((i + k) % 7) p)
  | 0 => by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]; rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', famMove_iter hF hi hp k,
      (piece_pt hF (Nat.mod_lt _ (by norm_num)) hp).2,
      show ((i + k) % 7 + 1) % 7 = (i + (k + 1)) % 7 by omega]

theorem famMove_valid (hF : F.Good) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (famMove F l).Sorted (· ≥ ·) ∧ (∀ x ∈ famMove F l, 0 < x) ∧ (famMove F l).sum = l.sum := by
  by_cases h : InFam F l
  · obtain ⟨i, hi, hpc⟩ := h
    have e := pt_of_piece hF hi hs hpos hpc
    have hp := hF.supp_psi i hi (tq l)
    rw [e, (piece_pt hF hi hp).2]
    refine ⟨dlist_sorted _ _ _, fun _ hm => dlist_pos hm, ?_⟩
    have s1 := sum_pt (F.key ((i + 1) % 7)) (F.phi ((i + 1) % 7) (F.psi i (tq l)))
    have s2 := sum_pt (F.key i) (F.phi i (F.psi i (tq l)))
    have z1 := hF.size ((i + 1) % 7) (Nat.mod_lt _ (by norm_num)) (F.psi i (tq l)) hp
    have z2 := hF.size i hi (F.psi i (tq l)) hp
    unfold Fam.size Fam.dd at z1 z2
    rw [s1, s2]; omega
  · unfold famMove; rw [dif_neg h]; exact ⟨hs, hpos, rfl⟩

theorem famMove_of_not {l : List ℕ} (h : ¬ InFam F l) : famMove F l = l := by
  unfold famMove; rw [dif_neg h]

theorem famMove_iterate_self (hF : F.Good) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : (famMove F)^[7] l = l := by
  by_cases h : InFam F l
  · obtain ⟨i, hi, hpc⟩ := h
    have e := pt_of_piece hF hi hs hpos hpc
    have hp := hF.supp_psi i hi (tq l)
    rw [e, famMove_iter hF hi hp 7, show (i + 7) % 7 = i by omega]
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      famMove_of_not h]

theorem inFam_famMove (hF : F.Good) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : InFam F l) : InFam F (famMove F l) := by
  obtain ⟨i, hi, hpc⟩ := h
  have e := pt_of_piece hF hi hs hpos hpc
  have hp := hF.supp_psi i hi (tq l)
  rw [e, (piece_pt hF hi hp).2]
  exact ⟨_, Nat.mod_lt _ (by norm_num), (piece_pt hF (Nat.mod_lt _ (by norm_num)) hp).1⟩

theorem lrank_famMove (hF : F.Good) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : InFam F l) : ((lrank (famMove F l) : ℤ) : ZMod 7) = ((lrank l : ℤ) : ZMod 7) + 1 := by
  obtain ⟨i, hi, hpc⟩ := h
  have e := pt_of_piece hF hi hs hpos hpc
  have hp := hF.supp_psi i hi (tq l)
  rw [e, (piece_pt hF hi hp).2, lrank_pt, lrank_pt]
  have h7 := hF.rank i hi
  set A := RK (F.key ((i + 1) % 7))
  set B := RK (F.key i)
  have key : A = B + 1 + 7 * ((A - B) / 7) := by
    have := Int.emod_add_ediv (A - B) 7; omega
  rw [key]
  push_cast
  have : (7 : ZMod 7) = 0 := rfl
  rw [this]; ring

/-! ### The permutation -/

def famFun (hF : F.Good) (n : ℕ) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (famMove F (sortedParts p))
    (famMove_valid hF (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(famMove_valid hF (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_famFun (hF : F.Good) {n : ℕ} (p : Nat.Partition n) :
    sortedParts (famFun hF n p) = famMove F (sortedParts p) :=
  sortedParts_toPartition (famMove_valid hF (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem famFun_iterate_self (hF : F.Good) {n : ℕ} (p : Nat.Partition n) :
    (famFun hF n)^[7] p = p := by
  have hit : ∀ j, sortedParts ((famFun hF n)^[j] p) = (famMove F)^[j] (sortedParts p) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        sortedParts_famFun, ih]
  apply Nat.Partition.ext
  rw [← coe_sortedParts, hit,
    famMove_iterate_self hF (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

def famPerm (hF : F.Good) (n : ℕ) : Equiv.Perm (Nat.Partition n) where
  toFun := famFun hF n
  invFun := (famFun hF n)^[6]
  left_inv p := (Function.iterate_succ_apply (famFun hF n) 6 p).symm.trans (famFun_iterate_self hF p)
  right_inv p :=
    (Function.iterate_succ_apply' (famFun hF n) 6 p).symm.trans (famFun_iterate_self hF p)

def FamDom (F : Fam) {n : ℕ} (p : Nat.Partition n) : Prop := InFam F (sortedParts p)

instance {n : ℕ} : DecidablePred (FamDom F (n := n)) := fun p =>
  inferInstanceAs (Decidable (InFam F (sortedParts p)))

theorem famPerm_of_not (hF : F.Good) {n : ℕ} {p : Nat.Partition n} (h : ¬ FamDom F p) :
    famPerm hF n p = p := by
  show famFun hF n p = p
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_famFun, famMove_of_not h, coe_sortedParts]

def famRP (hF : F.Good) (n : ℕ) : RankPermM 7 n where
  perm := famPerm hF n
  dom := FamDom F
  decDom := inferInstance
  rank_up := fun p h => by
    show ((rank (famFun hF n p) : ℤ) : ZMod 7) = _
    rw [rank_eq_lrank, rank_eq_lrank, sortedParts_famFun]
    exact lrank_famMove hF (sortedParts_sorted p) (sortedParts_pos p) h
  dom_iff := fun p => by
    constructor
    · intro h
      show InFam F (sortedParts (famFun hF n p))
      rw [sortedParts_famFun]
      exact inFam_famMove hF (sortedParts_sorted p) (sortedParts_pos p) h
    · intro h
      by_contra hp
      rw [famPerm_of_not hF hp] at h
      exact hp h
  fix := fun _ h => famPerm_of_not hF h
  pow := by
    refine Equiv.ext fun p => ?_
    rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
    exact famFun_iterate_self hF p

/-! ### Disjointness -/

theorem not_sd7_of_famDom {n : ℕ} {p : Nat.Partition n} (h : FamDom F p) : ¬ SD7 p := by
  obtain ⟨i, _, hpc⟩ := h
  exact (not_sd7_iff p (dlist_data (sortedParts_sorted p) (sortedParts_pos p)).symm
    (armOf_supp _) (legOf_supp _)).2 hpc.2.1

theorem not_sameDom_of_famDom (hk : ∀ i < 7, F.key i ∉ keys) {n : ℕ} {p : Nat.Partition n}
    (h : FamDom F p) : ¬ SameDom p := by
  obtain ⟨i, hi, hpc⟩ := h
  intro hs
  exact hk i hi (hpc.2.2.1 ▸ hs.2.2)

theorem tq_eq_of_piece (hF : F.Good) {i : ℕ} (hi : i < 7) {l : List ℕ} (h : InPiece F i l) :
    F.phi i (F.psi i (tq l)) = tq l := by
  obtain ⟨hd, hres, hk, hrt⟩ := h
  have h0 := (rep hd (armOf_supp l) (legOf_supp l) hres).1
  rw [hk] at h0
  funext j
  by_cases hj : j < durf l
  · exact hrt j hj
  · have h1 := hF.supp_phi i hi (F.psi i (tq l)) j (by unfold Fam.dd; omega)
    rw [h1]; unfold tq
    rw [armOf_supp l j (by omega), legOf_supp l j (by omega)]

theorem fl_ext {l : List ℕ} {n : ℕ} {p : ℕ → ℕ} (hp : Supp n p) (hn : l.length = n)
    (h : ∀ j < n, l.getD j 0 = p j) : fl l = p := by
  funext j
  by_cases hj : j < n
  · exact h j hj
  · rw [hp j (by omega)]; exact List.getD_eq_default _ _ (by omega)

theorem supp_fl' (l : List ℕ) (n : ℕ) (h : l.length = n) : Supp n (fl l) := h ▸ supp_fl l

theorem famDom_disj {G : Fam} (hF : F.Good) (hG : G.Good)
    (h : ∀ i < 7, ∀ j < 7, F.key i = G.key j → ∀ p q, F.phi i p ≠ G.phi j q)
    {n : ℕ} {p : Nat.Partition n} (hf : FamDom F p) : ¬ FamDom G p := by
  rintro ⟨j, hj, hg⟩
  obtain ⟨i, hi, hpf⟩ := hf
  have hk : F.key i = G.key j := hpf.2.2.1.symm.trans hg.2.2.1
  exact h i hi j hj hk _ _ ((tq_eq_of_piece hF hi hpf).trans (tq_eq_of_piece hG hj hg).symm)

theorem keys_disj {F G : Fam} (hF : F.Good) (hG : G.Good) (h : ∀ i < 7, ∀ j < 7, F.key i ≠ G.key j)
    {n : ℕ} {p : Nat.Partition n} (hf : FamDom F p) : ¬ FamDom G p :=
  famDom_disj hF hG (fun i hi j hj hk => absurd hk (h i hi j hj)) hf

end InertSeven
end OPAC001
