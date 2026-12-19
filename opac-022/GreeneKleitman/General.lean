module

public import GreeneKleitman.Trajectory

@[expose] public section

/-!
# OPAC-021/022: Lu Theorem 2.1 in original generality

This module removes the reindexing built into `GreeneData`: the ground
set is an arbitrary finite type `α`, the poset order is a strict
relation `lt` on `α`, `h : α ≃ Fin (Fintype.card α)` is Lu's bijection
(with `Fin n` in place of `{1, …, n}`), and `C` satisfies Lu's
conditions (1)–(3) of §2.  The quantities `A'gen`, `D'gen` and the
gains `lamGen`, `muGen` are defined directly on `α`, mirroring
`GreeneKleitman.Basic`.  Transporting lists along `h` identifies them
with the `A'`, `D'`, `lam`, `mu` of the reindexed `GreeneData`, so
`lu_theorem_2_1_general` follows from `opac022`.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

open scoped List

/-- Pairwise disjointness of a family of lists is preserved under
mapping by an injective function. -/
private theorem disjoint_map {ι α β : Type*} {f : α → β}
    (hf : Function.Injective f) {S : ι → List α}
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) :
    ∀ i j, i ≠ j → ∀ y, y ∈ (S i).map f → y ∉ (S j).map f := by
  intro i j hij y hy hyj
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  obtain ⟨b, hb, hba⟩ := List.mem_map.mp hyj
  have h : b = a := hf hba
  subst h
  exact hdisj i j hij b ha hb

/-- The data of Lu §2 in original generality: a finite type `α` with
`n = Fintype.card α`, a strict partial order `lt` on `α`, a bijection
`h : α ≃ Fin n`, and a relation `C` satisfying Lu's conditions
(1) `lt x y → h x < h y → C x y`, (2) `C x y → h x < h y`, and
(3) `C` transitive.  No linear-extension assumption on `h`. -/
structure GeneralData (α : Type*) [Fintype α] where
  /-- The strict poset order on `α`. -/
  lt : α → α → Prop
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  /-- Lu's bijection `h`, with `Fin n` for `{1, …, n}`. -/
  h : α ≃ Fin (Fintype.card α)
  /-- Lu's relation `C_P`. -/
  C : α → α → Prop
  /-- Lu's condition (1): `C` contains `P ∩ h`-order. -/
  cond1 : ∀ {x y}, lt x y → h x < h y → C x y
  /-- Lu's condition (2): `C` refines the `h`-order. -/
  cond2 : ∀ {x y}, C x y → h x < h y
  /-- Lu's condition (3): `C` is transitive. -/
  cond3 : ∀ {x y z}, C x y → C y z → C x z

namespace GeneralData

variable {α : Type*} [Fintype α] (G : GeneralData α)

/-- A sequence is *adjacentable* (Lu §2) if consecutive terms are
related by `C`. -/
def AdjacentableGen (S : List α) : Prop :=
  S.IsChain G.C

/-- A sequence is *`h`-ordered* (Lu §2) if consecutive terms increase
in the `h`-order. -/
def HOrderedGen (S : List α) : Prop :=
  S.IsChain fun x y => G.h x < G.h y

/-- `asc S` (Lu §2): `0` if `S` is empty, else one plus the number
of indices `j` with `sⱼ < sⱼ₊₁` in the poset order. -/
noncomputable def ascGen : List α → ℕ
  | [] => 0
  | [_] => 1
  | x :: y :: rest => (if G.lt x y then 1 else 0) + ascGen (y :: rest)

/-- A list is a *descending subsequence* in Lu's sense if no earlier
term is `<` a later term in the poset order. -/
def IsDescGen (T : List α) : Prop :=
  T.Pairwise fun x y => ¬ G.lt x y

/-- `desc S` (Lu §2): the length of the longest subsequence of `S`
in which no earlier term is `<` a later term. -/
noncomputable def descGen (S : List α) : ℕ :=
  (S.sublists.toFinset.filter G.IsDescGen).sup List.length

/-- Two sequences are *semi-overlapping* (Lu §2) if some term of the
second is `C`-related to a term of the first and some term of the
first is `C`-related to a term of the second. -/
def SemiOverlappingGen (S T : List α) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, ∃ c ∈ S, ∃ d ∈ T, G.C b a ∧ G.C c d

/-- `A'_k` (Lu §2) for the general data: the maximum, over `k`
pairwise disjoint adjacentable sequences of distinct elements, of
the sum of their `asc` values. -/
noncomputable def A'gen (k : ℕ) : ℕ :=
  sSup {m | ∃ S : Fin k → List α,
    (∀ i, G.AdjacentableGen (S i) ∧ (S i).Nodup) ∧
    (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
    m = ∑ i, G.ascGen (S i)}

/-- `D'_k` (Lu §2) for the general data: the maximum, over `k`
pairwise disjoint `h`-ordered sequences of distinct elements, no two
semi-overlapping, of the sum of their `desc` values. -/
noncomputable def D'gen (k : ℕ) : ℕ :=
  sSup {m | ∃ S : Fin k → List α,
    (∀ i, G.HOrderedGen (S i) ∧ (S i).Nodup) ∧
    (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
    (∀ i j, i ≠ j → ¬ G.SemiOverlappingGen (S i) (S j)) ∧
    m = ∑ i, G.descGen (S i)}

/-- The gains `λₖ₊₁ = A'_{k+1} - A'_k` of Lu's Theorem 2.1, indexed
from `0`. -/
noncomputable def lamGen (k : ℕ) : ℕ :=
  G.A'gen (k + 1) - G.A'gen k

/-- The gains `μₖ₊₁ = D'_{k+1} - D'_k` of Lu's Theorem 2.1, indexed
from `0`. -/
noncomputable def muGen (k : ℕ) : ℕ :=
  G.D'gen (k + 1) - G.D'gen k

/-- The reindexed data: transport `lt` and `C` along `h⁻¹`, so the
element in position `i` is `h.symm i` and `h` becomes the identity. -/
def reindexed : GreeneData (Fintype.card α) where
  lt i j := G.lt (G.h.symm i) (G.h.symm j)
  lt_irrefl i := G.lt_irrefl _
  lt_trans h₁ h₂ := G.lt_trans h₁ h₂
  C i j := G.C (G.h.symm i) (G.h.symm j)
  C_trans h₁ h₂ := G.cond3 h₁ h₂
  C_lt_index := by
    intro i j hC
    have h := G.cond2 hC
    simpa using h
  lt_C := by
    intro i j hij hlt
    exact G.cond1 hlt (by simpa using hij)

/-! ## Transport of sequences along `h` -/

theorem map_h_map_symm (l : List (Fin (Fintype.card α))) :
    (l.map G.h.symm).map G.h = l := by
  simp [List.map_map]

theorem map_symm_map_h (l : List α) :
    (l.map G.h).map G.h.symm = l := by
  simp [List.map_map]

theorem adjacentableGen_map_h (S : List α) :
    G.AdjacentableGen S ↔ G.reindexed.Adjacentable (S.map G.h) := by
  show S.IsChain G.C ↔ (S.map G.h).IsChain G.reindexed.C
  exact ⟨fun hS => List.isChain_map_of_isChain G.h
      (fun x y hxy => by simpa [reindexed] using hxy) hS,
    fun hS => List.isChain_of_isChain_map G.h
      (fun x y hxy => by simpa [reindexed] using hxy) hS⟩

theorem hOrderedGen_map_h (S : List α) :
    G.HOrderedGen S ↔ G.reindexed.HOrdered (S.map G.h) := by
  show S.IsChain (fun x y => G.h x < G.h y) ↔ (S.map G.h).IsChain (· < ·)
  exact ⟨fun hS => List.isChain_map_of_isChain G.h
      (fun x y hxy => hxy) hS,
    fun hS => List.isChain_of_isChain_map G.h
      (fun x y hxy => hxy) hS⟩

theorem isDescGen_map_h (S : List α) :
    G.IsDescGen S ↔ G.reindexed.IsDesc (S.map G.h) := by
  show S.Pairwise (fun x y => ¬ G.lt x y) ↔
    (S.map G.h).Pairwise (fun i j => ¬ G.reindexed.lt i j)
  rw [List.pairwise_map]
  exact ⟨fun hS => hS.imp fun hxy => by simpa [reindexed] using hxy,
    fun hS => hS.imp fun hxy => by simpa [reindexed] using hxy⟩

theorem ascGen_map_h (S : List α) :
    G.ascGen S = G.reindexed.asc (S.map G.h) := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    cases S with
    | nil => rfl
    | cons y rest =>
      simp only [List.map_cons]
      rw [ascGen, GreeneData.asc, ih]
      simp [reindexed]

theorem descGen_map_h (S : List α) :
    G.descGen S = G.reindexed.desc (S.map G.h) := by
  apply le_antisymm
  · unfold descGen
    apply Finset.sup_le
    intro T hT
    simp only [Finset.mem_filter, List.mem_toFinset,
      List.mem_sublists] at hT
    have hlen : T.length = (T.map G.h).length := by simp
    rw [hlen]
    exact G.reindexed.le_desc (hT.1.map G.h)
      ((G.isDescGen_map_h T).mp hT.2)
  · unfold GreeneData.desc
    apply Finset.sup_le
    intro U hU
    simp only [Finset.mem_filter, List.mem_toFinset,
      List.mem_sublists] at hU
    have hsub : (U.map G.h.symm) <+ S := by
      have h := hU.1.map G.h.symm
      rwa [G.map_symm_map_h] at h
    have hdesc : G.IsDescGen (U.map G.h.symm) := by
      apply (G.isDescGen_map_h _).mpr
      rw [G.map_h_map_symm]
      exact hU.2
    have hlen : U.length = (U.map G.h.symm).length := by simp
    rw [hlen]
    unfold descGen
    apply Finset.le_sup
    simp only [Finset.mem_filter, List.mem_toFinset,
      List.mem_sublists]
    exact ⟨hsub, hdesc⟩

theorem semiOverlappingGen_map_h (S T : List α) :
    G.SemiOverlappingGen S T ↔
      G.reindexed.SemiOverlapping (S.map G.h) (T.map G.h) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, h₁, h₂⟩
    exact ⟨G.h a, List.mem_map_of_mem ha,
      G.h b, List.mem_map_of_mem hb,
      G.h c, List.mem_map_of_mem hc,
      G.h d, List.mem_map_of_mem hd,
      by simpa [reindexed] using h₁,
      by simpa [reindexed] using h₂⟩
  · rintro ⟨i, hi, j, hj, p, hp, q, hq, h₁, h₂⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    exact ⟨a, ha, b, hb, c, hc, d, hd,
      by simpa [reindexed] using h₁,
      by simpa [reindexed] using h₂⟩

/-! ## `A'gen` and `D'gen` agree with the reindexed `A'` and `D'` -/

theorem A'gen_eq_reindexed (k : ℕ) :
    G.A'gen k = G.reindexed.A' k := by
  unfold A'gen GreeneData.A'
  congr 1
  ext m
  constructor
  · rintro ⟨S, hS, hdisj, rfl⟩
    refine ⟨fun i => (S i).map G.h, fun i => ⟨?_, ?_⟩,
      disjoint_map G.h.injective hdisj, ?_⟩
    · exact (G.adjacentableGen_map_h (S i)).mp (hS i).1
    · exact (List.nodup_map_iff G.h.injective).mpr (hS i).2
    · exact Finset.sum_congr rfl fun i _ => G.ascGen_map_h (S i)
  · rintro ⟨T, hT, hdisj, rfl⟩
    refine ⟨fun i => (T i).map G.h.symm, fun i => ⟨?_, ?_⟩,
      disjoint_map G.h.symm.injective hdisj, ?_⟩
    · apply (G.adjacentableGen_map_h _).mpr
      rw [G.map_h_map_symm]
      exact (hT i).1
    · exact (List.nodup_map_iff G.h.symm.injective).mpr (hT i).2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [G.ascGen_map_h, G.map_h_map_symm]

theorem D'gen_eq_reindexed (k : ℕ) :
    G.D'gen k = G.reindexed.D' k := by
  unfold D'gen GreeneData.D'
  congr 1
  ext m
  constructor
  · rintro ⟨S, hS, hdisj, hsemi, rfl⟩
    refine ⟨fun i => (S i).map G.h, fun i => ⟨?_, ?_⟩,
      disjoint_map G.h.injective hdisj, ?_, ?_⟩
    · exact (G.hOrderedGen_map_h (S i)).mp (hS i).1
    · exact (List.nodup_map_iff G.h.injective).mpr (hS i).2
    · intro i j hij hsemi'
      exact hsemi i j hij
        ((G.semiOverlappingGen_map_h (S i) (S j)).mpr hsemi')
    · exact Finset.sum_congr rfl fun i _ => G.descGen_map_h (S i)
  · rintro ⟨T, hT, hdisj, hsemi, rfl⟩
    refine ⟨fun i => (T i).map G.h.symm, fun i => ⟨?_, ?_⟩,
      disjoint_map G.h.symm.injective hdisj, ?_, ?_⟩
    · apply (G.hOrderedGen_map_h _).mpr
      rw [G.map_h_map_symm]
      exact (hT i).1
    · exact (List.nodup_map_iff G.h.symm.injective).mpr (hT i).2
    · intro i j hij hsemi'
      apply hsemi i j hij
      have h := (G.semiOverlappingGen_map_h
        ((T i).map G.h.symm) ((T j).map G.h.symm)).mp hsemi'
      rwa [G.map_h_map_symm, G.map_h_map_symm] at h
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [G.descGen_map_h, G.map_h_map_symm]

end GeneralData

/-- **Lu's Theorem 2.1 in original generality** (OPAC-022): for a
finite type `α` with `n = Fintype.card α`, a strict partial order
`lt`, a bijection `h : α ≃ Fin n` (not assumed a linear extension),
and a relation `C` satisfying Lu's conditions (1)–(3), the gains
`lamGen i = A'gen (i+1) - A'gen i` and
`muGen i = D'gen (i+1) - D'gen i` are antitone, sum to `n`, vanish
from index `n` on, and are conjugate:
`muGen q = #{i < n | q < lamGen i}`. -/
theorem lu_theorem_2_1_general {α : Type*} [Fintype α]
    (G : GeneralData α) :
    Antitone G.lamGen ∧ Antitone G.muGen ∧
      (∑ i ∈ Finset.range (Fintype.card α), G.lamGen i =
        Fintype.card α) ∧
      (∑ i ∈ Finset.range (Fintype.card α), G.muGen i =
        Fintype.card α) ∧
      (∀ i ≥ Fintype.card α, G.lamGen i = 0 ∧ G.muGen i = 0) ∧
      (∀ q, G.muGen q =
        ((Finset.range (Fintype.card α)).filter
          fun i => q < G.lamGen i).card) := by
  have hlam : G.lamGen = G.reindexed.lam := by
    funext k
    show G.A'gen (k + 1) - G.A'gen k =
      G.reindexed.A' (k + 1) - G.reindexed.A' k
    rw [G.A'gen_eq_reindexed, G.A'gen_eq_reindexed]
  have hmu : G.muGen = G.reindexed.mu := by
    funext k
    show G.D'gen (k + 1) - G.D'gen k =
      G.reindexed.D' (k + 1) - G.reindexed.D' k
    rw [G.D'gen_eq_reindexed, G.D'gen_eq_reindexed]
  rw [hlam, hmu]
  exact opac022 G.reindexed

end GreeneKleitman
