module

public import GreeneKleitman.Prelim
public import GreeneKleitman.Flow

@[expose] public section

/-!
# OPAC-021/022: bridges `A' = A'flow` and `D' = D'label`

This module proves the two bridge identifications of the proof design
(§5.2, §5.9):

* `A'_eq_A'flow : D.A' k = A'flow D k`.  A family of adjacentable
  sequences encodes as a flow whose links are the adjacent pairs of the
  sequences, whose covered vertices are the union of the sequences,
  whose starts are the heads (covered vertices with no predecessor
  link) and whose ends are the covered vertices with no successor
  link; its value is the number of nonempty sequences and
  `-cost = value + #{≺-links} = ∑ asc`.  Conversely a flow decomposes
  into paths from its starts following successor links (indices strictly
  increase along links, so fuel `n` suffices); the paths partition the
  covered vertices, their adjacent pairs are exactly the links, and
  `∑ asc = #starts + #{≺-links} = -cost`.  Padding with empty
  sequences is avoided by monotonicity of `A'`: a flow of value
  `v ≤ k` gives `v` sequences, hence `-cost ≤ A' v ≤ A' k`.
* `D'_eq_D'label : D.D' p = D'label D p`, where `D'label` is the
  labelling formulation: the maximum number of labelled elements for a
  labelling `ℓ : Fin n → Option (Fin p)` whose fibres contain no
  `a < b` with `D.lt a b` and are pairwise non-semi-overlapping
  (stated directly on `ℓ`).  Labelling → sequences takes the fibres
  sorted by index (`desc = fibre card`); sequences → labelling labels
  the elements of optimal descending sublists of an optimal `D'`
  family.

Interface used from `Prelim`: attainment (`exists_optimal_A'`,
`exists_optimal_D'`, `exists_optimal_desc_sublist`), `le_A'`, `le_D'`,
`A'_mono`, `asc_eq_one_add_countP`, `desc_eq_length_iff`,
`Adjacentable.pairwise`, `HOrdered.pairwise`, `HOrdered.nodup`.
Interface used from `Flow`: `FlowOK` structure lemmas
(`top_count`/`bot_count` consequences: `covered_iff`,
`covered_iff_end_or_succ`, `link_in_unique`, `link_out_unique`,
`start_eq_false_of_link`, `covered_of_link_left`, `C_of_link`),
`FlowOK.costF_eq`, `A'flow_attained`, `le_A'flow`.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

open scoped List

variable {n : ℕ} {D : GreeneData n}

/-! ## Adjacent pairs in a list -/

/-- `AdjPair l i j`: `i` is immediately followed by `j` in `l`. -/
private def AdjPair {α : Type*} (l : List α) (i j : α) : Prop :=
  ∃ pre post, l = pre ++ i :: j :: post

private theorem adjPair_mem_left {α : Type*} {l : List α} {i j : α}
    (h : AdjPair l i j) : i ∈ l := by
  obtain ⟨pre, post, rfl⟩ := h
  simp

private theorem adjPair_mem_right {α : Type*} {l : List α} {i j : α}
    (h : AdjPair l i j) : j ∈ l := by
  obtain ⟨pre, post, rfl⟩ := h
  simp

private theorem adjPair_nil {α : Type*} {i j : α} : ¬ AdjPair ([] : List α) i j := by
  rintro ⟨pre, post, h⟩
  have := congrArg List.length h
  simp at this

private theorem adjPair_singleton {α : Type*} {a i j : α} :
    ¬ AdjPair [a] i j := by
  rintro ⟨pre, post, h⟩
  have := congrArg List.length h
  simp at this
  omega

/-- Case analysis for an adjacent pair in a cons list: either it is the
head pair, or it lies in the tail. -/
private theorem adjPair_cons_cases {α : Type*} {a i j : α} {rest : List α}
    (h : AdjPair (a :: rest) i j) :
    (i = a ∧ ∃ post, rest = j :: post) ∨ AdjPair rest i j := by
  obtain ⟨pre, post, hpre⟩ := h
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hpre
    exact Or.inl ⟨hpre.1.symm, post, hpre.2⟩
  | cons b pre =>
    simp only [List.cons_append, List.cons.injEq] at hpre
    exact Or.inr ⟨pre, post, hpre.2⟩

private theorem adjPair_cons_of_adjPair {α : Type*} {a i j : α} {rest : List α}
    (h : AdjPair rest i j) : AdjPair (a :: rest) i j := by
  obtain ⟨pre, post, rfl⟩ := h
  exact ⟨a :: pre, post, rfl⟩

/-- Adjacent pairs are exactly the members of `l.zip l.tail`. -/
private theorem adjPair_iff_mem_zip {α : Type*} (l : List α) (i j : α) :
    AdjPair l i j ↔ (i, j) ∈ l.zip l.tail := by
  induction l with
  | nil => simp [adjPair_nil]
  | cons a l ih =>
    cases l with
    | nil => simp [adjPair_singleton]
    | cons b rest =>
      have hzip : ((a :: b :: rest).zip (a :: b :: rest).tail)
          = (a, b) :: ((b :: rest).zip (b :: rest).tail) := rfl
      rw [hzip, List.mem_cons, Prod.mk.injEq, ← ih]
      constructor
      · intro h
        rcases adjPair_cons_cases h with ⟨rfl, post, hpost⟩ | h
        · simp only [List.cons.injEq] at hpost
          exact Or.inl ⟨rfl, hpost.1.symm⟩
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | h)
        · exact ⟨[], rest, rfl⟩
        · exact adjPair_cons_of_adjPair h

/-- Membership in a zip gives membership in both components. -/
private theorem mem_of_mem_zip {α : Type*} {l₁ l₂ : List α} {a b : α}
    (h : (a, b) ∈ l₁.zip l₂) : a ∈ l₁ ∧ b ∈ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp at h
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- The zip of a nodup list with its tail is nodup (first components are
distinct). -/
private theorem nodup_zip_tail {α : Type*} {l : List α} (hl : l.Nodup) :
    (l.zip l.tail).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b rest =>
      have hzip : ((a :: b :: rest).zip (a :: b :: rest).tail)
          = (a, b) :: ((b :: rest).zip (b :: rest).tail) := rfl
      rw [hzip, List.nodup_cons]
      constructor
      · intro hmem
        have ha : a ∈ b :: rest := (mem_of_mem_zip hmem).1
        rw [List.nodup_cons] at hl
        exact hl.1 ha
      · exact ih (List.Nodup.of_cons hl)

/-- Counting adjacent pairs satisfying a predicate, as a finset card. -/
private theorem countP_zip_eq_card {l : List (Fin n)}
    (hl : l.Nodup) (P : Fin n → Fin n → Prop) :
    (l.zip l.tail).countP (fun p => P p.1 p.2)
      = ((l.zip l.tail).toFinset.filter (fun p => P p.1 p.2)).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_zip_tail hl).filter _),
    List.toFinset_filter]
  congr 1

/-- An adjacent pair in a pairwise-`R` list satisfies `R`. -/
private theorem adjPair_rel_of_pairwise {α : Type*} {R : α → α → Prop}
    {l : List α} {i j : α} (hl : l.Pairwise R) (h : AdjPair l i j) :
    R i j := by
  induction l with
  | nil => exact absurd h adjPair_nil
  | cons a l ih =>
    rcases adjPair_cons_cases h with ⟨rfl, post, rfl⟩ | h
    · rw [List.pairwise_cons] at hl
      exact hl.1 j (List.mem_cons_self)
    · exact ih (List.Pairwise.of_cons hl) h

/-- If every adjacent pair satisfies `R`, the list is a chain for `R`. -/
private theorem isChain_of_adjPair {α : Type*} {R : α → α → Prop}
    {l : List α} (h : ∀ i j, AdjPair l i j → R i j) : l.IsChain R := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    cases l with
    | nil => exact List.IsChain.singleton a
    | cons b rest =>
      apply List.IsChain.cons_cons (h a b ⟨[], rest, rfl⟩)
      apply ih
      intro i j hij
      exact h i j (adjPair_cons_of_adjPair hij)

/-- In a nodup list, an element has at most one predecessor. -/
private theorem adjPair_pred_unique {α : Type*} {l : List α} (hl : l.Nodup)
    {i i' j : α} (h : AdjPair l i j) (h' : AdjPair l i' j) : i = i' := by
  induction l with
  | nil => exact absurd h adjPair_nil
  | cons a l ih =>
    rcases adjPair_cons_cases h with ⟨hi, post, hrest⟩ | h
    · rcases adjPair_cons_cases h' with ⟨hi', -⟩ | h'
      · rw [hi, hi']
      · -- `j` occurs in the tail `j :: post` as head and also as the
        -- second element of an adjacent pair in the tail.
        subst hrest
        have hj : j ∈ post := by
          have := (mem_of_mem_zip ((adjPair_iff_mem_zip _ _ _).mp h')).2
          simpa using this
        have hnodup : (j :: post).Nodup := (List.nodup_cons.mp hl).2
        exact absurd hj (List.nodup_cons.mp hnodup).1
    · rcases adjPair_cons_cases h' with ⟨hi', post, hrest⟩ | h'
      · subst hrest
        have hj : j ∈ post := by
          have := (mem_of_mem_zip ((adjPair_iff_mem_zip _ _ _).mp h)).2
          simpa using this
        have hnodup : (j :: post).Nodup := (List.nodup_cons.mp hl).2
        exact absurd hj (List.nodup_cons.mp hnodup).1
      · exact ih (List.Nodup.of_cons hl) h h'

/-- In a nodup list, an element has at most one successor. -/
private theorem adjPair_succ_unique {α : Type*} {l : List α} (hl : l.Nodup)
    {i j j' : α} (h : AdjPair l i j) (h' : AdjPair l i j') : j = j' := by
  induction l with
  | nil => exact absurd h adjPair_nil
  | cons a l ih =>
    rcases adjPair_cons_cases h with ⟨hi, post, hrest⟩ | ht
    · rcases adjPair_cons_cases h' with ⟨-, post', hrest'⟩ | ht'
      · rw [hrest] at hrest'
        exact (List.cons.inj hrest').1
      · subst hrest
        subst hi
        exact absurd (adjPair_mem_left ht') (List.nodup_cons.mp hl).1
    · rcases adjPair_cons_cases h' with ⟨hi, post, hrest⟩ | ht'
      · subst hrest
        subst hi
        exact absurd (adjPair_mem_left ht) (List.nodup_cons.mp hl).1
      · exact ih (List.Nodup.of_cons hl) ht ht'

/-- The head of a nodup list has no predecessor. -/
private theorem adjPair_head_absurd {α : Type*} {a i : α} {rest : List α}
    (hl : (a :: rest).Nodup) (h : AdjPair (a :: rest) i a) : False := by
  rcases adjPair_cons_cases h with ⟨rfl, post, hpost⟩ | h
  · rw [List.nodup_cons] at hl
    apply hl.1
    rw [hpost]
    exact List.mem_cons_self
  · rw [List.nodup_cons] at hl
    exact hl.1 (adjPair_mem_right h)

/-- Every element of a list is either the head or has a predecessor. -/
private theorem eq_head_or_exists_adjPair_pred {α : Type*} {l : List α}
    {i : α} (hi : i ∈ l) :
    (∃ rest, l = i :: rest) ∨ ∃ p, AdjPair l p i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases hai : i = a
    · subst hai
      exact Or.inl ⟨l, rfl⟩
    · have hi' : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h hai
        · exact h
      rcases ih hi' with ⟨rest, rfl⟩ | ⟨p, hp⟩
      · exact Or.inr ⟨a, [], rest, rfl⟩
      · exact Or.inr ⟨p, adjPair_cons_of_adjPair hp⟩

/-! ## Sequences → flow -/

/-- Adjacent pair in some sequence of the family `S`. -/
private def SeqAdj {k : ℕ} (S : Fin k → List (Fin n)) (i j : Fin n) : Prop :=
  ∃ t, AdjPair (S t) i j

/-- Covered by some sequence of the family `S`. -/
private def SeqCovered {k : ℕ} (S : Fin k → List (Fin n)) (i : Fin n) : Prop :=
  ∃ t, i ∈ S t

/-- The flow encoding a family of sequences: links are adjacent pairs,
covered vertices are the union, starts are covered vertices with no
predecessor link (the heads), ends are covered vertices with no
successor link (the last elements). -/
private noncomputable def seqFlow {k : ℕ} (S : Fin k → List (Fin n)) :
    Vertex n → Vertex n → Bool
  | .src, .top i => decide (SeqCovered S i ∧ ¬ ∃ p, SeqAdj S p i)
  | .top i, .bot j => decide (i = j ∧ SeqCovered S i)
  | .bot i, .snk => decide (SeqCovered S i ∧ ¬ ∃ j, SeqAdj S i j)
  | .bot i, .top j => decide (SeqAdj S i j)
  | _, _ => false

private theorem seqFlow_src_top {k : ℕ} (S : Fin k → List (Fin n)) (i : Fin n) :
    seqFlow S .src (.top i)
      = decide (SeqCovered S i ∧ ¬ ∃ p, SeqAdj S p i) := rfl

private theorem seqFlow_top_bot {k : ℕ} (S : Fin k → List (Fin n))
    (i j : Fin n) :
    seqFlow S (.top i) (.bot j) = decide (i = j ∧ SeqCovered S i) := rfl

private theorem seqFlow_bot_snk {k : ℕ} (S : Fin k → List (Fin n)) (i : Fin n) :
    seqFlow S (.bot i) .snk
      = decide (SeqCovered S i ∧ ¬ ∃ j, SeqAdj S i j) := rfl

private theorem seqFlow_bot_top {k : ℕ} (S : Fin k → List (Fin n))
    (i j : Fin n) :
    seqFlow S (.bot i) (.top j) = decide (SeqAdj S i j) := rfl

section SeqFamily

variable {k : ℕ} {S : Fin k → List (Fin n)}
  (hS : ∀ t, D.Adjacentable (S t) ∧ (S t).Nodup)
  (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j)

include hdisj in
private theorem seq_index_unique {t t' : Fin k} {i : Fin n}
    (hi : i ∈ S t) (hi' : i ∈ S t') : t = t' := by
  by_contra hne
  exact hdisj t t' hne i hi hi'

include hS hdisj in
private theorem seqAdj_pred_unique {i i' j : Fin n}
    (h : SeqAdj S i j) (h' : SeqAdj S i' j) : i = i' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  have htt : t = t' :=
    seq_index_unique hdisj (adjPair_mem_right ht) (adjPair_mem_right ht')
  subst htt
  exact adjPair_pred_unique (hS t).2 ht ht'

include hS hdisj in
private theorem seqAdj_succ_unique {i j j' : Fin n}
    (h : SeqAdj S i j) (h' : SeqAdj S i j') : j = j' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  have htt : t = t' :=
    seq_index_unique hdisj (adjPair_mem_left ht) (adjPair_mem_left ht')
  subst htt
  exact adjPair_succ_unique (hS t).2 ht ht'

include hS in
private theorem seqAdj_C {i j : Fin n} (h : SeqAdj S i j) : D.C i j := by
  obtain ⟨t, ht⟩ := h
  exact adjPair_rel_of_pairwise ((hS t).1.pairwise) ht

private theorem seqAdj_covered_left {i j : Fin n} (h : SeqAdj S i j) :
    SeqCovered S i := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, adjPair_mem_left ht⟩

private theorem seqAdj_covered_right {i j : Fin n} (h : SeqAdj S i j) :
    SeqCovered S j := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, adjPair_mem_right ht⟩

include hS hdisj in
/-- The flow encoding a family of adjacentable disjoint sequences
satisfies I0.  Conservation at `top i`/`bot i` is the statement that a
covered vertex has exactly one of {start, predecessor link} and
exactly one of {end, successor link}, by uniqueness of predecessor /
successor in a disjoint family of nodup lists. -/
private theorem seqFlow_flowOK : FlowOK D (seqFlow S) where
  offEdge := by
    intro u w hne
    cases u with
    | src =>
      cases w with
      | src => rfl
      | top i => exact absurd (edge_src_top i) hne
      | bot i => rfl
      | snk => rfl
    | top i =>
      cases w with
      | src => rfl
      | top j => rfl
      | bot j =>
        by_cases hij : i = j
        · subst hij
          exact absurd (by simp [edge]) hne
        · change decide (i = j ∧ SeqCovered S i) = false
          simp [hij]
      | snk => rfl
    | bot i =>
      cases w with
      | src => rfl
      | top j =>
        have hno : ¬ SeqAdj S i j :=
          fun h => hne (edge_bot_top_iff.mpr (seqAdj_C hS h))
        change decide (SeqAdj S i j) = false
        simp [hno]
      | bot j => rfl
      | snk => exact absurd (edge_bot_snk i) hne
    | snk => cases w <;> rfl
  consTop := by
    intro i
    have key : (if SeqCovered S i ∧ ¬ ∃ p, SeqAdj S p i then 1 else 0)
        + (∑ j, if SeqAdj S j i then 1 else 0)
        = if SeqCovered S i then 1 else 0 := by
      by_cases hcov : SeqCovered S i
      · rw [ite_eq_left hcov]
        by_cases hpred : ∃ p, SeqAdj S p i
        · obtain ⟨p, hp⟩ := hpred
          rw [ite_eq_right (fun h => h.2 ⟨p, hp⟩)]
          have hsum : (∑ j, if SeqAdj S j i then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single p
              (fun j _ hjp => ite_eq_right
                (fun h => hjp (seqAdj_pred_unique hS hdisj h hp)))
              (fun h => absurd (Finset.mem_univ p) h), ite_eq_left hp]
          omega
        · rw [ite_eq_left ⟨hcov, hpred⟩,
            Finset.sum_eq_zero (fun j _ => ite_eq_right
              (fun h => hpred ⟨j, h⟩))]
          omega
      · rw [ite_eq_right hcov, ite_eq_right (fun h => hcov h.1),
          Finset.sum_eq_zero (fun j _ => ite_eq_right
            (fun h => hcov (seqAdj_covered_right h)))]
        omega
    have hL : (∑ u, if seqFlow S u (.top i) then 1 else 0)
        = (if SeqCovered S i ∧ ¬ ∃ p, SeqAdj S p i then 1 else 0)
          + (∑ j, if SeqAdj S j i then 1 else 0) := by
      rw [Vertex.sum_vertex]
      simp only [seqFlow_src_top, seqFlow_bot_top, decide_eq_true_eq]
      have h1 : ∀ j, seqFlow S (.top j) (.top i) = false := fun j => rfl
      have h2 : seqFlow S .snk (.top i) = false := rfl
      simp only [h1, h2, Bool.false_eq_true, ite_false, Finset.sum_const_zero,
        add_zero]
    have hR : (∑ w, if seqFlow S (.top i) w then 1 else 0)
        = if SeqCovered S i then 1 else 0 := by
      rw [Vertex.sum_vertex]
      have h1 : seqFlow S (.top i) .src = false := rfl
      have h2 : ∀ j, seqFlow S (.top i) (.top j) = false := fun j => rfl
      have h3 : seqFlow S (.top i) .snk = false := rfl
      simp only [h1, h2, h3, seqFlow_top_bot, decide_eq_true_eq,
        Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero,
        zero_add]
      by_cases hcov : SeqCovered S i
      · rw [ite_eq_left hcov, Finset.sum_eq_single i
          (fun j _ hji => ite_eq_right (fun h => hji h.1.symm))
          (fun h => absurd (Finset.mem_univ i) h), ite_eq_left ⟨rfl, hcov⟩]
      · rw [ite_eq_right hcov, Finset.sum_eq_zero
          (fun j _ => ite_eq_right (fun h => hcov h.2))]
    rw [hL, hR]
    exact key
  consBot := by
    intro i
    have key : (if SeqCovered S i then 1 else 0)
        = (∑ j, if SeqAdj S i j then 1 else 0)
          + (if SeqCovered S i ∧ ¬ ∃ j, SeqAdj S i j then 1 else 0) := by
      by_cases hcov : SeqCovered S i
      · rw [ite_eq_left hcov]
        by_cases hsucc : ∃ j, SeqAdj S i j
        · obtain ⟨j, hj⟩ := hsucc
          rw [ite_eq_right (fun h => h.2 ⟨j, hj⟩)]
          have hsum : (∑ j', if SeqAdj S i j' then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single j
              (fun j' _ hj' => ite_eq_right
                (fun h => hj' (seqAdj_succ_unique hS hdisj h hj)))
              (fun h => absurd (Finset.mem_univ j) h), ite_eq_left hj]
          omega
        · rw [ite_eq_left ⟨hcov, hsucc⟩,
            Finset.sum_eq_zero (fun j _ => ite_eq_right
              (fun h => hsucc ⟨j, h⟩))]
      · rw [ite_eq_right hcov, ite_eq_right (fun h => hcov h.1),
          Finset.sum_eq_zero (fun j _ => ite_eq_right
            (fun h => hcov (seqAdj_covered_left h)))]
    have hL : (∑ u, if seqFlow S u (.bot i) then 1 else 0)
        = if SeqCovered S i then 1 else 0 := by
      rw [Vertex.sum_vertex]
      have h1 : seqFlow S .src (.bot i) = false := rfl
      have h2 : ∀ j, seqFlow S (.bot j) (.bot i) = false := fun j => rfl
      have h3 : seqFlow S .snk (.bot i) = false := rfl
      simp only [h1, h2, h3, seqFlow_top_bot, decide_eq_true_eq,
        Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero,
        zero_add]
      by_cases hcov : SeqCovered S i
      · rw [ite_eq_left hcov, Finset.sum_eq_single i
          (fun j _ hji => ite_eq_right (fun h => hji h.1))
          (fun h => absurd (Finset.mem_univ i) h), ite_eq_left ⟨rfl, hcov⟩]
      · rw [ite_eq_right hcov, Finset.sum_eq_zero
          (fun j _ => ite_eq_right (by rintro ⟨rfl, hcov'⟩; exact hcov hcov'))]
    have hR : (∑ w, if seqFlow S (.bot i) w then 1 else 0)
        = (∑ j, if SeqAdj S i j then 1 else 0)
          + (if SeqCovered S i ∧ ¬ ∃ j, SeqAdj S i j then 1 else 0) := by
      rw [Vertex.sum_vertex]
      have h1 : seqFlow S (.bot i) .src = false := rfl
      have h2 : ∀ j, seqFlow S (.bot i) (.bot j) = false := fun j => rfl
      simp only [h1, h2, seqFlow_bot_top, seqFlow_bot_snk, decide_eq_true_eq,
        Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero,
        zero_add]
    rw [hL, hR]
    exact key

/-- Index of the (unique) sequence containing `i`, as a natural number
(`0` if uncovered; only used on covered vertices). -/
private noncomputable def seqIndex (S : Fin k → List (Fin n)) (i : Fin n) : ℕ :=
  if h : ∃ t, i ∈ S t then (Classical.choose h).val else 0

include hdisj in
private theorem seqIndex_eq {t : Fin k} {i : Fin n} (hi : i ∈ S t) :
    seqIndex S i = t.val := by
  unfold seqIndex
  rw [dite_eq_left ⟨t, hi⟩]
  have hmem : i ∈ S (Classical.choose (⟨t, hi⟩ : ∃ t, i ∈ S t)) :=
    Classical.choose_spec (⟨t, hi⟩ : ∃ t, i ∈ S t)
  have : Classical.choose (⟨t, hi⟩ : ∃ t, i ∈ S t) = t :=
    seq_index_unique hdisj hmem hi
  rw [this]

include hS hdisj in
/-- The value of the encoded flow is the number of nonempty sequences. -/
private theorem value_seqFlow :
    value (seqFlow S) = ∑ t, if S t ≠ [] then 1 else 0 := by
  have hfilter : (Finset.univ.filter fun i => start (seqFlow S) i)
      = Finset.univ.filter
          (fun i => SeqCovered S i ∧ ¬ ∃ p, SeqAdj S p i) := by
    ext i
    simp [start, seqFlow_src_top]
  have hfibre : ∀ m ∈ Finset.range k,
      (Finset.filter (fun i => seqIndex S i = m)
        (Finset.univ.filter
          (fun i => SeqCovered S i ∧ ¬ ∃ p, SeqAdj S p i))).card
      = if h : m < k then (if S ⟨m, h⟩ ≠ [] then 1 else 0) else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [dite_eq_left hm]
    set t0 : Fin k := ⟨m, hm⟩ with ht0
    by_cases hne : S t0 = []
    · rw [ite_eq_right (by simp [hne])]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨⟨⟨t, hit⟩, -⟩, hidx⟩ := hi
      have ht : t = t0 := by
        apply Fin.ext
        rw [← seqIndex_eq hdisj hit, hidx]
      subst ht
      rw [hne] at hit
      simp at hit
    · obtain ⟨a, rest, ha⟩ := List.exists_cons_of_ne_nil hne
      rw [ite_eq_left hne]
      have hfibre_eq : Finset.filter (fun i => seqIndex S i = m)
            (Finset.univ.filter
              (fun i => SeqCovered S i ∧ ¬ ∃ p, SeqAdj S p i))
          = {a} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨t, hit⟩, hnopred⟩, hidx⟩
          have ht : t = t0 := by
            apply Fin.ext
            rw [← seqIndex_eq hdisj hit, hidx]
          subst ht
          rw [ha] at hit
          by_contra hia
          rcases eq_head_or_exists_adjPair_pred hit with ⟨rest', hrest'⟩ |
            ⟨p, hp⟩
          · exact hia (List.cons.inj hrest').1.symm
          · exact hnopred ⟨p, t0, ha ▸ hp⟩
        · intro hia
          subst hia
          constructor
          · constructor
            · exact ⟨t0, ha.symm ▸ List.mem_cons_self⟩
            · rintro ⟨p, t, hp⟩
              have hat : i ∈ S t := adjPair_mem_right hp
              have ha0 : i ∈ S t0 := ha.symm ▸ List.mem_cons_self
              have ht : t = t0 := seq_index_unique hdisj hat ha0
              subst ht
              rw [ha] at hp
              exact adjPair_head_absurd (ha ▸ (hS t0).2) hp
          · have ha0 : i ∈ S t0 := ha.symm ▸ List.mem_cons_self
            rw [seqIndex_eq hdisj ha0]
      rw [hfibre_eq, Finset.card_singleton]
  unfold value
  rw [hfilter, Finset.card_eq_sum_card_fiberwise
    (f := seqIndex S) (t := Finset.range k) ?_]
  · trans ∑ m ∈ Finset.range k,
        if h : m < k then (if S ⟨m, h⟩ ≠ [] then 1 else 0) else 0
    · exact Finset.sum_congr rfl hfibre
    · rw [← Fin.sum_univ_eq_sum_range
        (fun m => if h : m < k then (if S ⟨m, h⟩ ≠ [] then 1 else 0) else 0) k]
      apply Finset.sum_congr rfl
      intro t _
      rw [dite_eq_left t.isLt]
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    obtain ⟨⟨t, hit⟩, -⟩ := hi
    rw [seqIndex_eq hdisj hit]
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr t.isLt)

include hS hdisj in
/-- The `≺`-links of the encoded flow are exactly the `≺`-adjacent
pairs of the sequences. -/
private theorem ltLinkCount_seqFlow :
    ltLinkCount D (seqFlow S)
      = ∑ t, ((S t).zip (S t).tail).countP (fun p => D.lt p.1 p.2) := by
  have hfilter : (Finset.univ.filter
        fun p : Fin n × Fin n => link (seqFlow S) p.1 p.2 ∧ D.lt p.1 p.2)
      = Finset.univ.filter
          (fun p : Fin n × Fin n => SeqAdj S p.1 p.2 ∧ D.lt p.1 p.2) := by
    ext ⟨i, j⟩
    simp [link, seqFlow_bot_top]
  have hfibre : ∀ m ∈ Finset.range k,
      (Finset.filter (fun p : Fin n × Fin n => seqIndex S p.1 = m)
        (Finset.univ.filter
          (fun p : Fin n × Fin n => SeqAdj S p.1 p.2 ∧ D.lt p.1 p.2))).card
      = if h : m < k then
          ((S ⟨m, h⟩).zip (S ⟨m, h⟩).tail).countP (fun p => D.lt p.1 p.2)
        else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [dite_eq_left hm]
    set t0 : Fin k := ⟨m, hm⟩ with ht0
    have hfibre_eq : Finset.filter (fun p : Fin n × Fin n => seqIndex S p.1 = m)
          (Finset.univ.filter
            (fun p : Fin n × Fin n => SeqAdj S p.1 p.2 ∧ D.lt p.1 p.2))
        = ((S t0).zip (S t0).tail).toFinset.filter (fun p => D.lt p.1 p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      constructor
      · rintro ⟨⟨⟨t, hp⟩, hlt⟩, hidx⟩
        have hit : i ∈ S t := adjPair_mem_left hp
        have ht : t = t0 := by
          apply Fin.ext
          rw [← seqIndex_eq hdisj hit, hidx]
        subst ht
        exact ⟨(adjPair_iff_mem_zip _ _ _).mp hp, hlt⟩
      · rintro ⟨hzip, hlt⟩
        have hp : AdjPair (S t0) i j := (adjPair_iff_mem_zip _ _ _).mpr hzip
        refine ⟨⟨⟨t0, hp⟩, hlt⟩, ?_⟩
        rw [seqIndex_eq hdisj (adjPair_mem_left hp)]
    rw [hfibre_eq, ← countP_zip_eq_card (hS t0).2 D.lt]
  unfold ltLinkCount
  rw [hfilter, Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin n × Fin n => seqIndex S p.1) (t := Finset.range k) ?_]
  · trans ∑ m ∈ Finset.range k,
        if h : m < k then
          ((S ⟨m, h⟩).zip (S ⟨m, h⟩).tail).countP (fun p => D.lt p.1 p.2)
        else 0
    · exact Finset.sum_congr rfl hfibre
    · rw [← Fin.sum_univ_eq_sum_range
        (fun m => if h : m < k then
          ((S ⟨m, h⟩).zip (S ⟨m, h⟩).tail).countP (fun p => D.lt p.1 p.2)
          else 0) k]
      apply Finset.sum_congr rfl
      intro t _
      rw [dite_eq_left t.isLt]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨⟨t, ht⟩, -⟩ := hp
    show seqIndex S p.1 ∈ ↑(Finset.range k)
    rw [seqIndex_eq hdisj (adjPair_mem_left ht)]
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr t.isLt)

include hS hdisj in
/-- A family of `k` disjoint adjacentable sequences encodes as a flow
of value `≤ k` with `∑ asc = value + #{≺-links} = -cost`. -/
private theorem exists_flow_of_family :
    ∃ f, FlowOK D f ∧ value f ≤ k
      ∧ (∑ t, D.asc (S t)) = value f + ltLinkCount D f := by
  refine ⟨seqFlow S, seqFlow_flowOK hS hdisj, ?_, ?_⟩
  · rw [value_seqFlow hS hdisj]
    calc (∑ t, if S t ≠ [] then 1 else 0)
        ≤ ∑ _t : Fin k, 1 :=
          Finset.sum_le_sum fun t _ => by split <;> simp
      _ = k := by simp
  · have hper : ∀ t, D.asc (S t)
        = (if S t ≠ [] then 1 else 0)
          + ((S t).zip (S t).tail).countP (fun p => D.lt p.1 p.2) := by
      intro t
      by_cases hne : S t = []
      · simp [hne]
      · rw [ite_eq_left hne, D.asc_eq_one_add_countP hne]
    rw [Finset.sum_congr rfl (fun t _ => hper t), Finset.sum_add_distrib,
      value_seqFlow hS hdisj, ltLinkCount_seqFlow hS hdisj]

end SeqFamily

/-! ## Flow → path decomposition -/

/-- Reachability along links of a flow. -/
private def LinkReach (f : Vertex n → Vertex n → Bool) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => link f a b = true) i j

/-- The successor of `i` along a link, if any (unique under `FlowOK`). -/
private noncomputable def succOf (f : Vertex n → Vertex n → Bool)
    (i : Fin n) : Option (Fin n) :=
  if h : ∃ j, link f i j = true then some (Classical.choose h) else none

/-- Iterate a successor function with fuel. -/
private def iterPath (next : Fin n → Option (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0, i => [i]
  | m + 1, i => i :: match next i with
      | none => []
      | some j => iterPath next m j

/-- The path starting at `s` following successor links; fuel `n`
suffices since indices strictly increase along links. -/
private noncomputable def pathOf (f : Vertex n → Vertex n → Bool)
    (s : Fin n) : List (Fin n) :=
  iterPath (succOf f) n s

/-- The root (start) of the path containing `i`, when covered. -/
private noncomputable def rootOf (f : Vertex n → Vertex n → Bool)
    (i : Fin n) : Fin n :=
  if h : ∃ s, start f s = true ∧ LinkReach f s i then Classical.choose h
  else i

private theorem iterPath_head_exists (next : Fin n → Option (Fin n))
    (m : ℕ) (i : Fin n) : ∃ rest, iterPath next m i = i :: rest := by
  cases m with
  | zero => exact ⟨[], rfl⟩
  | succ m =>
    cases h : next i with
    | none => exact ⟨[], by simp [iterPath, h]⟩
    | some j => exact ⟨iterPath next m j, by simp [iterPath, h]⟩

private theorem iterPath_succ_some {next : Fin n → Option (Fin n)}
    {m : ℕ} {i j : Fin n} (h : next i = some j) :
    iterPath next (m + 1) i = i :: iterPath next m j := by
  simp [iterPath, h]

private theorem iterPath_succ_none {next : Fin n → Option (Fin n)}
    {m : ℕ} {i : Fin n} (h : next i = none) :
    iterPath next (m + 1) i = i :: [] := by
  simp [iterPath, h]

private theorem succOf_spec {f : Vertex n → Vertex n → Bool} {i j : Fin n}
    (h : succOf f i = some j) : link f i j = true := by
  unfold succOf at h
  split at h
  · have hspec := Classical.choose_spec ‹∃ j, link f i j = true›
    rw [Option.some.inj h] at hspec
    exact hspec
  · simp at h

section FlowPath

variable {f : Vertex n → Vertex n → Bool} (hf : FlowOK D f)

include hf in
private theorem link_lt {i j : Fin n} (h : link f i j = true) : i < j :=
  D.C_lt_index (hf.C_of_link h)

include hf in
private theorem succOf_eq_some_of_link {i j : Fin n}
    (h : link f i j = true) : succOf f i = some j := by
  unfold succOf
  rw [dite_eq_left ⟨j, h⟩]
  congr 1
  exact hf.link_out_unique (Classical.choose_spec (⟨j, h⟩ : ∃ j, link f i j = true)) h

/-- Membership in an iterated successor path implies reachability
(no fuel bound needed). -/
private theorem mem_iterPath_imp_reach {m : ℕ} {i x : Fin n}
    (h : x ∈ iterPath (succOf f) m i) : LinkReach f i x := by
  induction m generalizing i with
  | zero =>
    simp only [iterPath, List.mem_singleton] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    cases hsucc : succOf f i with
    | none =>
      rw [iterPath_succ_none hsucc] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact Relation.ReflTransGen.refl
    | some j =>
      rw [iterPath_succ_some hsucc] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (succOf_spec hsucc) (ih h)

include hf in
/-- Reachability implies membership in the iterated path, provided
the fuel is enough to reach the end (`n ≤ i.val + m`). -/
private theorem reach_imp_mem_iterPath {i x : Fin n}
    (h : LinkReach f i x) :
    ∀ m, n ≤ i.val + m → x ∈ iterPath (succOf f) m i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro m _
    obtain ⟨rest, hrest⟩ := iterPath_head_exists (succOf f) m _
    rw [hrest]
    exact List.mem_cons_self
  | head hlink _ ih =>
    intro m hm
    cases m with
    | zero =>
      have := Fin.is_lt ‹Fin n›
      omega
    | succ m =>
      rw [iterPath_succ_some (succOf_eq_some_of_link hf hlink)]
      apply List.mem_cons_of_mem
      apply ih
      have hlt := link_lt hf hlink
      omega

include hf in
private theorem mem_pathOf_iff {s x : Fin n} :
    x ∈ pathOf f s ↔ LinkReach f s x :=
  ⟨fun h => mem_iterPath_imp_reach h,
   fun h => reach_imp_mem_iterPath hf h n (by omega)⟩

/-- Adjacent pairs of an iterated path are links. -/
private theorem adjPair_iterPath_link {m : ℕ} {i a b : Fin n}
    (h : AdjPair (iterPath (succOf f) m i) a b) : link f a b = true := by
  induction m generalizing i with
  | zero =>
    simp only [iterPath] at h
    exact absurd h adjPair_singleton
  | succ m ih =>
    cases hsucc : succOf f i with
    | none =>
      rw [iterPath_succ_none hsucc] at h
      exact absurd h adjPair_singleton
    | some j =>
      rw [iterPath_succ_some hsucc] at h
      rcases adjPair_cons_cases h with ⟨rfl, post, hpost⟩ | ht
      · obtain ⟨rest, hrest⟩ := iterPath_head_exists (succOf f) m j
        rw [hrest] at hpost
        have hb : b = j := (List.cons.inj hpost).1.symm
        subst hb
        exact succOf_spec hsucc
      · exact ih ht

include hf in
/-- A link out of a vertex reachable from `s` is an adjacent pair of
the path from `s` (fuel version). -/
private theorem adjPair_iterPath_of_reach_link :
    ∀ (m : ℕ) {s a b : Fin n}, n ≤ s.val + m → LinkReach f s a →
      link f a b = true → AdjPair (iterPath (succOf f) m s) a b := by
  intro m
  induction m with
  | zero =>
    intro s a b hm _ _
    have := s.isLt
    omega
  | succ m ih =>
    intro s a b hm hreach hlink
    by_cases hsa : s = a
    · subst hsa
      rw [iterPath_succ_some (succOf_eq_some_of_link hf hlink)]
      obtain ⟨rest, hrest⟩ := iterPath_head_exists (succOf f) m b
      exact ⟨[], rest, by simp [hrest]⟩
    · rcases Relation.ReflTransGen.cases_head hreach with h | ⟨c, hsc, hca⟩
      · exact absurd h hsa
      · rw [iterPath_succ_some (succOf_eq_some_of_link hf hsc)]
        apply adjPair_cons_of_adjPair
        apply ih _ hca hlink
        have hlt : s.val < c.val := link_lt hf hsc
        omega

include hf in
private theorem adjPair_pathOf_of_reach_link {s a b : Fin n}
    (hreach : LinkReach f s a) (hlink : link f a b = true) :
    AdjPair (pathOf f s) a b :=
  adjPair_iterPath_of_reach_link hf n (by omega) hreach hlink

include hf in
private theorem pathOf_adjacentable (s : Fin n) :
    D.Adjacentable (pathOf f s) :=
  isChain_of_adjPair fun _a _b h => hf.C_of_link (adjPair_iterPath_link h)

include hf in
private theorem pathOf_nodup (s : Fin n) : (pathOf f s).Nodup :=
  (pathOf_adjacentable hf s).nodup

include hf in
/-- Two vertices reaching a common vertex are comparable: predecessor
uniqueness forces the two chains to merge. -/
private theorem reach_comparable {a b x : Fin n}
    (ha : LinkReach f a x) (hb : LinkReach f b x) :
    LinkReach f a b ∨ LinkReach f b a := by
  induction ha using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact Or.inr hb
  | head hlink _ ih =>
    rcases ih hb with h | h
    · exact Or.inl (Relation.ReflTransGen.head hlink h)
    · rcases Relation.ReflTransGen.cases_tail h with rfl |
        ⟨d, hd, hdlink⟩
      · exact Or.inl (Relation.ReflTransGen.single hlink)
      · have hda : d = _ := hf.link_in_unique hdlink hlink
        subst hda
        exact Or.inr hd

include hf in
/-- Every covered vertex is reachable from a start (follow
predecessors backwards; indices decrease). -/
private theorem exists_start_reach {x : Fin n}
    (hcov : covered f x = true) :
    ∃ s, start f s = true ∧ LinkReach f s x := by
  have key : ∀ m x, x.val = m → covered f x = true →
      ∃ s, start f s = true ∧ LinkReach f s x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hxm hcov
      by_cases hs : start f x = true
      · exact ⟨x, hs, Relation.ReflTransGen.refl⟩
      · rcases (hf.covered_iff x).mp hcov with hs' | ⟨p, hp⟩
        · exact absurd hs' hs
        · obtain ⟨s, hs, hreach⟩ := ih p.val
            (by have hlt : p.val < x.val := link_lt hf hp; omega)
            p rfl (hf.covered_of_link_left hp)
          exact ⟨s, hs, Relation.ReflTransGen.tail hreach hp⟩
  exact key x.val x rfl hcov

include hf in
/-- The start reaching a vertex is unique. -/
private theorem start_unique_of_reach {s s' x : Fin n}
    (hs : start f s = true) (hs' : start f s' = true)
    (h : LinkReach f s x) (h' : LinkReach f s' x) : s = s' := by
  rcases reach_comparable hf h h' with hcomp | hcomp
  · rcases Relation.ReflTransGen.cases_tail hcomp with hss |
      ⟨p, -, hp⟩
    · exact hss.symm
    · rw [hf.start_eq_false_of_link hp] at hs'
      simp at hs'
  · rcases Relation.ReflTransGen.cases_tail hcomp with hss |
      ⟨p, -, hp⟩
    · exact hss
    · rw [hf.start_eq_false_of_link hp] at hs
      simp at hs

include hf in
private theorem rootOf_spec {i : Fin n} (hcov : covered f i = true) :
    start f (rootOf f i) = true ∧ LinkReach f (rootOf f i) i := by
  unfold rootOf
  rw [dite_eq_left (exists_start_reach hf hcov)]
  exact Classical.choose_spec (exists_start_reach hf hcov)

include hf in
private theorem rootOf_eq_of {s i : Fin n} (hs : start f s = true)
    (hreach : LinkReach f s i) : rootOf f i = s := by
  have hcov : covered f i = true := by
    rcases Relation.ReflTransGen.cases_tail hreach with rfl |
      ⟨p, -, hp⟩
    · exact hf.covered_of_start hs
    · exact hf.covered_of_link_right hp
  obtain ⟨hroot_start, hroot_reach⟩ := rootOf_spec hf hcov
  exact start_unique_of_reach hf hroot_start hs hroot_reach hreach

/-- Summing over a subtype equals summing over the corresponding
filter. -/
private theorem sum_subtype_eq_sum_filter {p : Fin n → Prop}
    [DecidablePred p] (g : Fin n → ℕ) :
    (∑ s : {i // p i}, g s.1) = ∑ s ∈ Finset.univ.filter p, g s := by
  rw [← Finset.sum_attach (Finset.univ.filter p) g]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun a => by simp))
    _ _ (fun s => rfl)

include hf in
/-- A flow decomposes into paths from its starts: `value f` disjoint
adjacentable sequences with `∑ asc = value + #{≺-links}`.  The paths
partition the covered vertices and their adjacent pairs are exactly
the links, which gives the counting identity. -/
private theorem exists_family_of_flow :
    ∃ S : Fin (value f) → List (Fin n),
      (∀ t, D.Adjacentable (S t) ∧ (S t).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      (∑ t, D.asc (S t)) = value f + ltLinkCount D f := by
  have hcard : Fintype.card {i // start f i = true} = value f := by
    rw [Fintype.card_subtype]
    rfl
  set e := (Fintype.equivFinOfCardEq hcard).symm with he
  have hsum_starts :
      (∑ s ∈ Finset.univ.filter (fun i => start f i = true),
        D.asc (pathOf f s))
      = value f + ltLinkCount D f := by
    have hper : ∀ s ∈ Finset.univ.filter (fun i => start f i = true),
        D.asc (pathOf f s)
          = 1 + ((pathOf f s).zip (pathOf f s).tail).countP
              (fun p => D.lt p.1 p.2) := by
      intro s _
      apply D.asc_eq_one_add_countP
      obtain ⟨rest, hrest⟩ := iterPath_head_exists (succOf f) n s
      simp [pathOf, hrest]
    have hcountP : (∑ s ∈ Finset.univ.filter (fun i => start f i = true),
          ((pathOf f s).zip (pathOf f s).tail).countP
            (fun p => D.lt p.1 p.2))
        = ltLinkCount D f := by
      have hfibre : ∀ s ∈ Finset.univ.filter (fun i => start f i = true),
          (Finset.filter (fun p : Fin n × Fin n => rootOf f p.1 = s)
            (Finset.univ.filter
              (fun p : Fin n × Fin n =>
                link f p.1 p.2 = true ∧ D.lt p.1 p.2))).card
          = ((pathOf f s).zip (pathOf f s).tail).countP
              (fun p => D.lt p.1 p.2) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hfibre_eq : Finset.filter
              (fun p : Fin n × Fin n => rootOf f p.1 = s)
              (Finset.univ.filter
                (fun p : Fin n × Fin n =>
                  link f p.1 p.2 = true ∧ D.lt p.1 p.2))
            = ((pathOf f s).zip (pathOf f s).tail).toFinset.filter
                (fun p => D.lt p.1 p.2) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset]
          constructor
          · rintro ⟨⟨hlink, hlt⟩, hroot⟩
            have hreach : LinkReach f s a := by
              have hspec := rootOf_spec hf (hf.covered_of_link_left hlink)
              rw [hroot] at hspec
              exact hspec.2
            exact ⟨(adjPair_iff_mem_zip _ _ _).mp
              (adjPair_pathOf_of_reach_link hf hreach hlink), hlt⟩
          · rintro ⟨hzip, hlt⟩
            have hp : AdjPair (pathOf f s) a b :=
              (adjPair_iff_mem_zip _ _ _).mpr hzip
            have hlink : link f a b = true := adjPair_iterPath_link hp
            have hreach : LinkReach f s a :=
              (mem_pathOf_iff hf).mp (adjPair_mem_left hp)
            exact ⟨⟨hlink, hlt⟩, rootOf_eq_of hf hs hreach⟩
        rw [hfibre_eq, ← countP_zip_eq_card (pathOf_nodup hf s) D.lt]
      unfold ltLinkCount
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun p : Fin n × Fin n => rootOf f p.1)
        (t := Finset.univ.filter (fun i => start f i = true)) ?_]
      · exact (Finset.sum_congr rfl hfibre).symm
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢
        exact (rootOf_spec hf (hf.covered_of_link_left hp.1)).1
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, hcountP]
    congr 1
    simp [value]
  refine ⟨fun t => pathOf f (e t).1,
    fun t => ⟨pathOf_adjacentable hf _, pathOf_nodup hf _⟩, ?_, ?_⟩
  · intro t u htu x hx hxu
    have hreach_t : LinkReach f (e t).1 x := (mem_pathOf_iff hf).mp hx
    have hreach_u : LinkReach f (e u).1 x := (mem_pathOf_iff hf).mp hxu
    have hval : (e t).1 = (e u).1 :=
      start_unique_of_reach hf (e t).2 (e u).2 hreach_t hreach_u
    exact htu (e.injective (Subtype.ext hval))
  · calc (∑ t, D.asc (pathOf f (e t).1))
        = ∑ s : {i // start f i = true}, D.asc (pathOf f s.1) :=
          Equiv.sum_comp e (fun s => D.asc (pathOf f s.1))
      _ = ∑ s ∈ Finset.univ.filter (fun i => start f i = true),
            D.asc (pathOf f s) :=
          sum_subtype_eq_sum_filter (fun s => D.asc (pathOf f s))
      _ = value f + ltLinkCount D f := hsum_starts

end FlowPath

/-- `-costF` of a flow, as a natural number, is
`value + #{≺-links}`. -/
private theorem neg_costF_toNat {f : Vertex n → Vertex n → Bool}
    (hf : FlowOK D f) :
    (-costF D f).toNat = value f + ltLinkCount D f := by
  rw [hf.costF_eq]
  have hcast : ((value f + ltLinkCount D f : ℕ) : ℤ)
      = (value f : ℤ) + (ltLinkCount D f : ℤ) := by push_cast; ring
  rw [neg_neg, ← hcast, Int.toNat_natCast]

/-- The bridge `A' = A'flow`: the maximum `asc`-sum over `k` disjoint
adjacentable sequences equals the maximum `-cost` over flows of
value `≤ k`. -/
theorem A'_eq_A'flow (D : GreeneData n) (k : ℕ) :
    D.A' k = A'flow D k := by
  apply le_antisymm
  · obtain ⟨S, hS, hdisj, hsum⟩ := D.exists_optimal_A' k
    obtain ⟨f, hf, hvk, hasc⟩ := exists_flow_of_family hS hdisj
    rw [← hsum, hasc, ← neg_costF_toNat hf]
    exact le_A'flow hf hvk
  · obtain ⟨f, hf, hvk, hEq⟩ := A'flow_attained (D := D) k
    obtain ⟨S, hS, hdisj, hsum⟩ := exists_family_of_flow hf
    rw [hEq, neg_costF_toNat hf, ← hsum]
    exact le_trans (D.le_A' hS hdisj) (D.A'_mono hvk)

/-! ## The labelling formulation `D'label` -/

/-- `D'label D p`: the maximum number of labelled elements over
labellings `ℓ : Fin n → Option (Fin p)` such that each fibre contains
no `a < b` with `D.lt a b`, and the fibres are pairwise
non-semi-overlapping, the latter stated directly on `ℓ`: there are no
`a, c` in fibre `r` and `b, d` in fibre `s` (`r ≠ s`) with
`D.C b a` and `D.C c d`. -/
noncomputable def D'label (D : GreeneData n) (p : ℕ) : ℕ :=
  sSup {m | ∃ ℓ : Fin n → Option (Fin p),
    (∀ a b, ℓ a = ℓ b → ℓ a ≠ none → a < b → ¬ D.lt a b) ∧
    (∀ r s, r ≠ s → ¬ ∃ a b c d, ℓ a = some r ∧ ℓ b = some s ∧
      ℓ c = some r ∧ ℓ d = some s ∧ D.C b a ∧ D.C c d) ∧
    m = (Finset.univ.filter fun i => ℓ i ≠ none).card}

private theorem D'label_set_bddAbove (p : ℕ) :
    BddAbove {m | ∃ ℓ : Fin n → Option (Fin p),
      (∀ a b, ℓ a = ℓ b → ℓ a ≠ none → a < b → ¬ D.lt a b) ∧
      (∀ r s, r ≠ s → ¬ ∃ a b c d, ℓ a = some r ∧ ℓ b = some s ∧
        ℓ c = some r ∧ ℓ d = some s ∧ D.C b a ∧ D.C c d) ∧
      m = (Finset.univ.filter fun i => ℓ i ≠ none).card} := by
  refine ⟨n, ?_⟩
  rintro m ⟨ℓ, -, -, rfl⟩
  calc (Finset.univ.filter fun i => ℓ i ≠ none).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by simp

private theorem D'label_set_nonempty (p : ℕ) :
    {m | ∃ ℓ : Fin n → Option (Fin p),
      (∀ a b, ℓ a = ℓ b → ℓ a ≠ none → a < b → ¬ D.lt a b) ∧
      (∀ r s, r ≠ s → ¬ ∃ a b c d, ℓ a = some r ∧ ℓ b = some s ∧
        ℓ c = some r ∧ ℓ d = some s ∧ D.C b a ∧ D.C c d) ∧
      m = (Finset.univ.filter fun i => ℓ i ≠ none).card}.Nonempty := by
  refine ⟨0, fun _ => none, by simp, by simp, by simp⟩

/-- Every valid labelling has labelled count at most `D'label`. -/
theorem le_D'label {p : ℕ} {ℓ : Fin n → Option (Fin p)}
    (h₁ : ∀ a b, ℓ a = ℓ b → ℓ a ≠ none → a < b → ¬ D.lt a b)
    (h₂ : ∀ r s, r ≠ s → ¬ ∃ a b c d, ℓ a = some r ∧ ℓ b = some s ∧
      ℓ c = some r ∧ ℓ d = some s ∧ D.C b a ∧ D.C c d) :
    (Finset.univ.filter fun i => ℓ i ≠ none).card ≤ D'label D p :=
  le_csSup (D'label_set_bddAbove p) ⟨ℓ, h₁, h₂, rfl⟩

/-- `D'label` is attained by an actual labelling. -/
theorem D'label_attained (D : GreeneData n) (p : ℕ) :
    ∃ ℓ : Fin n → Option (Fin p),
      (∀ a b, ℓ a = ℓ b → ℓ a ≠ none → a < b → ¬ D.lt a b) ∧
      (∀ r s, r ≠ s → ¬ ∃ a b c d, ℓ a = some r ∧ ℓ b = some s ∧
        ℓ c = some r ∧ ℓ d = some s ∧ D.C b a ∧ D.C c d) ∧
      D'label D p = (Finset.univ.filter fun i => ℓ i ≠ none).card := by
  have hmem : D'label D p ∈ {m | ∃ ℓ : Fin n → Option (Fin p),
      (∀ a b, ℓ a = ℓ b → ℓ a ≠ none → a < b → ¬ D.lt a b) ∧
      (∀ r s, r ≠ s → ¬ ∃ a b c d, ℓ a = some r ∧ ℓ b = some s ∧
        ℓ c = some r ∧ ℓ d = some s ∧ D.C b a ∧ D.C c d) ∧
      m = (Finset.univ.filter fun i => ℓ i ≠ none).card} :=
    Nat.sSup_mem (D'label_set_nonempty p) (D'label_set_bddAbove p)
  obtain ⟨ℓ, h₁, h₂, hm⟩ := hmem
  exact ⟨ℓ, h₁, h₂, hm⟩

/-- `D'label D p ≤ n`. -/
theorem D'label_le (D : GreeneData n) (p : ℕ) : D'label D p ≤ n := by
  obtain ⟨ℓ, -, -, hm⟩ := D'label_attained D p
  rw [hm]
  calc (Finset.univ.filter fun i => ℓ i ≠ none).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by simp

/-- The bridge `D' = D'label`: the maximum `desc`-sum over `p`
disjoint `h`-ordered pairwise non-semi-overlapping sequences equals
the maximum labelled count over labellings as in `D'label`.

Sequences → labelling labels the elements of optimal descending
sublists of an optimal `D'` family.  Labelling → sequences takes the
fibres sorted by index, whose `desc` is the fibre cardinality. -/
theorem D'_eq_D'label (D : GreeneData n) (p : ℕ) :
    D.D' p = D'label D p := by
  apply le_antisymm
  · -- Sequences → labelling.
    obtain ⟨S, hS, hdisj, hsemi, hsum⟩ := D.exists_optimal_D' p
    have hexists : ∀ j, ∃ T : List (Fin n), T <+ S j ∧ D.IsDesc T
        ∧ T.length = D.desc (S j) :=
      fun j => D.exists_optimal_desc_sublist (S j)
    choose d hd_sub hd_desc hd_len using hexists
    set ℓ : Fin n → Option (Fin p) :=
      fun i => if h : ∃ j, i ∈ d j then some (Classical.choose h) else none
      with hℓ_def
    have hℓ_some : ∀ {i r}, ℓ i = some r → i ∈ d r := by
      intro i r hi
      simp only [hℓ_def] at hi
      split at hi
      · have hspec := Classical.choose_spec ‹∃ j, i ∈ d j›
        rw [Option.some.inj hi] at hspec
        exact hspec
      · simp at hi
    have hℓ_of_mem : ∀ {i r}, i ∈ d r → ℓ i = some r := by
      intro i r hi
      simp only [hℓ_def]
      rw [dite_eq_left (⟨r, hi⟩ : ∃ j, i ∈ d j)]
      congr 1
      have hspec := Classical.choose_spec (⟨r, hi⟩ : ∃ j, i ∈ d j)
      by_contra hne
      exact hdisj _ r hne i ((hd_sub _).subset hspec) ((hd_sub r).subset hi)
    have hcount : (Finset.univ.filter fun i => ℓ i ≠ none).card
        = ∑ j, D.desc (S j) := by
      have hfilter_eq : (Finset.univ.filter fun i => ℓ i ≠ none)
          = Finset.univ.biUnion (fun j => (d j).toFinset) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · intro hi
          cases hℓi : ℓ i with
          | none => exact absurd hℓi hi
          | some r => exact ⟨r, hℓ_some hℓi⟩
        · rintro ⟨j, hij⟩
          rw [hℓ_of_mem hij]
          simp
      rw [hfilter_eq, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro j _
        rw [List.toFinset_card_of_nodup ((hd_sub j).nodup (hS j).2),
          hd_len j]
      · intro j _ j' _ hjj'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [List.mem_toFinset] at hx hx'
        exact hdisj j j' hjj' x ((hd_sub j).subset hx)
          ((hd_sub j').subset hx')
    have hcond₁ : ∀ a b, ℓ a = ℓ b → ℓ a ≠ none → a < b → ¬ D.lt a b := by
      intro a b hab hane hablt
      cases hℓa : ℓ a with
      | none => exact absurd hℓa hane
      | some r =>
        have ha : a ∈ d r := hℓ_some hℓa
        have hb : b ∈ d r := hℓ_some (by rw [← hab, hℓa])
        have hd_hord : D.HOrdered (d r) :=
          List.IsChain.sublist (hS r).1 (hd_sub r)
        obtain ⟨ia, hia, ha'⟩ := List.mem_iff_getElem.mp ha
        obtain ⟨ib, hib, hb'⟩ := List.mem_iff_getElem.mp hb
        have hia_ib : ia < ib := by
          by_contra h
          push Not at h
          rcases eq_or_lt_of_le h with rfl | hlt
          · rw [ha'] at hb'
            subst hb'
            exact lt_irrefl _ hablt
          · have hba : b < a := by
              have := GreeneData.HOrdered.lt_of_getElem_lt D hd_hord hib hia hlt
              rwa [hb', ha'] at this
            exact lt_asymm hablt hba
        have := List.pairwise_iff_getElem.mp (hd_desc r) ia ib hia hib hia_ib
        rwa [ha', hb'] at this
    have hcond₂ : ∀ r s, r ≠ s → ¬ ∃ a b c d', ℓ a = some r ∧
        ℓ b = some s ∧ ℓ c = some r ∧ ℓ d' = some s ∧
        D.C b a ∧ D.C c d' := by
      intro r s hrs ⟨a, b, c, d', hℓa, hℓb, hℓc, hℓd, hC₁, hC₂⟩
      exact hsemi r s hrs
        ⟨a, (hd_sub r).subset (hℓ_some hℓa),
         b, (hd_sub s).subset (hℓ_some hℓb),
         c, (hd_sub r).subset (hℓ_some hℓc),
         d', (hd_sub s).subset (hℓ_some hℓd), hC₁, hC₂⟩
    rw [← hsum, ← hcount]
    exact le_D'label hcond₁ hcond₂
  · -- Labelling → sorted fibre sequences.
    obtain ⟨ℓ, h₁, h₂, hEq⟩ := D'label_attained D p
    set S : Fin p → List (Fin n) :=
      fun r => (Finset.univ.filter fun i => ℓ i = some r).sort with hS_def
    have hmem_S : ∀ {i r}, i ∈ S r ↔ ℓ i = some r := by
      intro i r
      simp [hS_def, Finset.mem_sort]
    have hS : ∀ r, D.HOrdered (S r) ∧ (S r).Nodup := by
      intro r
      constructor
      · exact (Finset.sortedLT_sort _).isChain
      · exact Finset.sort_nodup _ _
    have hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j := by
      intro i j hij x hxi hxj
      rw [hmem_S] at hxi hxj
      exact hij (Option.some.inj (hxi.symm.trans hxj))
    have hsemi : ∀ i j, i ≠ j → ¬ D.SemiOverlapping (S i) (S j) := by
      intro i j hij ⟨a, ha, b, hb, c, hc, d, hd, hC₁, hC₂⟩
      exact h₂ i j hij
        ⟨a, b, c, d, hmem_S.mp ha, hmem_S.mp hb, hmem_S.mp hc,
          hmem_S.mp hd, hC₁, hC₂⟩
    have hdesc : ∀ r, D.desc (S r)
        = (Finset.univ.filter fun i => ℓ i = some r).card := by
      intro r
      have hlen : (S r).length
          = (Finset.univ.filter fun i => ℓ i = some r).card :=
        Finset.length_sort (fun a b => a ≤ b)
      rw [← hlen, D.desc_eq_length_iff]
      show List.Pairwise (fun x y => ¬ D.lt x y) (S r)
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hlt : (S r)[i] < (S r)[j] :=
        List.pairwise_iff_getElem.mp
          (Finset.sortedLT_sort _).pairwise i j hi hj hij
      have hℓi : ℓ (S r)[i] = some r :=
        hmem_S.mp (List.getElem_mem hi)
      have hℓj : ℓ (S r)[j] = some r :=
        hmem_S.mp (List.getElem_mem hj)
      exact h₁ _ _ (by rw [hℓi, hℓj]) (by rw [hℓi]; simp) hlt
    have hsum_fibre : (∑ r, (Finset.univ.filter
          fun i => ℓ i = some r).card)
        = (Finset.univ.filter fun i => ℓ i ≠ none).card := by
      have hcard_filter : ∀ (q : Fin n → Prop) [DecidablePred q],
          (Finset.univ.filter q).card
            = ∑ i, if q i then 1 else 0 :=
        fun q _ => Finset.card_filter q Finset.univ
      rw [Finset.sum_congr rfl (fun r _ => hcard_filter _),
        Finset.sum_comm, hcard_filter]
      apply Finset.sum_congr rfl
      intro i _
      cases hℓi : ℓ i with
      | none =>
        rw [ite_eq_right (by simp)]
        apply Finset.sum_eq_zero
        intro r _
        rw [ite_eq_right]
        simp
      | some r₀ =>
        rw [ite_eq_left (by simp),
          Finset.sum_eq_single r₀
            (fun r _ hr => ite_eq_right (by
              simp only [Option.some.injEq]
              exact fun h => hr h.symm))
            (fun h => absurd (Finset.mem_univ r₀) h),
          ite_eq_left rfl]
    rw [hEq, ← hsum_fibre, ← Finset.sum_congr rfl (fun r _ => hdesc r)]
    exact D.le_D' hS hdisj hsemi

end GreeneKleitman
