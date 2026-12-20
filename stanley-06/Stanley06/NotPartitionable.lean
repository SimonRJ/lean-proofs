module

public import Stanley06.Example

@[expose] public section

/-!
# `C₃` is not partitionable

Proof following Duval–Goeckner–Klivans–Martin, Theorems 3.3 and 3.5
(arXiv:1504.04279), adapted to the vertex labelling of `Stanley06.Example`:
shared vertices `0, …, 6` are the paper's `0, 2, 3, 4, 6, 7, 8`, and copy
`i ∈ {0, 1, 2}` has private vertices `7 + 3i, 8 + 3i, 9 + 3i`, the paper's
`1, 5, 9` in that copy.

Suppose `R` partitions the faces into intervals `[R F, F]` over facets `F`.
The edges `{3, 6}` (the paper's `48`) and `{1, 4}` (the paper's `26`) each
lie in exactly one interval, so some copy `i`, with private vertices
`a = 7 + 3i`, `b = 8 + 3i`, `c = 9 + 3i`, has no facet whose interval
contains either edge among the facets `{3, 6, a, c}`, `{3, 6, a, b}`
resp. `{1, 4, a, c}`, `{1, 4, a, b}`.  For that copy, the argument of
Theorem 3.3 (applied once as stated and once under the symmetry swapping
the two edges) shows that the vertex `{b}` must lie in the interval of a
facet of the form `{3, 5, a, b}` or `{3, 5, 6, b}` and also in the
interval of a facet of the form `{1, 0, a, b}` or `{1, 0, 4, b}`.
These are distinct facets (the former contain `3`, the latter do not),
contradicting the uniqueness of the interval containing `{b}`.
-/

namespace Stanley06

/-- A face contained in a listed facet is a face of `C3`. -/
private theorem mem_faces_of_subset_facet {σ F : Finset (Fin 16)}
    (hF : F ∈ facets) (h : σ ⊆ F) : σ ∈ C3.faces :=
  mem_C3.mpr ⟨F, hF, h⟩

/-- One side of the argument of Duval–Goeckner–Klivans–Martin, Theorem 3.3,
abstracted over the vertices involved.  Here `{p, q}` is one of the two
edges `{3, 6}`, `{1, 4}`, `r` is the remaining shared vertex of the
triangle `{p, r, b}` (`5` resp. `0`), and `a, b, c` are the private
vertices of one copy.  The hypotheses say: the relevant faces lie in the
listed facets only (the classification hypotheses, verified by finite
check for each copy below), and neither `{p, q, a, c}` nor `{p, q, a, b}`
has `{p, q}` in its interval.  The conclusion is that `{b}` lies in the
interval of a facet `{p, r, a, b}` or `{p, r, q, b}`. -/
private theorem exists_qualifying {R : Finset (Fin 16) → Finset (Fin 16)}
    (hpart : ∀ σ ∈ C3.faces, ∃! F, C3.IsFacet F ∧ R F ⊆ σ ∧ σ ⊆ F)
    {p q r a b c : Fin 16}
    (hca : c ≠ a) (hcp : c ≠ p) (hcq : c ≠ q)
    (hba : b ≠ a) (hbp : b ≠ p) (hbq : b ≠ q) (hpr : p ≠ r)
    (hF1 : ({p, q, a, c} : Finset (Fin 16)) ∈ facets)
    (hF2 : ({p, q, a, b} : Finset (Fin 16)) ∈ facets)
    (hG1 : ({p, r, a, b} : Finset (Fin 16)) ∈ facets)
    (hT : ∀ F ∈ facets, ({p, q, c} : Finset (Fin 16)) ⊆ F → F = {p, q, a, c})
    (hS : ∀ F ∈ facets, ({a, p, q} : Finset (Fin 16)) ⊆ F →
      F = {p, q, a, c} ∨ F = {p, q, a, b})
    (hE : ∀ F ∈ facets, ({p, b} : Finset (Fin 16)) ⊆ F →
      F = {p, q, a, b} ∨ F = {p, r, a, b} ∨ F = {p, r, q, b})
    (hE' : ∀ F ∈ facets, ({r, b} : Finset (Fin 16)) ⊆ F →
      F = {p, r, a, b} ∨ F = {p, r, q, b})
    (hav1 : ¬ R {p, q, a, c} ⊆ {p, q})
    (hav2 : ¬ R {p, q, a, b} ⊆ {p, q}) :
    ∃ G, (G = {p, r, a, b} ∨ G = {p, r, q, b}) ∧ C3.IsFacet G ∧
      R G ⊆ {b} ∧ {b} ⊆ G := by
  -- The triangle `{p, q, c}` lies only in the facet `{p, q, a, c}`,
  -- so `R {p, q, a, c} ⊆ {p, q, c}`.
  obtain ⟨F, ⟨hFfacet, hRF, hTF⟩, -⟩ := hpart {p, q, c}
    (mem_faces_of_subset_facet (σ := {p, q, c}) (F := {p, q, a, c}) hF1 (by simp [Finset.insert_subset_iff]))
  have hFeq : F = {p, q, a, c} := hT F (isFacet_C3.mp hFfacet) hTF
  subst hFeq
  -- The face `{a, p, q}` is assigned to `{p, q, a, c}` or `{p, q, a, b}`;
  -- the former would put `{p, q}` in the interval of `{p, q, a, c}`,
  -- since `R {p, q, a, c} ⊆ {p, q, c} ∩ {a, p, q} = {p, q}`.
  obtain ⟨F', ⟨hF'facet, hRF', hSF'⟩, -⟩ := hpart {a, p, q}
    (mem_faces_of_subset_facet (σ := {a, p, q}) (F := {p, q, a, c}) hF1 (by simp [Finset.insert_subset_iff]))
  have hRF2 : R {p, q, a, b} ⊆ {a, p, q} := by
    rcases hS F' (isFacet_C3.mp hF'facet) hSF' with rfl | rfl
    · exfalso
      apply hav1
      intro x hx
      have hx1 := hRF hx
      have hx2 := hRF' hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 ⊢
      rcases hx1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hx2 with h | h | h
        · exact absurd h hca
        · exact absurd h hcp
        · exact absurd h hcq
    · exact hRF'
  -- Hence `R {p, q, a, b} ⊄ {p, b}`, for otherwise
  -- `R {p, q, a, b} ⊆ {a, p, q} ∩ {p, b} = {p} ⊆ {p, q}`.
  have hnot : ¬ R {p, q, a, b} ⊆ {p, b} := by
    intro hsub
    apply hav2
    intro x hx
    have hx1 := hsub hx
    have hx2 := hRF2 hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 ⊢
    rcases hx1 with rfl | rfl
    · exact Or.inl rfl
    · rcases hx2 with h | h | h
      · exact absurd h hba
      · exact absurd h hbp
      · exact absurd h hbq
  -- So the edge `{p, b}` is assigned to `G = {p, r, a, b}` or
  -- `G = {p, r, q, b}`, with `R G ⊆ {p, b}`.
  obtain ⟨G, ⟨hGfacet, hRG, hEG⟩, -⟩ := hpart {p, b}
    (mem_faces_of_subset_facet (σ := {p, b}) (F := {p, q, a, b}) hF2 (by simp [Finset.insert_subset_iff]))
  have hGcases : G = {p, r, a, b} ∨ G = {p, r, q, b} := by
    rcases hE G (isFacet_C3.mp hGfacet) hEG with rfl | rfl | rfl
    · exact absurd hRG hnot
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- The edge `{r, b}` is assigned to one of the same two facets `G'`;
  -- both `G` and `G'` have the triangle `{p, r, b}` in their intervals,
  -- so `G' = G` and `R G ⊆ {r, b}` as well.
  obtain ⟨G', ⟨hG'facet, hRG', hE'G'⟩, -⟩ := hpart {r, b}
    (mem_faces_of_subset_facet (σ := {r, b}) (F := {p, r, a, b}) hG1 (by simp [Finset.insert_subset_iff]))
  have hG'cases : G' = {p, r, a, b} ∨ G' = {p, r, q, b} :=
    hE' G' (isFacet_C3.mp hG'facet) hE'G'
  have hUmem : ({p, r, b} : Finset (Fin 16)) ∈ C3.faces :=
    mem_faces_of_subset_facet (σ := {p, r, b}) (F := {p, r, a, b}) hG1 (by simp [Finset.insert_subset_iff])
  have hUG : ({p, r, b} : Finset (Fin 16)) ⊆ G := by
    rcases hGcases with rfl | rfl <;> simp [Finset.insert_subset_iff]
  have hUG' : ({p, r, b} : Finset (Fin 16)) ⊆ G' := by
    rcases hG'cases with rfl | rfl <;> simp [Finset.insert_subset_iff]
  have hsub1 : (({p, b} : Finset (Fin 16)) ⊆ {p, r, b}) := by
    simp [Finset.insert_subset_iff]
  have hsub2 : (({r, b} : Finset (Fin 16)) ⊆ {p, r, b}) := by
    simp
  have hGG' : G = G' := (hpart {p, r, b} hUmem).unique
    ⟨hGfacet, hRG.trans hsub1, hUG⟩
    ⟨hG'facet, hRG'.trans hsub2, hUG'⟩
  subst hGG'
  -- Therefore `R G ⊆ {p, b} ∩ {r, b} = {b} ⊆ G`.
  refine ⟨G, hGcases, hGfacet, ?_, ?_⟩
  · intro x hx
    have hx1 := hRG hx
    have hx2 := hRG' hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 ⊢
    rcases hx1 with rfl | rfl
    · rcases hx2 with h | h
      · exact absurd h hpr
      · exact absurd h.symm hbp
    · rfl
  · rcases hGcases with rfl | rfl <;> simp

/-- Both sides of the argument for one copy with private vertices `a, b, c`:
if neither edge `{3, 6}` nor `{1, 4}` lies in the interval of the facets
`{3, 6, a, c}`, `{3, 6, a, b}` resp. `{1, 4, a, c}`, `{1, 4, a, b}`
of this copy, then `{b}` lies in two distinct intervals, a contradiction.
The classification hypothesis `hclass` records, for each face used in the
argument, the facets containing it; it is verified by finite check for each
of the three copies below. -/
private theorem false_of_copy {R : Finset (Fin 16) → Finset (Fin 16)}
    (hpart : ∀ σ ∈ C3.faces, ∃! F, C3.IsFacet F ∧ R F ⊆ σ ∧ σ ⊆ F)
    {a b c : Fin 16}
    (ha3 : a ≠ 3) (hca : c ≠ a) (hba : b ≠ a)
    (hc3 : c ≠ 3) (hc6 : c ≠ 6) (hb3 : b ≠ 3) (hb6 : b ≠ 6) (h35 : (3 : Fin 16) ≠ 5)
    (hF1 : ({3, 6, a, c} : Finset (Fin 16)) ∈ facets)
    (hF2 : ({3, 6, a, b} : Finset (Fin 16)) ∈ facets)
    (hG1 : ({3, 5, a, b} : Finset (Fin 16)) ∈ facets)
    (hav1 : ¬ R {3, 6, a, c} ⊆ {3, 6})
    (hav2 : ¬ R {3, 6, a, b} ⊆ {3, 6})
    (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hb1 : b ≠ 1) (hb4 : b ≠ 4) (h10 : (1 : Fin 16) ≠ 0)
    (hF1' : ({1, 4, a, c} : Finset (Fin 16)) ∈ facets)
    (hF2' : ({1, 4, a, b} : Finset (Fin 16)) ∈ facets)
    (hG1' : ({1, 0, a, b} : Finset (Fin 16)) ∈ facets)
    (hav3 : ¬ R {1, 4, a, c} ⊆ {1, 4})
    (hav4 : ¬ R {1, 4, a, b} ⊆ {1, 4})
    (hclass : ∀ F ∈ facets,
      (({3, 6, c} : Finset (Fin 16)) ⊆ F → F = {3, 6, a, c}) ∧
      (({a, 3, 6} : Finset (Fin 16)) ⊆ F → F = {3, 6, a, c} ∨ F = {3, 6, a, b}) ∧
      (({3, b} : Finset (Fin 16)) ⊆ F →
        F = {3, 6, a, b} ∨ F = {3, 5, a, b} ∨ F = {3, 5, 6, b}) ∧
      (({5, b} : Finset (Fin 16)) ⊆ F → F = {3, 5, a, b} ∨ F = {3, 5, 6, b}) ∧
      (({1, 4, c} : Finset (Fin 16)) ⊆ F → F = {1, 4, a, c}) ∧
      (({a, 1, 4} : Finset (Fin 16)) ⊆ F → F = {1, 4, a, c} ∨ F = {1, 4, a, b}) ∧
      (({1, b} : Finset (Fin 16)) ⊆ F →
        F = {1, 4, a, b} ∨ F = {1, 0, a, b} ∨ F = {1, 0, 4, b}) ∧
      (({0, b} : Finset (Fin 16)) ⊆ F → F = {1, 0, a, b} ∨ F = {1, 0, 4, b})) : False := by
  obtain ⟨G, hGcases, hGfacet, hRG, hbG⟩ := exists_qualifying hpart
    (p := 3) (q := 6) (r := 5) hca hc3 hc6 hba hb3 hb6 h35 hF1 hF2 hG1
    (fun F hF => (hclass F hF).1)
    (fun F hF => (hclass F hF).2.1)
    (fun F hF => (hclass F hF).2.2.1)
    (fun F hF => (hclass F hF).2.2.2.1)
    hav1 hav2
  obtain ⟨H, hHcases, hHfacet, hRH, hbH⟩ := exists_qualifying hpart
    (p := 1) (q := 4) (r := 0) hca hc1 hc4 hba hb1 hb4 h10 hF1' hF2' hG1'
    (fun F hF => (hclass F hF).2.2.2.2.1)
    (fun F hF => (hclass F hF).2.2.2.2.2.1)
    (fun F hF => (hclass F hF).2.2.2.2.2.2.1)
    (fun F hF => (hclass F hF).2.2.2.2.2.2.2)
    hav3 hav4
  have hGH : G = H :=
    (hpart {b} (C3.downward hGfacet.1 hbG)).unique
      ⟨hGfacet, hRG, hbG⟩ ⟨hHfacet, hRH, hbH⟩
  have h3G : (3 : Fin 16) ∈ G := by
    rcases hGcases with rfl | rfl <;> simp
  have h3H : (3 : Fin 16) ∉ H := by
    rcases hHcases with rfl | rfl <;> simp [Ne.symm ha3, Ne.symm hb3]
  exact h3H (hGH ▸ h3G)

private theorem classifications_copy0 : ∀ F ∈ facets,
      (({3, 6, 9} : Finset (Fin 16)) ⊆ F → F = {3, 6, 7, 9}) ∧
      (({7, 3, 6} : Finset (Fin 16)) ⊆ F → F = {3, 6, 7, 9} ∨ F = {3, 6, 7, 8}) ∧
      (({3, 8} : Finset (Fin 16)) ⊆ F →
        F = {3, 6, 7, 8} ∨ F = {3, 5, 7, 8} ∨ F = {3, 5, 6, 8}) ∧
      (({5, 8} : Finset (Fin 16)) ⊆ F → F = {3, 5, 7, 8} ∨ F = {3, 5, 6, 8}) ∧
      (({1, 4, 9} : Finset (Fin 16)) ⊆ F → F = {1, 4, 7, 9}) ∧
      (({7, 1, 4} : Finset (Fin 16)) ⊆ F → F = {1, 4, 7, 9} ∨ F = {1, 4, 7, 8}) ∧
      (({1, 8} : Finset (Fin 16)) ⊆ F →
        F = {1, 4, 7, 8} ∨ F = {1, 0, 7, 8} ∨ F = {1, 0, 4, 8}) ∧
      (({0, 8} : Finset (Fin 16)) ⊆ F → F = {1, 0, 7, 8} ∨ F = {1, 0, 4, 8}) := by
  intro F hF
  fin_cases hF <;> simp_all [Finset.insert_subset_iff, Finset.insert_comm]

private theorem classifications_copy1 : ∀ F ∈ facets,
      (({3, 6, 12} : Finset (Fin 16)) ⊆ F → F = {3, 6, 10, 12}) ∧
      (({10, 3, 6} : Finset (Fin 16)) ⊆ F → F = {3, 6, 10, 12} ∨ F = {3, 6, 10, 11}) ∧
      (({3, 11} : Finset (Fin 16)) ⊆ F →
        F = {3, 6, 10, 11} ∨ F = {3, 5, 10, 11} ∨ F = {3, 5, 6, 11}) ∧
      (({5, 11} : Finset (Fin 16)) ⊆ F → F = {3, 5, 10, 11} ∨ F = {3, 5, 6, 11}) ∧
      (({1, 4, 12} : Finset (Fin 16)) ⊆ F → F = {1, 4, 10, 12}) ∧
      (({10, 1, 4} : Finset (Fin 16)) ⊆ F → F = {1, 4, 10, 12} ∨ F = {1, 4, 10, 11}) ∧
      (({1, 11} : Finset (Fin 16)) ⊆ F →
        F = {1, 4, 10, 11} ∨ F = {1, 0, 10, 11} ∨ F = {1, 0, 4, 11}) ∧
      (({0, 11} : Finset (Fin 16)) ⊆ F → F = {1, 0, 10, 11} ∨ F = {1, 0, 4, 11}) := by
  intro F hF
  fin_cases hF <;> simp_all [Finset.insert_subset_iff, Finset.insert_comm]

private theorem classifications_copy2 : ∀ F ∈ facets,
      (({3, 6, 15} : Finset (Fin 16)) ⊆ F → F = {3, 6, 13, 15}) ∧
      (({13, 3, 6} : Finset (Fin 16)) ⊆ F → F = {3, 6, 13, 15} ∨ F = {3, 6, 13, 14}) ∧
      (({3, 14} : Finset (Fin 16)) ⊆ F →
        F = {3, 6, 13, 14} ∨ F = {3, 5, 13, 14} ∨ F = {3, 5, 6, 14}) ∧
      (({5, 14} : Finset (Fin 16)) ⊆ F → F = {3, 5, 13, 14} ∨ F = {3, 5, 6, 14}) ∧
      (({1, 4, 15} : Finset (Fin 16)) ⊆ F → F = {1, 4, 13, 15}) ∧
      (({13, 1, 4} : Finset (Fin 16)) ⊆ F → F = {1, 4, 13, 15} ∨ F = {1, 4, 13, 14}) ∧
      (({1, 14} : Finset (Fin 16)) ⊆ F →
        F = {1, 4, 13, 14} ∨ F = {1, 0, 13, 14} ∨ F = {1, 0, 4, 14}) ∧
      (({0, 14} : Finset (Fin 16)) ⊆ F → F = {1, 0, 13, 14} ∨ F = {1, 0, 4, 14}) := by
  intro F hF
  fin_cases hF <;> simp_all [Finset.insert_subset_iff, Finset.insert_comm]

/-- The facets containing the edge `{3, 6}` resp. `{1, 4}`: three in
each copy. -/
private theorem edge_classifications : ∀ F ∈ facets,
    (({3, 6} : Finset (Fin 16)) ⊆ F →
      F = {3, 6, 7, 9} ∨ F = {3, 6, 7, 8} ∨ F = {3, 5, 6, 8} ∨
      F = {3, 6, 10, 12} ∨ F = {3, 6, 10, 11} ∨ F = {3, 5, 6, 11} ∨
      F = {3, 6, 13, 15} ∨ F = {3, 6, 13, 14} ∨ F = {3, 5, 6, 14}) ∧
    (({1, 4} : Finset (Fin 16)) ⊆ F →
      F = {1, 4, 7, 9} ∨ F = {1, 4, 7, 8} ∨ F = {0, 1, 4, 8} ∨
      F = {1, 4, 10, 12} ∨ F = {1, 4, 10, 11} ∨ F = {0, 1, 4, 11} ∨
      F = {1, 4, 13, 15} ∨ F = {1, 4, 13, 14} ∨ F = {0, 1, 4, 14}) := by
  intro F hF
  fin_cases hF <;> simp_all [Finset.insert_subset_iff]


/-- `false_of_copy` for copy 0 (private vertices `7, 8, 9`), with all
hypotheses except the four avoidance statements discharged by finite check. -/
private theorem false_of_copy0 {R : Finset (Fin 16) → Finset (Fin 16)}
    (hpart : ∀ σ ∈ C3.faces, ∃! F, C3.IsFacet F ∧ R F ⊆ σ ∧ σ ⊆ F)
    (hav1 : ¬ R {3, 6, 7, 9} ⊆ {3, 6})
    (hav2 : ¬ R {3, 6, 7, 8} ⊆ {3, 6})
    (hav3 : ¬ R {1, 4, 7, 9} ⊆ {1, 4})
    (hav4 : ¬ R {1, 4, 7, 8} ⊆ {1, 4}) : False :=
  false_of_copy hpart (a := 7) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hav1 hav2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hav3 hav4 classifications_copy0

/-- `false_of_copy` for copy 1 (private vertices `10, 11, 12`), with all
hypotheses except the four avoidance statements discharged by finite check. -/
private theorem false_of_copy1 {R : Finset (Fin 16) → Finset (Fin 16)}
    (hpart : ∀ σ ∈ C3.faces, ∃! F, C3.IsFacet F ∧ R F ⊆ σ ∧ σ ⊆ F)
    (hav1 : ¬ R {3, 6, 10, 12} ⊆ {3, 6})
    (hav2 : ¬ R {3, 6, 10, 11} ⊆ {3, 6})
    (hav3 : ¬ R {1, 4, 10, 12} ⊆ {1, 4})
    (hav4 : ¬ R {1, 4, 10, 11} ⊆ {1, 4}) : False :=
  false_of_copy hpart (a := 10) (b := 11) (c := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hav1 hav2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hav3 hav4 classifications_copy1

/-- `false_of_copy` for copy 2 (private vertices `13, 14, 15`), with all
hypotheses except the four avoidance statements discharged by finite check. -/
private theorem false_of_copy2 {R : Finset (Fin 16) → Finset (Fin 16)}
    (hpart : ∀ σ ∈ C3.faces, ∃! F, C3.IsFacet F ∧ R F ⊆ σ ∧ σ ⊆ F)
    (hav1 : ¬ R {3, 6, 13, 15} ⊆ {3, 6})
    (hav2 : ¬ R {3, 6, 13, 14} ⊆ {3, 6})
    (hav3 : ¬ R {1, 4, 13, 15} ⊆ {1, 4})
    (hav4 : ¬ R {1, 4, 13, 14} ⊆ {1, 4}) : False :=
  false_of_copy hpart (a := 13) (b := 14) (c := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hav1 hav2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hav3 hav4 classifications_copy2

/-- The Duval–Goeckner–Klivans–Martin complex `C3` is not partitionable:
this disproves Stanley's Partitionability Conjecture for this complex
(the Cohen–Macaulay half is formalised separately). -/
theorem C3_not_partitionable : ¬ Partitionable C3 := by
  rintro ⟨R, -, hpart⟩
  have he1mem : ({3, 6} : Finset (Fin 16)) ∈ C3.faces :=
    mem_faces_of_subset_facet (F := {3, 6, 7, 9}) (by decide)
      (by simp [Finset.insert_subset_iff])
  have he2mem : ({1, 4} : Finset (Fin 16)) ∈ C3.faces :=
    mem_faces_of_subset_facet (F := {1, 4, 7, 9}) (by decide)
      (by simp [Finset.insert_subset_iff])
  -- The facets whose intervals contain the edges `{3, 6}` and `{1, 4}`.
  obtain ⟨E1, ⟨hE1facet, hRE1, he1E1⟩, -⟩ := hpart {3, 6} he1mem
  obtain ⟨E2, ⟨hE2facet, hRE2, he2E2⟩, -⟩ := hpart {1, 4} he2mem
  have hE1cases := (edge_classifications E1 (isFacet_C3.mp hE1facet)).1 he1E1
  have hE2cases := (edge_classifications E2 (isFacet_C3.mp hE2facet)).2 he2E2
  have havoid1 : ∀ F ∈ facets, ({3, 6} : Finset (Fin 16)) ⊆ F → F ≠ E1 →
      ¬ R F ⊆ {3, 6} := by
    intro F hF hsub hne hRF
    exact hne ((hpart {3, 6} he1mem).unique
      ⟨isFacet_C3.mpr hF, hRF, hsub⟩ ⟨hE1facet, hRE1, he1E1⟩)
  have havoid2 : ∀ F ∈ facets, ({1, 4} : Finset (Fin 16)) ⊆ F → F ≠ E2 →
      ¬ R F ⊆ {1, 4} := by
    intro F hF hsub hne hRF
    exact hne ((hpart {1, 4} he2mem).unique
      ⟨isFacet_C3.mpr hF, hRF, hsub⟩ ⟨hE2facet, hRE2, he2E2⟩)
  -- Each of `E1`, `E2` belongs to a single copy, so at least one of the
  -- three copies satisfies the avoidance hypotheses: for a facet
  -- `F ≠ E1` containing `{3, 6}`, `R F ⊄ {3, 6}` by the uniqueness of
  -- the interval containing `{3, 6}` (`havoid1`), and similarly for
  -- `{1, 4}` (`havoid2`).  Trying the three copies in each of the
  -- `9 × 9` cases for `E1, E2`, the required facet inequalities are
  -- finite checks.
  have ha01 : ({3, 6, 7, 9} : Finset (Fin 16)) ≠ E1 →
      ¬ R {3, 6, 7, 9} ⊆ {3, 6} :=
    havoid1 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha02 : ({3, 6, 7, 8} : Finset (Fin 16)) ≠ E1 →
      ¬ R {3, 6, 7, 8} ⊆ {3, 6} :=
    havoid1 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha03 : ({1, 4, 7, 9} : Finset (Fin 16)) ≠ E2 →
      ¬ R {1, 4, 7, 9} ⊆ {1, 4} :=
    havoid2 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha04 : ({1, 4, 7, 8} : Finset (Fin 16)) ≠ E2 →
      ¬ R {1, 4, 7, 8} ⊆ {1, 4} :=
    havoid2 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha11 : ({3, 6, 10, 12} : Finset (Fin 16)) ≠ E1 →
      ¬ R {3, 6, 10, 12} ⊆ {3, 6} :=
    havoid1 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha12 : ({3, 6, 10, 11} : Finset (Fin 16)) ≠ E1 →
      ¬ R {3, 6, 10, 11} ⊆ {3, 6} :=
    havoid1 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha13 : ({1, 4, 10, 12} : Finset (Fin 16)) ≠ E2 →
      ¬ R {1, 4, 10, 12} ⊆ {1, 4} :=
    havoid2 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha14 : ({1, 4, 10, 11} : Finset (Fin 16)) ≠ E2 →
      ¬ R {1, 4, 10, 11} ⊆ {1, 4} :=
    havoid2 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha21 : ({3, 6, 13, 15} : Finset (Fin 16)) ≠ E1 →
      ¬ R {3, 6, 13, 15} ⊆ {3, 6} :=
    havoid1 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha22 : ({3, 6, 13, 14} : Finset (Fin 16)) ≠ E1 →
      ¬ R {3, 6, 13, 14} ⊆ {3, 6} :=
    havoid1 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha23 : ({1, 4, 13, 15} : Finset (Fin 16)) ≠ E2 →
      ¬ R {1, 4, 13, 15} ⊆ {1, 4} :=
    havoid2 _ (by decide) (by simp [Finset.insert_subset_iff])
  have ha24 : ({1, 4, 13, 14} : Finset (Fin 16)) ≠ E2 →
      ¬ R {1, 4, 13, 14} ⊆ {1, 4} :=
    havoid2 _ (by decide) (by simp [Finset.insert_subset_iff])
  rcases hE1cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hE2cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact false_of_copy0 hpart (ha01 (by decide)) (ha02 (by decide))
          (ha03 (by decide)) (ha04 (by decide))
      | exact false_of_copy1 hpart (ha11 (by decide)) (ha12 (by decide))
          (ha13 (by decide)) (ha14 (by decide))
      | exact false_of_copy2 hpart (ha21 (by decide)) (ha22 (by decide))
          (ha23 (by decide)) (ha24 (by decide))

end Stanley06
