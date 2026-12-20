module

public import Stanley06.Basic

@[expose] public section

/-!
# The Duval–Goeckner–Klivans–Martin counterexample `C₃`

Three copies of the shellable 3-ball `X = Q̄` (facets (5) of
arXiv:1504.04279) glued along the shellable 2-ball `A` (facets (6)).
Vertices `0, …, 6` are the shared vertices of `A`, namely the paper's
`0, 2, 3, 4, 6, 7, 8` in that order; copy `i ∈ {0, 1, 2}` has private
vertices `7 + 3i, 8 + 3i, 9 + 3i`, the paper's `1, 5, 9` in that copy.
The complex has 16 vertices and 42 tetrahedral facets; its `f`-vector is
`(1, 16, 71, 98, 42)`.
-/

namespace Stanley06

/-- The 42 facets of `C₃`: 14 facets of `X` in each of three copies. -/
def facets : List (Finset (Fin 16)) :=
  [{1, 3, 7, 9}, {1, 4, 7, 9}, {4, 7, 8, 9}, {6, 7, 8, 9}, {3, 6, 7, 9},
   {3, 6, 7, 8}, {3, 5, 7, 8}, {3, 5, 6, 8}, {1, 4, 7, 8}, {0, 1, 7, 8},
   {0, 1, 4, 8}, {0, 1, 2, 7}, {1, 2, 3, 7}, {2, 3, 5, 7},
   {1, 3, 10, 12}, {1, 4, 10, 12}, {4, 10, 11, 12}, {6, 10, 11, 12},
   {3, 6, 10, 12}, {3, 6, 10, 11}, {3, 5, 10, 11}, {3, 5, 6, 11},
   {1, 4, 10, 11}, {0, 1, 10, 11}, {0, 1, 4, 11}, {0, 1, 2, 10},
   {1, 2, 3, 10}, {2, 3, 5, 10},
   {1, 3, 13, 15}, {1, 4, 13, 15}, {4, 13, 14, 15}, {6, 13, 14, 15},
   {3, 6, 13, 15}, {3, 6, 13, 14}, {3, 5, 13, 14}, {3, 5, 6, 14},
   {1, 4, 13, 14}, {0, 1, 13, 14}, {0, 1, 4, 14}, {0, 1, 2, 13},
   {1, 2, 3, 13}, {2, 3, 5, 13}]

/-- The counterexample complex `C₃` on `Fin 16`. -/
def C3 : Complex (Fin 16) where
  faces := facets.toFinset.biUnion Finset.powerset
  empty_mem := by
    simp only [Finset.mem_biUnion, Finset.mem_powerset]
    exact ⟨{1, 3, 7, 9}, by decide, Finset.empty_subset _⟩
  downward := by
    intro σ τ hσ hτσ
    simp only [Finset.mem_biUnion, Finset.mem_powerset] at hσ ⊢
    obtain ⟨F, hF, hσF⟩ := hσ
    exact ⟨F, hF, hτσ.trans hσF⟩

theorem mem_C3 {σ : Finset (Fin 16)} :
    σ ∈ C3.faces ↔ ∃ F ∈ facets, σ ⊆ F := by
  simp [C3, Finset.mem_biUnion, Finset.mem_powerset]

theorem facet_card {F : Finset (Fin 16)} (hF : F ∈ facets) : F.card = 4 := by
  fin_cases hF <;> rfl

/-- The facets of `C₃` are exactly the 42 listed tetrahedra. -/
theorem isFacet_C3 {F : Finset (Fin 16)} : C3.IsFacet F ↔ F ∈ facets := by
  constructor
  · intro h
    obtain ⟨G, hG, hFG⟩ := mem_C3.mp h.1
    have hGF : G = F := h.2 G (mem_C3.mpr ⟨G, hG, Finset.Subset.refl G⟩) hFG
    rwa [← hGF]
  · intro hF
    refine ⟨mem_C3.mpr ⟨F, hF, Finset.Subset.refl F⟩, ?_⟩
    intro G hG hFG
    obtain ⟨H, hH, hGH⟩ := mem_C3.mp hG
    have h1 : F.card = 4 := facet_card hF
    have h2 : H.card = 4 := facet_card hH
    have hFH : F ⊆ H := hFG.trans hGH
    have : F = H := Finset.eq_of_subset_of_card_le hFH (by rw [h1, h2])
    exact (Finset.eq_of_subset_of_card_le hFG (by
      rw [h1]; exact (Finset.card_le_card hGH).trans_eq h2)).symm

theorem C3_pure : C3.Pure := by
  intro F G hF hG
  rw [facet_card (isFacet_C3.mp hF), facet_card (isFacet_C3.mp hG)]

theorem C3_dim : C3.dim = 3 := by
  unfold Complex.dim
  have hle : C3.faces.sup Finset.card ≤ 4 := by
    apply Finset.sup_le
    intro σ hσ
    obtain ⟨F, hF, hσF⟩ := mem_C3.mp hσ
    exact (Finset.card_le_card hσF).trans_eq (facet_card hF)
  have hge : 4 ≤ C3.faces.sup Finset.card := by
    have h := Finset.le_sup (f := Finset.card)
      (mem_C3.mpr ⟨{1, 3, 7, 9}, by decide, Finset.Subset.refl _⟩)
    simpa using h
  omega

end Stanley06
