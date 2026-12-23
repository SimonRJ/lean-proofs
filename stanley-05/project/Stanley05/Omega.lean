import Stanley05.Data

/-!
# Stanley's Problem 5 is false

Doolittle and Goeckner's complex Ω₃ is 2-fold acyclic over every commutative
ring, yet its faces admit no partition into Boolean intervals of rank two.
In particular there is no such partition whose lower ends form a subcomplex,
which is what Problem 5 (Kalai's conjecture for k = 2) asks for.
-/

namespace Stanley05

/-- The 99 facets of Ω₃ as finite sets. -/
def omega : List Face := omegaL.map List.toFinset

theorem omega_range : ∀ G ∈ omega, G ⊆ Finset.range 20 := by
  have h : omegaL.all (fun g => g.all (fun x => decide (x < 20))) = true := by decide +kernel
  intro G hG
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hG
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  intro x hx
  simpa using h g hg x (List.mem_toFinset.mp hx)

/-! ### Collapsing omega -/

theorem omega_sorted0 : sortedAll omegaL0 = true := by decide +kernel
theorem omega_chunk0 : validTo 20 omegaL1 omegaL0 omegaS0 = true := by decide +kernel
theorem omega_sorted1 : sortedAll omegaL1 = true := by decide +kernel
theorem omega_chunk1 : validTo 20 omegaL2 omegaL1 omegaS1 = true := by decide +kernel
theorem omega_sorted2 : sortedAll omegaL2 = true := by decide +kernel
theorem omega_chunk2 : validTo 20 omegaL3 omegaL2 omegaS2 = true := by decide +kernel
theorem omega_sorted3 : sortedAll omegaL3 = true := by decide +kernel
theorem omega_chunk3 : validTo 20 omegaL4 omegaL3 omegaS3 = true := by decide +kernel
theorem omega_sorted4 : sortedAll omegaL4 = true := by decide +kernel
theorem omega_chunk4 : validTo 20 omegaL5 omegaL4 omegaS4 = true := by decide +kernel
theorem omega_sorted5 : sortedAll omegaL5 = true := by decide +kernel
theorem omega_chunk5 : validTo 20 omegaL6 omegaL5 omegaS5 = true := by decide +kernel
theorem omega_sorted6 : sortedAll omegaL6 = true := by decide +kernel
theorem omega_chunk6 : validTo 20 omegaL7 omegaL6 omegaS6 = true := by decide +kernel
theorem omega_sorted7 : sortedAll omegaL7 = true := by decide +kernel
theorem omega_chunk7 : validTo 20 omegaL8 omegaL7 omegaS7 = true := by decide +kernel
theorem omega_sorted8 : sortedAll omegaL8 = true := by decide +kernel
theorem omega_chunk8 : validTo 20 omegaL9 omegaL8 omegaS8 = true := by decide +kernel
theorem omega_sorted9 : sortedAll omegaL9 = true := by decide +kernel
theorem omega_chunk9 : validTo 20 omegaL10 omegaL9 omegaS9 = true := by decide +kernel
theorem omega_sorted10 : sortedAll omegaL10 = true := by decide +kernel
theorem omega_chunk10 : validTo 20 omegaL11 omegaL10 omegaS10 = true := by decide +kernel
theorem omega_sorted11 : sortedAll omegaL11 = true := by decide +kernel
theorem omega_chunk11 : validTo 20 omegaL12 omegaL11 omegaS11 = true := by decide +kernel
theorem omega_sorted12 : sortedAll omegaL12 = true := by decide +kernel
theorem omega_chunk12 : validTo 20 omegaL13 omegaL12 omegaS12 = true := by decide +kernel
theorem omega_sorted13 : sortedAll omegaL13 = true := by decide +kernel
theorem omega_chunk13 : validTo 20 omegaL14 omegaL13 omegaS13 = true := by decide +kernel
theorem omega_sorted14 : sortedAll omegaL14 = true := by decide +kernel
theorem omega_chunk14 : validTo 20 omegaL15 omegaL14 omegaS14 = true := by decide +kernel
theorem omega_sorted15 : sortedAll omegaL15 = true := by decide +kernel
theorem omega_chunk15 : validTo 20 omegaL16 omegaL15 omegaS15 = true := by decide +kernel
theorem omega_facesA0 : ((omegaL0).take 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesA1 : (((omegaL0).drop 72).take 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesA2 : ((((omegaL0).drop 72).drop 72).take 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesA3 : (((((omegaL0).drop 72).drop 72).drop 72).take 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesA4 : ((((((omegaL0).drop 72).drop 72).drop 72).drop 72).take 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesA5 : (((((((omegaL0).drop 72).drop 72).drop 72).drop 72).drop 72).take 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesA6 : ((((((((omegaL0).drop 72).drop 72).drop 72).drop 72).drop 72).drop 72).take 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesArest : ((((((((omegaL0).drop 72).drop 72).drop 72).drop 72).drop 72).drop 72).drop 72).all (inSomeFacet omegaL) = true := by decide +kernel
theorem omega_facesB0 : ((omegaL).take 20).all (subsIn omegaL0) = true := by decide +kernel
theorem omega_facesB1 : (((omegaL).drop 20).take 20).all (subsIn omegaL0) = true := by decide +kernel
theorem omega_facesB2 : ((((omegaL).drop 20).drop 20).take 20).all (subsIn omegaL0) = true := by decide +kernel
theorem omega_facesB3 : (((((omegaL).drop 20).drop 20).drop 20).take 20).all (subsIn omegaL0) = true := by decide +kernel
theorem omega_facesB4 : ((((((omegaL).drop 20).drop 20).drop 20).drop 20).take 20).all (subsIn omegaL0) = true := by decide +kernel
theorem omega_facesBrest : ((((((omegaL).drop 20).drop 20).drop 20).drop 20).drop 20).all (subsIn omegaL0) = true := by decide +kernel
theorem omega_faces : facesCheck omegaL omegaL0 = true := by
  have hA : omegaL0.all (inSomeFacet omegaL) = true := all_split _ 72 _ omega_facesA0 (all_split _ 72 _ omega_facesA1 (all_split _ 72 _ omega_facesA2 (all_split _ 72 _ omega_facesA3 (all_split _ 72 _ omega_facesA4 (all_split _ 72 _ omega_facesA5 (all_split _ 72 _ omega_facesA6 (omega_facesArest)))))))
  have hB : omegaL.all (subsIn omegaL0) = true := all_split _ 20 _ omega_facesB0 (all_split _ 20 _ omega_facesB1 (all_split _ 20 _ omega_facesB2 (all_split _ 20 _ omega_facesB3 (all_split _ 20 _ omega_facesB4 (omega_facesBrest)))))
  simp only [facesCheck, hA, hB, Bool.and_self]
theorem omega_collapses (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ omegaL0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ omega_sorted15 omega_chunk15) _ _ omega_sorted14 omega_chunk14) _ _ omega_sorted13 omega_chunk13) _ _ omega_sorted12 omega_chunk12) _ _ omega_sorted11 omega_chunk11) _ _ omega_sorted10 omega_chunk10) _ _ omega_sorted9 omega_chunk9) _ _ omega_sorted8 omega_chunk8) _ _ omega_sorted7 omega_chunk7) _ _ omega_sorted6 omega_chunk6) _ _ omega_sorted5 omega_chunk5) _ _ omega_sorted4 omega_chunk4) _ _ omega_sorted3 omega_chunk3) _ _ omega_sorted2 omega_chunk2) _ _ omega_sorted1 omega_chunk1) _ _ omega_sorted0 omega_chunk0

theorem omega_acyclic (K : Type*) [CommRing K] : Acyclic K 20 (IsFace omega) :=
  acyclic_congr (facesCheck_sound omega_faces) (omega_collapses K)


end Stanley05
