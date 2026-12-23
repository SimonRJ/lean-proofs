import Stanley05.Links1

namespace Stanley05

/-! ### Collapsing link10_ -/

theorem link10__sorted0 : sortedAll link10_L0 = true := by decide +kernel
theorem link10__chunk0 : validTo 20 link10_L1 link10_L0 link10_S0 = true := by decide +kernel
theorem link10__sorted1 : sortedAll link10_L1 = true := by decide +kernel
theorem link10__chunk1 : validTo 20 link10_L2 link10_L1 link10_S1 = true := by decide +kernel
theorem link10__faces : facesCheck (linkL omegaL 10) link10_L0 = true := by decide +kernel
theorem link10__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link10_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link10__sorted1 link10__chunk1) _ _ link10__sorted0 link10__chunk0

theorem link_acyclic10 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 10)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link10__faces) (link10__acyclic K)

/-! ### Collapsing link11_ -/

theorem link11__sorted0 : sortedAll link11_L0 = true := by decide +kernel
theorem link11__chunk0 : validTo 20 link11_L1 link11_L0 link11_S0 = true := by decide +kernel
theorem link11__sorted1 : sortedAll link11_L1 = true := by decide +kernel
theorem link11__chunk1 : validTo 20 link11_L2 link11_L1 link11_S1 = true := by decide +kernel
theorem link11__faces : facesCheck (linkL omegaL 11) link11_L0 = true := by decide +kernel
theorem link11__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link11_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link11__sorted1 link11__chunk1) _ _ link11__sorted0 link11__chunk0

theorem link_acyclic11 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 11)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link11__faces) (link11__acyclic K)

/-! ### Collapsing link12_ -/

theorem link12__sorted0 : sortedAll link12_L0 = true := by decide +kernel
theorem link12__chunk0 : validTo 20 link12_L1 link12_L0 link12_S0 = true := by decide +kernel
theorem link12__sorted1 : sortedAll link12_L1 = true := by decide +kernel
theorem link12__chunk1 : validTo 20 link12_L2 link12_L1 link12_S1 = true := by decide +kernel
theorem link12__faces : facesCheck (linkL omegaL 12) link12_L0 = true := by decide +kernel
theorem link12__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link12_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link12__sorted1 link12__chunk1) _ _ link12__sorted0 link12__chunk0

theorem link_acyclic12 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 12)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link12__faces) (link12__acyclic K)

/-! ### Collapsing link13_ -/

theorem link13__sorted0 : sortedAll link13_L0 = true := by decide +kernel
theorem link13__chunk0 : validTo 20 link13_L1 link13_L0 link13_S0 = true := by decide +kernel
theorem link13__sorted1 : sortedAll link13_L1 = true := by decide +kernel
theorem link13__chunk1 : validTo 20 link13_L2 link13_L1 link13_S1 = true := by decide +kernel
theorem link13__faces : facesCheck (linkL omegaL 13) link13_L0 = true := by decide +kernel
theorem link13__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link13_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link13__sorted1 link13__chunk1) _ _ link13__sorted0 link13__chunk0

theorem link_acyclic13 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 13)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link13__faces) (link13__acyclic K)

/-! ### Collapsing link14_ -/

theorem link14__sorted0 : sortedAll link14_L0 = true := by decide +kernel
theorem link14__chunk0 : validTo 20 link14_L1 link14_L0 link14_S0 = true := by decide +kernel
theorem link14__sorted1 : sortedAll link14_L1 = true := by decide +kernel
theorem link14__chunk1 : validTo 20 link14_L2 link14_L1 link14_S1 = true := by decide +kernel
theorem link14__faces : facesCheck (linkL omegaL 14) link14_L0 = true := by decide +kernel
theorem link14__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link14_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link14__sorted1 link14__chunk1) _ _ link14__sorted0 link14__chunk0

theorem link_acyclic14 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 14)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link14__faces) (link14__acyclic K)

end Stanley05
