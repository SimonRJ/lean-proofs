import Stanley05.Links0

namespace Stanley05

/-! ### Collapsing link5_ -/

theorem link5__sorted0 : sortedAll link5_L0 = true := by decide +kernel
theorem link5__chunk0 : validTo 20 link5_L1 link5_L0 link5_S0 = true := by decide +kernel
theorem link5__sorted1 : sortedAll link5_L1 = true := by decide +kernel
theorem link5__chunk1 : validTo 20 link5_L2 link5_L1 link5_S1 = true := by decide +kernel
theorem link5__sorted2 : sortedAll link5_L2 = true := by decide +kernel
theorem link5__chunk2 : validTo 20 link5_L3 link5_L2 link5_S2 = true := by decide +kernel
theorem link5__sorted3 : sortedAll link5_L3 = true := by decide +kernel
theorem link5__chunk3 : validTo 20 link5_L4 link5_L3 link5_S3 = true := by decide +kernel
theorem link5__faces : facesCheck (linkL omegaL 5) link5_L0 = true := by decide +kernel
theorem link5__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link5_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link5__sorted3 link5__chunk3) _ _ link5__sorted2 link5__chunk2) _ _ link5__sorted1 link5__chunk1) _ _ link5__sorted0 link5__chunk0

theorem link_acyclic5 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 5)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link5__faces) (link5__acyclic K)

/-! ### Collapsing link6_ -/

theorem link6__sorted0 : sortedAll link6_L0 = true := by decide +kernel
theorem link6__chunk0 : validTo 20 link6_L1 link6_L0 link6_S0 = true := by decide +kernel
theorem link6__sorted1 : sortedAll link6_L1 = true := by decide +kernel
theorem link6__chunk1 : validTo 20 link6_L2 link6_L1 link6_S1 = true := by decide +kernel
theorem link6__sorted2 : sortedAll link6_L2 = true := by decide +kernel
theorem link6__chunk2 : validTo 20 link6_L3 link6_L2 link6_S2 = true := by decide +kernel
theorem link6__sorted3 : sortedAll link6_L3 = true := by decide +kernel
theorem link6__chunk3 : validTo 20 link6_L4 link6_L3 link6_S3 = true := by decide +kernel
theorem link6__faces : facesCheck (linkL omegaL 6) link6_L0 = true := by decide +kernel
theorem link6__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link6_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link6__sorted3 link6__chunk3) _ _ link6__sorted2 link6__chunk2) _ _ link6__sorted1 link6__chunk1) _ _ link6__sorted0 link6__chunk0

theorem link_acyclic6 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 6)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link6__faces) (link6__acyclic K)

/-! ### Collapsing link7_ -/

theorem link7__sorted0 : sortedAll link7_L0 = true := by decide +kernel
theorem link7__chunk0 : validTo 20 link7_L1 link7_L0 link7_S0 = true := by decide +kernel
theorem link7__sorted1 : sortedAll link7_L1 = true := by decide +kernel
theorem link7__chunk1 : validTo 20 link7_L2 link7_L1 link7_S1 = true := by decide +kernel
theorem link7__sorted2 : sortedAll link7_L2 = true := by decide +kernel
theorem link7__chunk2 : validTo 20 link7_L3 link7_L2 link7_S2 = true := by decide +kernel
theorem link7__faces : facesCheck (linkL omegaL 7) link7_L0 = true := by decide +kernel
theorem link7__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link7_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link7__sorted2 link7__chunk2) _ _ link7__sorted1 link7__chunk1) _ _ link7__sorted0 link7__chunk0

theorem link_acyclic7 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 7)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link7__faces) (link7__acyclic K)

/-! ### Collapsing link8_ -/

theorem link8__sorted0 : sortedAll link8_L0 = true := by decide +kernel
theorem link8__chunk0 : validTo 20 link8_L1 link8_L0 link8_S0 = true := by decide +kernel
theorem link8__sorted1 : sortedAll link8_L1 = true := by decide +kernel
theorem link8__chunk1 : validTo 20 link8_L2 link8_L1 link8_S1 = true := by decide +kernel
theorem link8__faces : facesCheck (linkL omegaL 8) link8_L0 = true := by decide +kernel
theorem link8__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link8_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link8__sorted1 link8__chunk1) _ _ link8__sorted0 link8__chunk0

theorem link_acyclic8 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 8)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link8__faces) (link8__acyclic K)

/-! ### Collapsing link9_ -/

theorem link9__sorted0 : sortedAll link9_L0 = true := by decide +kernel
theorem link9__chunk0 : validTo 20 link9_L1 link9_L0 link9_S0 = true := by decide +kernel
theorem link9__sorted1 : sortedAll link9_L1 = true := by decide +kernel
theorem link9__chunk1 : validTo 20 link9_L2 link9_L1 link9_S1 = true := by decide +kernel
theorem link9__faces : facesCheck (linkL omegaL 9) link9_L0 = true := by decide +kernel
theorem link9__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link9_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link9__sorted1 link9__chunk1) _ _ link9__sorted0 link9__chunk0

theorem link_acyclic9 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 9)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link9__faces) (link9__acyclic K)

end Stanley05
