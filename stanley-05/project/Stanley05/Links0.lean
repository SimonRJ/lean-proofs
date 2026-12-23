import Stanley05.Omega

namespace Stanley05

/-! ### Collapsing link0_ -/

theorem link0__sorted0 : sortedAll link0_L0 = true := by decide +kernel
theorem link0__chunk0 : validTo 20 link0_L1 link0_L0 link0_S0 = true := by decide +kernel
theorem link0__sorted1 : sortedAll link0_L1 = true := by decide +kernel
theorem link0__chunk1 : validTo 20 link0_L2 link0_L1 link0_S1 = true := by decide +kernel
theorem link0__sorted2 : sortedAll link0_L2 = true := by decide +kernel
theorem link0__chunk2 : validTo 20 link0_L3 link0_L2 link0_S2 = true := by decide +kernel
theorem link0__faces : facesCheck (linkL omegaL 0) link0_L0 = true := by decide +kernel
theorem link0__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link0_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link0__sorted2 link0__chunk2) _ _ link0__sorted1 link0__chunk1) _ _ link0__sorted0 link0__chunk0

theorem link_acyclic0 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 0)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link0__faces) (link0__acyclic K)

/-! ### Collapsing link1_ -/

theorem link1__sorted0 : sortedAll link1_L0 = true := by decide +kernel
theorem link1__chunk0 : validTo 20 link1_L1 link1_L0 link1_S0 = true := by decide +kernel
theorem link1__sorted1 : sortedAll link1_L1 = true := by decide +kernel
theorem link1__chunk1 : validTo 20 link1_L2 link1_L1 link1_S1 = true := by decide +kernel
theorem link1__sorted2 : sortedAll link1_L2 = true := by decide +kernel
theorem link1__chunk2 : validTo 20 link1_L3 link1_L2 link1_S2 = true := by decide +kernel
theorem link1__sorted3 : sortedAll link1_L3 = true := by decide +kernel
theorem link1__chunk3 : validTo 20 link1_L4 link1_L3 link1_S3 = true := by decide +kernel
theorem link1__sorted4 : sortedAll link1_L4 = true := by decide +kernel
theorem link1__chunk4 : validTo 20 link1_L5 link1_L4 link1_S4 = true := by decide +kernel
theorem link1__faces : facesCheck (linkL omegaL 1) link1_L0 = true := by decide +kernel
theorem link1__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link1_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link1__sorted4 link1__chunk4) _ _ link1__sorted3 link1__chunk3) _ _ link1__sorted2 link1__chunk2) _ _ link1__sorted1 link1__chunk1) _ _ link1__sorted0 link1__chunk0

theorem link_acyclic1 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 1)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link1__faces) (link1__acyclic K)

/-! ### Collapsing link2_ -/

theorem link2__sorted0 : sortedAll link2_L0 = true := by decide +kernel
theorem link2__chunk0 : validTo 20 link2_L1 link2_L0 link2_S0 = true := by decide +kernel
theorem link2__sorted1 : sortedAll link2_L1 = true := by decide +kernel
theorem link2__chunk1 : validTo 20 link2_L2 link2_L1 link2_S1 = true := by decide +kernel
theorem link2__sorted2 : sortedAll link2_L2 = true := by decide +kernel
theorem link2__chunk2 : validTo 20 link2_L3 link2_L2 link2_S2 = true := by decide +kernel
theorem link2__sorted3 : sortedAll link2_L3 = true := by decide +kernel
theorem link2__chunk3 : validTo 20 link2_L4 link2_L3 link2_S3 = true := by decide +kernel
theorem link2__sorted4 : sortedAll link2_L4 = true := by decide +kernel
theorem link2__chunk4 : validTo 20 link2_L5 link2_L4 link2_S4 = true := by decide +kernel
theorem link2__faces : facesCheck (linkL omegaL 2) link2_L0 = true := by decide +kernel
theorem link2__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link2_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link2__sorted4 link2__chunk4) _ _ link2__sorted3 link2__chunk3) _ _ link2__sorted2 link2__chunk2) _ _ link2__sorted1 link2__chunk1) _ _ link2__sorted0 link2__chunk0

theorem link_acyclic2 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 2)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link2__faces) (link2__acyclic K)

/-! ### Collapsing link3_ -/

theorem link3__sorted0 : sortedAll link3_L0 = true := by decide +kernel
theorem link3__chunk0 : validTo 20 link3_L1 link3_L0 link3_S0 = true := by decide +kernel
theorem link3__sorted1 : sortedAll link3_L1 = true := by decide +kernel
theorem link3__chunk1 : validTo 20 link3_L2 link3_L1 link3_S1 = true := by decide +kernel
theorem link3__sorted2 : sortedAll link3_L2 = true := by decide +kernel
theorem link3__chunk2 : validTo 20 link3_L3 link3_L2 link3_S2 = true := by decide +kernel
theorem link3__faces : facesCheck (linkL omegaL 3) link3_L0 = true := by decide +kernel
theorem link3__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link3_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link3__sorted2 link3__chunk2) _ _ link3__sorted1 link3__chunk1) _ _ link3__sorted0 link3__chunk0

theorem link_acyclic3 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 3)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link3__faces) (link3__acyclic K)

/-! ### Collapsing link4_ -/

theorem link4__sorted0 : sortedAll link4_L0 = true := by decide +kernel
theorem link4__chunk0 : validTo 20 link4_L1 link4_L0 link4_S0 = true := by decide +kernel
theorem link4__sorted1 : sortedAll link4_L1 = true := by decide +kernel
theorem link4__chunk1 : validTo 20 link4_L2 link4_L1 link4_S1 = true := by decide +kernel
theorem link4__sorted2 : sortedAll link4_L2 = true := by decide +kernel
theorem link4__chunk2 : validTo 20 link4_L3 link4_L2 link4_S2 = true := by decide +kernel
theorem link4__faces : facesCheck (linkL omegaL 4) link4_L0 = true := by decide +kernel
theorem link4__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link4_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link4__sorted2 link4__chunk2) _ _ link4__sorted1 link4__chunk1) _ _ link4__sorted0 link4__chunk0

theorem link_acyclic4 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 4)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link4__faces) (link4__acyclic K)

end Stanley05
