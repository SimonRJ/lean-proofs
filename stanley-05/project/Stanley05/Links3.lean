import Stanley05.Links2

namespace Stanley05

/-! ### Collapsing link15_ -/

theorem link15__sorted0 : sortedAll link15_L0 = true := by decide +kernel
theorem link15__chunk0 : validTo 20 link15_L1 link15_L0 link15_S0 = true := by decide +kernel
theorem link15__sorted1 : sortedAll link15_L1 = true := by decide +kernel
theorem link15__chunk1 : validTo 20 link15_L2 link15_L1 link15_S1 = true := by decide +kernel
theorem link15__faces : facesCheck (linkL omegaL 15) link15_L0 = true := by decide +kernel
theorem link15__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link15_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link15__sorted1 link15__chunk1) _ _ link15__sorted0 link15__chunk0

theorem link_acyclic15 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 15)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link15__faces) (link15__acyclic K)

/-! ### Collapsing link16_ -/

theorem link16__sorted0 : sortedAll link16_L0 = true := by decide +kernel
theorem link16__chunk0 : validTo 20 link16_L1 link16_L0 link16_S0 = true := by decide +kernel
theorem link16__sorted1 : sortedAll link16_L1 = true := by decide +kernel
theorem link16__chunk1 : validTo 20 link16_L2 link16_L1 link16_S1 = true := by decide +kernel
theorem link16__faces : facesCheck (linkL omegaL 16) link16_L0 = true := by decide +kernel
theorem link16__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link16_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link16__sorted1 link16__chunk1) _ _ link16__sorted0 link16__chunk0

theorem link_acyclic16 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 16)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link16__faces) (link16__acyclic K)

/-! ### Collapsing link17_ -/

theorem link17__sorted0 : sortedAll link17_L0 = true := by decide +kernel
theorem link17__chunk0 : validTo 20 link17_L1 link17_L0 link17_S0 = true := by decide +kernel
theorem link17__sorted1 : sortedAll link17_L1 = true := by decide +kernel
theorem link17__chunk1 : validTo 20 link17_L2 link17_L1 link17_S1 = true := by decide +kernel
theorem link17__faces : facesCheck (linkL omegaL 17) link17_L0 = true := by decide +kernel
theorem link17__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link17_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link17__sorted1 link17__chunk1) _ _ link17__sorted0 link17__chunk0

theorem link_acyclic17 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 17)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link17__faces) (link17__acyclic K)

/-! ### Collapsing link18_ -/

theorem link18__sorted0 : sortedAll link18_L0 = true := by decide +kernel
theorem link18__chunk0 : validTo 20 link18_L1 link18_L0 link18_S0 = true := by decide +kernel
theorem link18__sorted1 : sortedAll link18_L1 = true := by decide +kernel
theorem link18__chunk1 : validTo 20 link18_L2 link18_L1 link18_S1 = true := by decide +kernel
theorem link18__faces : facesCheck (linkL omegaL 18) link18_L0 = true := by decide +kernel
theorem link18__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link18_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link18__sorted1 link18__chunk1) _ _ link18__sorted0 link18__chunk0

theorem link_acyclic18 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 18)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link18__faces) (link18__acyclic K)

/-! ### Collapsing link19_ -/

theorem link19__sorted0 : sortedAll link19_L0 = true := by decide +kernel
theorem link19__chunk0 : validTo 20 link19_L1 link19_L0 link19_S0 = true := by decide +kernel
theorem link19__sorted1 : sortedAll link19_L1 = true := by decide +kernel
theorem link19__chunk1 : validTo 20 link19_L2 link19_L1 link19_S1 = true := by decide +kernel
theorem link19__faces : facesCheck (linkL omegaL 19) link19_L0 = true := by decide +kernel
theorem link19__acyclic (K : Type*) [CommRing K] :
    Acyclic K 20 (fun F => ∃ l ∈ link19_L0, l.toFinset = F) :=
  acyclic_of_validTo K 20 _ (acyclic_of_validTo K 20 _ (acyclic_nil K 20) _ _ link19__sorted1 link19__chunk1) _ _ link19__sorted0 link19__chunk0

theorem link_acyclic19 (K : Type*) [CommRing K] : Acyclic K 20 (IsFace (link omega 19)) := by
  rw [omega, link_map]; exact acyclic_congr (facesCheck_sound link19__faces) (link19__acyclic K)

theorem link_acyclic (K : Type*) [CommRing K] (v : ℕ) (hv : v < 20) :
    Acyclic K 20 (IsFace (link omega v)) := by
  interval_cases v
  · exact link_acyclic0 K
  · exact link_acyclic1 K
  · exact link_acyclic2 K
  · exact link_acyclic3 K
  · exact link_acyclic4 K
  · exact link_acyclic5 K
  · exact link_acyclic6 K
  · exact link_acyclic7 K
  · exact link_acyclic8 K
  · exact link_acyclic9 K
  · exact link_acyclic10 K
  · exact link_acyclic11 K
  · exact link_acyclic12 K
  · exact link_acyclic13 K
  · exact link_acyclic14 K
  · exact link_acyclic15 K
  · exact link_acyclic16 K
  · exact link_acyclic17 K
  · exact link_acyclic18 K
  · exact link_acyclic19 K

end Stanley05
