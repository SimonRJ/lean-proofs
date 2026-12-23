import Stanley05.Links3

/-!
# Stanley's Problem 5: weights and the final theorem
-/

namespace Stanley05

/-- Ω₃ is 2-fold acyclic over every commutative ring. -/
theorem omega_two_fold (K : Type*) [CommRing K] : TwoFoldAcyclic K 20 omega := by
  refine ⟨omega_acyclic K, fun v hv => link_acyclic K v ?_⟩
  obtain ⟨G, hG, hs⟩ := hv
  simpa using omega_range G hG (hs (Finset.mem_singleton_self v))

/-! ## The weights -/

/-- The code `∑ 2^v` of a face given as a list. -/
def code (l : LFace) : ℕ := (l.map (2 ^ ·)).sum

def yL (l : LFace) : ℤ := if posCodes.contains (code l) then 1 else -1

/-- Weight `+1` on the faces whose code `∑ 2^v` is listed in `posCodes`, `−1`
on every other face. -/
def y (F : Face) : ℤ := if (∑ v ∈ F, 2 ^ v) ∈ posCodes then 1 else -1

theorem code_eq {l : LFace} (hl : l.Nodup) : ∑ v ∈ l.toFinset, 2 ^ v = code l :=
  List.sum_toFinset _ hl

theorem y_eq {l : LFace} (hl : l.Sorted (· < ·)) : y l.toFinset = yL l := by
  unfold y yL
  rw [code_eq hl.nodup]
  simp only [List.contains_iff_mem]

def weightsOK (gs : List LFace) : Bool :=
  gs.all (fun g => g.all fun a => g.all fun b =>
      a == b || decide (0 ≤ yL ((g.filter (fun x => x != a)).filter (fun x => x != b)) +
        yL (g.filter (fun x => x != b)) + yL (g.filter (fun x => x != a)) + yL g))

theorem weightsOK_split (l : List LFace) (h1 : weightsOK (l.take 40) = true)
    (h2 : weightsOK (l.drop 40) = true) : weightsOK l = true := by
  rw [← List.take_append_drop 40 l]
  simp only [weightsOK, List.all_append, Bool.and_eq_true] at *
  exact ⟨h1, h2⟩

theorem weights0 : weightsOK ((omegaL0).take 40) = true := by decide +kernel
theorem weights1 : weightsOK (((omegaL0).drop 40).take 40) = true := by decide +kernel
theorem weights2 : weightsOK ((((omegaL0).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights3 : weightsOK (((((omegaL0).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights4 : weightsOK ((((((omegaL0).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights5 : weightsOK (((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights6 : weightsOK ((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights7 : weightsOK (((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights8 : weightsOK ((((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights9 : weightsOK (((((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights10 : weightsOK ((((((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights11 : weightsOK (((((((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights12 : weightsOK ((((((((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).take 40) = true := by decide +kernel
theorem weights_rest : weightsOK ((((((((((((((omegaL0).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40).drop 40) = true := by decide +kernel

theorem weights_check : weightsOK omegaL0 = true := by
  exact weightsOK_split _ weights0 (weightsOK_split _ weights1 (weightsOK_split _ weights2 (weightsOK_split _ weights3 (weightsOK_split _ weights4 (weightsOK_split _ weights5 (weightsOK_split _ weights6 (weightsOK_split _ weights7 (weightsOK_split _ weights8 (weightsOK_split _ weights9 (weightsOK_split _ weights10 (weightsOK_split _ weights11 (weightsOK_split _ weights12 (weights_rest)))))))))))))

theorem codes_chain : (omegaL0.map code).Chain' (· < ·) := by decide +kernel
theorem weights_sum : (omegaL0.map yL).sum = -2 := by decide +kernel

/-- The faces of Ω₃ as a finite set. -/
def omegaFaces : Finset Face := (omegaL0.map List.toFinset).toFinset

theorem mem_omegaFaces (H : Face) : H ∈ omegaFaces ↔ IsFace omega H := by
  rw [omegaFaces, List.mem_toFinset, List.mem_map]
  exact facesCheck_sound omega_faces H

theorem faces_sorted : ∀ l ∈ omegaL0, l.Sorted (· < ·) := by
  simpa [sortedAll] using omega_sorted0

theorem weights_interval : ∀ G ∈ omegaFaces, ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
    0 ≤ y ((G.erase a).erase b) + y (G.erase b) + y (G.erase a) + y G := by
  intro G hG a ha b hb hab
  rw [omegaFaces, List.mem_toFinset, List.mem_map] at hG
  obtain ⟨g, hg, rfl⟩ := hG
  have hsg := faces_sorted g hg
  have hw := weights_check
  unfold weightsOK at hw
  have h := List.all_eq_true.mp hw g hg
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_toFinset.mp ha)) b
    (List.mem_toFinset.mp hb)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  rcases h2 with e | h2
  · exact absurd e hab
  · rw [← toFinset_filter_ne, ← toFinset_filter_ne, ← toFinset_filter_ne,
      y_eq ((hsg.filter _).filter _), y_eq (hsg.filter _), y_eq (hsg.filter _), y_eq hsg]
    exact h2

theorem weights_total : ∑ H ∈ omegaFaces, y H < 0 := by
  have hcodes : (omegaL0.map code).Nodup :=
    (List.chain'_iff_pairwise.mp codes_chain).nodup
  have hmap : omegaL0.map code = (omegaL0.map List.toFinset).map (fun F => ∑ v ∈ F, 2 ^ v) := by
    rw [List.map_map]
    exact List.map_congr_left fun l hl => (code_eq (faces_sorted l hl).nodup).symm
  have hnd : (omegaL0.map List.toFinset).Nodup := by
    rw [hmap] at hcodes; exact hcodes.of_map _
  rw [omegaFaces, List.sum_toFinset _ hnd, List.map_map]
  have : (omegaL0.map (y ∘ List.toFinset)) = omegaL0.map yL :=
    List.map_congr_left fun l hl => y_eq (faces_sorted l hl)
  rw [this, weights_sum]; norm_num

/-- Ω₃ has no partition into Boolean intervals of rank two. -/
theorem no_rank_two_partition : ∀ P, ¬ RankTwoPartition omega P :=
  no_partition omega omegaFaces mem_omegaFaces y weights_interval weights_total

/-- Negative answer to Stanley's Problem 5 (k = 2), over every commutative ring. -/
theorem disproof (K : Type*) [CommRing K] : ¬ Problem5 K := by
  intro h
  obtain ⟨P, hP, -⟩ := h 20 omega omega_range (omega_two_fold K)
  exact no_rank_two_partition P hP

#print axioms disproof

end Stanley05
