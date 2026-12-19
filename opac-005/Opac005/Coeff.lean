module

public import Opac005.Kernel

@[expose] public section

/-!
# Lattice weight coefficients

For a sign tuple `ε : Fin 5 → ℤ` (each `±1`) and constant `C`, the
coefficient of `u^j q^E` in `u^C (∏_r Θ_{ε_r}) / D(q)^r` is `coeffSign`.
For a lattice point `x` this is `wCoeff r x E j`, with `ε = x.eps` and
`C = x.C`.  The paired difference under the involution `ι` is
nonnegative by the theta kernel estimates.
-/

namespace Opac005

open Classical

theorem epsOf_eq_one_or_neg_one (s : ℤ) (r : ℕ) :
    epsOf s r = 1 ∨ epsOf s r = -1 := by
  unfold epsOf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Lattice.eps_eq_one_or_neg_one (x : Lattice) (r : Fin 5) :
    x.eps r = 1 ∨ x.eps r = -1 :=
  epsOf_eq_one_or_neg_one _ _

/-- Coefficient of `u^j q^E` in `u^C (∏_r Θ_{ε_r}) / D^r`, with theta
indices summed over the box `[-B, B]^5`. -/
noncomputable def coeffSignB (r : ℕ) (ε : Fin 5 → ℤ) (C E j B : ℤ) : ℤ :=
  ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 ↦ Finset.Icc (-B) B),
    if (∑ s : Fin 5, a s) + C = j
    then fPow r (E - ∑ s : Fin 5, thetaExp (ε s) (a s))
    else 0

/-- Coefficient of `u^j q^E` in `u^C (∏_r Θ_{ε_r}) / D^r`. -/
noncomputable def coeffSign (r : ℕ) (ε : Fin 5 → ℤ) (C E j : ℤ) : ℤ :=
  coeffSignB r ε C E j ((E.natAbs : ℤ) + 2)

/-- Coefficient of `u^j q^E` in `W_x / D^r` for a lattice point `x`. -/
noncomputable def wCoeff (r : ℕ) (x : Lattice) (E j : ℤ) : ℤ :=
  coeffSign r x.eps x.C E j

theorem coeffSignB_nonneg (r : ℕ) (ε : Fin 5 → ℤ) (C E j B : ℤ) :
    0 ≤ coeffSignB r ε C E j B := by
  unfold coeffSignB
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact fPow_nonneg r _
  · exact le_rfl

theorem coeffSign_nonneg (r : ℕ) (ε : Fin 5 → ℤ) (C E j : ℤ) :
    0 ≤ coeffSign r ε C E j :=
  coeffSignB_nonneg r ε C E j _

theorem wCoeff_nonneg (r : ℕ) (x : Lattice) (E j : ℤ) :
    0 ≤ wCoeff r x E j :=
  coeffSign_nonneg r x.eps x.C E j

theorem coeffSignB_eq_zero_of_neg {r : ℕ} {ε : Fin 5 → ℤ} {C E j B : ℤ}
    (hE : E < 0) (hε : ∀ s, ε s = 1 ∨ ε s = -1) :
    coeffSignB r ε C E j B = 0 := by
  unfold coeffSignB
  apply Finset.sum_eq_zero
  intro a _
  split_ifs with h
  · apply fPow_eq_zero_of_neg
    have hsum : 0 ≤ ∑ s : Fin 5, thetaExp (ε s) (a s) :=
      Finset.sum_nonneg fun s _ ↦ thetaExp_nonneg (hε s) (a s)
    omega
  · rfl

theorem coeffSign_eq_zero_of_neg {r : ℕ} {ε : Fin 5 → ℤ} {C E j : ℤ}
    (hE : E < 0) (hε : ∀ s, ε s = 1 ∨ ε s = -1) :
    coeffSign r ε C E j = 0 :=
  coeffSignB_eq_zero_of_neg hE hε

theorem wCoeff_eq_zero_of_neg {r : ℕ} {x : Lattice} {E j : ℤ}
    (hE : E < 0) : wCoeff r x E j = 0 :=
  coeffSign_eq_zero_of_neg hE x.eps_eq_one_or_neg_one

/-- Enlarging the box does not change the coefficient, once `B ≥ E`. -/
theorem coeffSignB_eq_of_le {r : ℕ} {ε : Fin 5 → ℤ} {C E j B B' : ℤ}
    (hε : ∀ s, ε s = 1 ∨ ε s = -1) (hB : E ≤ B) (hBB : B ≤ B') :
    coeffSignB r ε C E j B' = coeffSignB r ε C E j B := by
  unfold coeffSignB
  symm
  apply Finset.sum_subset
  · intro a ha
    rw [Fintype.mem_piFinset] at ha ⊢
    intro s
    have := ha s
    simp only [Finset.mem_Icc] at this ⊢
    omega
  · intro a ha ha'
    rw [Fintype.mem_piFinset] at ha ha'
    push Not at ha'
    obtain ⟨s, hs⟩ := ha'
    have hsB : B < |a s| := by
      by_contra hcon
      push Not at hcon
      apply hs
      simp only [Finset.mem_Icc]
      have h1 := abs_le.mp hcon
      omega
    split_ifs with h
    · apply fPow_eq_zero_of_neg
      have hexp : |a s| ≤ thetaExp (ε s) (a s) :=
        abs_le_thetaExp (hε s) (a s)
      have hsum : thetaExp (ε s) (a s)
          ≤ ∑ t : Fin 5, thetaExp (ε t) (a t) :=
        Finset.single_le_sum
          (fun t _ ↦ thetaExp_nonneg (hε t) (a t)) (Finset.mem_univ s)
      omega
    · rfl

theorem coeffSign_eq_coeffSignB {r : ℕ} {ε : Fin 5 → ℤ} {C E j B : ℤ}
    (hε : ∀ s, ε s = 1 ∨ ε s = -1) (hB : E ≤ B) (hB0 : 0 ≤ B) :
    coeffSign r ε C E j = coeffSignB r ε C E j B := by
  have hE' : E ≤ (E.natAbs : ℤ) + 2 := by
    have h1 : E ≤ E.natAbs := Int.le_natAbs
    omega
  unfold coeffSign
  by_cases h : B ≤ (E.natAbs : ℤ) + 2
  · exact coeffSignB_eq_of_le (B := B) (B' := ((E.natAbs : ℤ) + 2)) hε hB h
  · have h' : (E.natAbs : ℤ) + 2 ≤ B := by omega
    exact (coeffSignB_eq_of_le (B := ((E.natAbs : ℤ) + 2)) (B' := B)
      hε hE' h').symm

/-- A permutation of `Fin 5` carrying one sign tuple to another with the
same number of negative signs. -/
theorem exists_perm_sign {ε δ : Fin 5 → ℤ}
    (hε : ∀ s, ε s = 1 ∨ ε s = -1) (hδ : ∀ s, δ s = 1 ∨ δ s = -1)
    (hcard : (Finset.univ.filter (fun s : Fin 5 ↦ ε s = -1)).card
      = (Finset.univ.filter (fun s : Fin 5 ↦ δ s = -1)).card) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ s, δ s = ε (σ s) := by
  have hcompl : (Finset.univ.filter (fun s : Fin 5 ↦ ¬δ s = -1)).card
      = (Finset.univ.filter (fun s : Fin 5 ↦ ¬ε s = -1)).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5))) (p := fun s ↦ δ s = -1)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5))) (p := fun s ↦ ε s = -1)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  let e : {s : Fin 5 // δ s = -1} ≃ {s : Fin 5 // ε s = -1} :=
    (Equiv.subtypeEquivRight (fun s ↦ by simp)).trans
      ((Finset.equivOfCardEq hcard.symm).trans
        (Equiv.subtypeEquivRight (fun s ↦ by simp)))
  let f : {s : Fin 5 // ¬δ s = -1} ≃ {s : Fin 5 // ¬ε s = -1} :=
    (Equiv.subtypeEquivRight (fun s ↦ by simp)).trans
      ((Finset.equivOfCardEq hcompl).trans
        (Equiv.subtypeEquivRight (fun s ↦ by simp)))
  let σ : Equiv.Perm (Fin 5) := {
    toFun := fun s ↦ if h : δ s = -1 then (e ⟨s, h⟩ : Fin 5) else (f ⟨s, h⟩ : Fin 5)
    invFun := fun s ↦ if h : ε s = -1 then (e.symm ⟨s, h⟩ : Fin 5)
      else (f.symm ⟨s, h⟩ : Fin 5)
    left_inv := fun s ↦ by
      by_cases h : δ s = -1
      · have h1 : ε (e ⟨s, h⟩ : Fin 5) = -1 := (e ⟨s, h⟩).2
        dsimp only
        rw [dif_pos h, dif_pos h1]
        have h2 : (⟨(e ⟨s, h⟩ : Fin 5), h1⟩ : {s : Fin 5 // ε s = -1})
            = e ⟨s, h⟩ := Subtype.ext rfl
        rw [h2]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨s, h⟩)
      · have h1 : ¬ε (f ⟨s, h⟩ : Fin 5) = -1 := (f ⟨s, h⟩).2
        dsimp only
        rw [dif_neg h, dif_neg h1]
        have h2 : (⟨(f ⟨s, h⟩ : Fin 5), h1⟩ : {s : Fin 5 // ¬ε s = -1})
            = f ⟨s, h⟩ := Subtype.ext rfl
        rw [h2]
        exact congrArg Subtype.val (f.symm_apply_apply ⟨s, h⟩)
    right_inv := fun s ↦ by
      by_cases h : ε s = -1
      · have h1 : δ (e.symm ⟨s, h⟩ : Fin 5) = -1 := (e.symm ⟨s, h⟩).2
        dsimp only
        rw [dif_pos h, dif_pos h1]
        have h2 : (⟨(e.symm ⟨s, h⟩ : Fin 5), h1⟩ : {s : Fin 5 // δ s = -1})
            = e.symm ⟨s, h⟩ := Subtype.ext rfl
        rw [h2]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨s, h⟩)
      · have h1 : ¬δ (f.symm ⟨s, h⟩ : Fin 5) = -1 := (f.symm ⟨s, h⟩).2
        dsimp only
        rw [dif_neg h, dif_neg h1]
        have h2 : (⟨(f.symm ⟨s, h⟩ : Fin 5), h1⟩ : {s : Fin 5 // ¬δ s = -1})
            = f.symm ⟨s, h⟩ := Subtype.ext rfl
        rw [h2]
        exact congrArg Subtype.val (f.apply_symm_apply ⟨s, h⟩) }
  refine ⟨σ, ?_⟩
  intro s
  by_cases h : δ s = -1
  · have h1 : σ s = (e ⟨s, h⟩ : Fin 5) := dif_pos h
    rw [h1, h]
    exact ((e ⟨s, h⟩).2).symm
  · have h1 : σ s = (f ⟨s, h⟩ : Fin 5) := dif_neg h
    rw [h1]
    have h2 : ¬ε (f ⟨s, h⟩ : Fin 5) = -1 := (f ⟨s, h⟩).2
    rcases hδ s with h3 | h3
    · rcases hε (f ⟨s, h⟩ : Fin 5) with h4 | h4
      · rw [h3, h4]
      · exact absurd h4 h2
    · exact absurd h3 h

/-- `coeffSign` depends on the sign tuple only through the number of
negative signs. -/
theorem coeffSign_eq_of_card_filter {r : ℕ} {ε δ : Fin 5 → ℤ} {C E j : ℤ}
    (hε : ∀ s, ε s = 1 ∨ ε s = -1) (hδ : ∀ s, δ s = 1 ∨ δ s = -1)
    (hcard : (Finset.univ.filter (fun s : Fin 5 ↦ ε s = -1)).card
      = (Finset.univ.filter (fun s : Fin 5 ↦ δ s = -1)).card) :
    coeffSign r δ C E j = coeffSign r ε C E j := by
  obtain ⟨σ, hσ⟩ := exists_perm_sign hε hδ hcard
  unfold coeffSign coeffSignB
  symm
  apply Finset.sum_bij (fun a _ ↦ fun s ↦ a (σ s))
  · intro a ha
    rw [Fintype.mem_piFinset] at ha ⊢
    intro s
    exact ha (σ s)
  · intro a _ b _ h
    funext s
    have h1 := congrFun h (σ.symm s)
    simpa using h1
  · intro b hb
    refine ⟨fun s ↦ b (σ.symm s), ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hb ⊢
      intro s
      exact hb (σ.symm s)
    · funext s
      simp only []
      rw [Equiv.symm_apply_apply]
  · intro a _
    have hsum : ∑ s : Fin 5, a (σ s) = ∑ s : Fin 5, a s :=
      Equiv.sum_comp σ a
    have hexp : ∑ s : Fin 5, thetaExp (δ s) (a (σ s))
        = ∑ s : Fin 5, thetaExp (ε s) (a s) := by
      have h1 : ∀ s : Fin 5, thetaExp (δ s) (a (σ s))
          = thetaExp (ε (σ s)) (a (σ s)) := by
        intro s
        rw [hσ s]
      rw [Finset.sum_congr rfl (fun s _ ↦ h1 s)]
      exact Equiv.sum_comp σ (fun s ↦ thetaExp (ε s) (a s))
    rw [hsum, hexp]

theorem Lattice.k_eq_card_filter (x : Lattice) :
    x.k = (Finset.univ.filter (fun s : Fin 5 ↦ x.eps s = -1)).card := by
  unfold Lattice.k negCount Lattice.eps
  rfl

/-- `wCoeff` depends on the lattice point only through `k` and `C`. -/
theorem wCoeff_eq_of_k_C {r : ℕ} {x y : Lattice} {E j : ℤ}
    (hk : x.k = y.k) (hC : x.C = y.C) :
    wCoeff r x E j = wCoeff r y E j := by
  unfold wCoeff
  rw [hC]
  apply coeffSign_eq_of_card_filter y.eps_eq_one_or_neg_one
    x.eps_eq_one_or_neg_one
  rw [← y.k_eq_card_filter, ← x.k_eq_card_filter, hk]

theorem wCoeff_rho (r : ℕ) (x : Lattice) (E j : ℤ) :
    wCoeff r x.rho E j = wCoeff r x E j :=
  wCoeff_eq_of_k_C x.k_rho x.C_rho

theorem Lattice.k_eq_sum_indicator (x : Lattice) :
    x.k = ∑ r : Fin 5, (if x.eps r = -1 then 1 else 0) := by
  unfold Lattice.k negCount Lattice.eps
  rw [← Finset.sum_filter]
  simp

/-- Grouping the five theta indices by the three "other" runners
`0, 2, 4`, leaving a pair coefficient for runners `1, 3`. -/
theorem coeffSignB_two_group {ε : Fin 5 → ℤ} {C E j B : ℤ}
    (hε : ∀ s, ε s = 1 ∨ ε s = -1) (hB : E ≤ B) (hB0 : 0 ≤ B) :
    coeffSignB 2 ε C E j B
      = ∑ a0 ∈ Finset.Icc (-B) B, ∑ a2 ∈ Finset.Icc (-B) B,
          ∑ a4 ∈ Finset.Icc (-B) B,
            pairCoeff (ε 1) (ε 3)
              (E - (thetaExp (ε 0) a0 + thetaExp (ε 2) a2
                + thetaExp (ε 4) a4))
              (j - C - (a0 + a2 + a4)) B := by
  have hnested : coeffSignB 2 ε C E j B
      = ∑ a0 ∈ Finset.Icc (-B) B, ∑ a2 ∈ Finset.Icc (-B) B,
          ∑ a4 ∈ Finset.Icc (-B) B, ∑ a1 ∈ Finset.Icc (-B) B,
            ∑ a3 ∈ Finset.Icc (-B) B,
              if a0 + a1 + a2 + a3 + a4 + C = j
              then fPow 2 (E - (thetaExp (ε 0) a0 + thetaExp (ε 1) a1
                + thetaExp (ε 2) a2 + thetaExp (ε 3) a3
                + thetaExp (ε 4) a4))
              else 0 := by
    unfold coeffSignB
    have hbij : (∑ a ∈ Fintype.piFinset
          (fun _ : Fin 5 ↦ Finset.Icc (-B) B),
          if (∑ s : Fin 5, a s) + C = j
          then fPow 2 (E - ∑ s : Fin 5, thetaExp (ε s) (a s)) else 0)
        = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ×ˢ
              Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
            if p.1 + p.2.2.2.1 + p.2.1 + p.2.2.2.2 + p.2.2.1 + C = j
            then fPow 2 (E - (thetaExp (ε 0) p.1
              + thetaExp (ε 1) p.2.2.2.1 + thetaExp (ε 2) p.2.1
              + thetaExp (ε 3) p.2.2.2.2 + thetaExp (ε 4) p.2.2.1))
            else 0 := by
      apply Finset.sum_bij (fun a _ ↦ (a 0, a 2, a 4, a 1, a 3))
      · intro a ha
        rw [Fintype.mem_piFinset] at ha
        simp only [Finset.mem_product]
        exact ⟨ha 0, ha 2, ha 4, ha 1, ha 3⟩
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        funext s
        fin_cases s
        · exact h.1
        · exact h.2.2.2.1
        · exact h.2.1
        · exact h.2.2.2.2
        · exact h.2.2.1
      · intro p hp
        simp only [Finset.mem_product] at hp
        refine ⟨![p.1, p.2.2.2.1, p.2.1, p.2.2.2.2, p.2.2.1], ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro s
          fin_cases s
          · simpa using hp.1
          · simpa using hp.2.2.2.1
          · simpa using hp.2.1
          · simpa using hp.2.2.2.2
          · simpa using hp.2.2.1
        · rfl
      · intro a _
        rw [Fin.sum_univ_five, Fin.sum_univ_five]
    rw [hbij]
    simp only [Finset.sum_product]
  rw [hnested]
  apply Finset.sum_congr rfl
  intro a0 _
  apply Finset.sum_congr rfl
  intro a2 _
  apply Finset.sum_congr rfl
  intro a4 _
  unfold pairCoeff
  apply Finset.sum_congr rfl
  intro a1 ha1
  by_cases ha3 : j - C - (a0 + a2 + a4) - a1 ∈ Finset.Icc (-B) B
  · rw [Finset.sum_eq_single (j - C - (a0 + a2 + a4) - a1)]
    · have hcond : a0 + a1 + a2 + (j - C - (a0 + a2 + a4) - a1) + a4 + C
          = j := by ring
      rw [if_pos hcond]
      congr 1
      ring
    · intro a3 _ ha3ne
      rw [if_neg]
      intro hcond
      apply ha3ne
      omega
    · intro hcon
      exact absurd ha3 hcon
  · have hpair_zero : fPow 2 (E - (thetaExp (ε 0) a0
          + thetaExp (ε 2) a2 + thetaExp (ε 4) a4)
        - thetaExp (ε 1) a1
        - thetaExp (ε 3) (j - C - (a0 + a2 + a4) - a1)) = 0 := by
      apply fPow_eq_zero_of_neg
      have hBlt : B < |j - C - (a0 + a2 + a4) - a1| := by
        by_contra hcon
        push Not at hcon
        apply ha3
        simp only [Finset.mem_Icc]
        have h1 := abs_le.mp hcon
        omega
      have hexp3 : |j - C - (a0 + a2 + a4) - a1|
          ≤ thetaExp (ε 3) (j - C - (a0 + a2 + a4) - a1) :=
        abs_le_thetaExp (hε 3) _
      have hexp_nonneg : 0 ≤ thetaExp (ε 0) a0 + thetaExp (ε 2) a2
          + thetaExp (ε 4) a4 + thetaExp (ε 1) a1 := by
        have h0 := thetaExp_nonneg (hε 0) a0
        have h1 := thetaExp_nonneg (hε 1) a1
        have h2 := thetaExp_nonneg (hε 2) a2
        have h4 := thetaExp_nonneg (hε 4) a4
        omega
      omega
    rw [hpair_zero]
    apply Finset.sum_eq_zero
    intro a3 ha3mem
    rw [if_neg]
    intro hcond
    apply ha3
    have : j - C - (a0 + a2 + a4) - a1 = a3 := by omega
    rw [this]
    exact ha3mem

/-- Change in `k` under the involution for odd `x₄`. -/
theorem Lattice.k_iota_of_odd {x : Lattice} (hx : Odd x.x4) :
    (x.eps 1 = 1 ∧ x.iota.k = x.k + 2)
      ∨ (x.eps 1 = -1 ∧ x.k = x.iota.k + 2) := by
  have h13 : x.eps 3 = x.eps 1 := (x.eps_one_eq_eps_three_of_odd hx).symm
  have hi0 : x.iota.eps 0 = x.eps 0 :=
    x.eps_iota_other_of_odd hx (by norm_num)
  have hi2 : x.iota.eps 2 = x.eps 2 :=
    x.eps_iota_other_of_odd hx (by norm_num)
  have hi4 : x.iota.eps 4 = x.eps 4 :=
    x.eps_iota_other_of_odd hx (by norm_num)
  have hi1 : x.iota.eps 1 = -x.eps 1 := x.eps_iota_one_of_odd hx
  have hi3 : x.iota.eps 3 = -x.eps 3 := x.eps_iota_three_of_odd hx
  rw [x.k_eq_sum_indicator, x.iota.k_eq_sum_indicator,
    Fin.sum_univ_five, Fin.sum_univ_five, hi0, hi1, hi2, hi3, hi4, h13]
  rcases x.eps_eq_one_or_neg_one 1 with hσ | hσ <;>
    rcases x.eps_eq_one_or_neg_one 0 with h0 | h0 <;>
    rcases x.eps_eq_one_or_neg_one 2 with h2 | h2 <;>
    rcases x.eps_eq_one_or_neg_one 4 with h4 | h4 <;>
    simp [hσ, h0, h2, h4]

/-- The paired difference `W_x/D² - q^{x₄} W_{ιx}/D²` is coefficientwise
nonnegative for `x₄ > 0`. -/
theorem wCoeff_sub_iota_nonneg {x : Lattice} (hx : 0 < x.x4)
    (E j : ℤ) :
    0 ≤ wCoeff 2 x E j - wCoeff 2 x.iota (E - x.x4) j := by
  set B : ℤ := |E| + 1 with hBdef
  have hB : E ≤ B := by
    have h1 : E ≤ |E| := le_abs_self E
    omega
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ |E| := abs_nonneg E
    omega
  have hBx : E - x.x4 ≤ B := by omega
  have hx_eq : wCoeff 2 x E j = coeffSignB 2 x.eps x.C E j B :=
    coeffSign_eq_coeffSignB x.eps_eq_one_or_neg_one hB hB0
  have hi_eq : wCoeff 2 x.iota (E - x.x4) j
      = coeffSignB 2 x.iota.eps x.iota.C (E - x.x4) j B :=
    coeffSign_eq_coeffSignB x.iota.eps_eq_one_or_neg_one hBx hB0
  rw [hx_eq, hi_eq,
    coeffSignB_two_group x.eps_eq_one_or_neg_one hB hB0,
    coeffSignB_two_group x.iota.eps_eq_one_or_neg_one hBx hB0,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro a0 _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro a2 _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro a4 _
  set E' : ℤ := E - (thetaExp (x.eps 0) a0 + thetaExp (x.eps 2) a2
    + thetaExp (x.eps 4) a4) with hE'
  set J : ℤ := j - x.C - (a0 + a2 + a4) with hJ
  have hE'B : E' ≤ B := by
    have h0 := thetaExp_nonneg (x.eps_eq_one_or_neg_one 0) a0
    have h2 := thetaExp_nonneg (x.eps_eq_one_or_neg_one 2) a2
    have h4 := thetaExp_nonneg (x.eps_eq_one_or_neg_one 4) a4
    omega
  rcases Int.even_or_odd x.x4 with hev | hodd
  · have hC : x.iota.C = x.C := x.C_iota_of_even hev
    have hε : ∀ r : Fin 5, x.iota.eps r = x.eps r :=
      fun r ↦ x.eps_iota_of_even hev r
    rw [hε 0, hε 1, hε 2, hε 3, hε 4, hC]
    have ht : ∃ m : ℕ, x.x4 = 2 * m := by
      obtain ⟨k, hk⟩ := hev
      exact ⟨k.toNat, by omega⟩
    have h := pairCoeff_sub_nonneg_even (σ := x.eps 1) (τ := x.eps 3)
      (E := E') (J := J) (B := B) (t := x.x4) ht
    have eE : E - x.x4 - (thetaExp (x.eps 0) a0 + thetaExp (x.eps 2) a2
          + thetaExp (x.eps 4) a4) = E' - x.x4 := by ring
    rw [eE]
    exact h
  · have h13 : x.eps 3 = x.eps 1 :=
      (x.eps_one_eq_eps_three_of_odd hodd).symm
    have hi0 : x.iota.eps 0 = x.eps 0 :=
      x.eps_iota_other_of_odd hodd (by norm_num)
    have hi2 : x.iota.eps 2 = x.eps 2 :=
      x.eps_iota_other_of_odd hodd (by norm_num)
    have hi4 : x.iota.eps 4 = x.eps 4 :=
      x.eps_iota_other_of_odd hodd (by norm_num)
    have hi1 : x.iota.eps 1 = -x.eps 1 := x.eps_iota_one_of_odd hodd
    have hi3 : x.iota.eps 3 = -x.eps 3 := x.eps_iota_three_of_odd hodd
    rw [hi0, hi2, hi4]
    have ht : ∃ m : ℕ, x.x4 = 2 * m + 1 := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k.toNat, by omega⟩
    have eE : E - x.x4 - (thetaExp (x.eps 0) a0 + thetaExp (x.eps 2) a2
          + thetaExp (x.eps 4) a4) = E' - x.x4 := by ring
    rcases x.k_iota_of_odd hodd with ⟨hσ, hk⟩ | ⟨hσ, hk⟩
    · have hC : x.iota.C = x.C + 1 := by
        have h1 := x.iota.two_mul_C
        have h2 := x.two_mul_C
        omega
      rw [hσ, h13, hσ, hi1, hσ, hi3, h13, hσ, hC, eE]
      have eJ : j - (x.C + 1) - (a0 + a2 + a4) = J - 1 := by ring
      rw [eJ]
      have h := pairCoeff_sub_nonneg_odd_pos (E := E') (J := J) (B := B)
        (t := x.x4) hE'B hB0 ht
      simpa using h
    · have hC : x.iota.C = x.C - 1 := by
        have h1 := x.iota.two_mul_C
        have h2 := x.two_mul_C
        omega
      rw [hσ, h13, hσ, hi1, hσ, hi3, h13, hσ, hC, eE]
      have eJ : j - (x.C - 1) - (a0 + a2 + a4) = (J + 1) := by ring
      rw [eJ]
      have h := pairCoeff_sub_nonneg_odd_neg (E := E') (J := J + 1) (B := B)
        (t := x.x4) hE'B hB0 ht
      have eJ' : J + 1 - 1 = J := by ring
      rw [eJ'] at h
      simpa using h

/-- Convolution identity for `D^{-10} = D^{-2} D^{-8}` coefficients. -/
theorem fPow_ten_convolution {u : ℤ} {E : ℕ} (hu : u ≤ E) :
    fPow 10 u = ∑ s ∈ Finset.range (E + 1),
      fPow 2 (u - s) * dinvPow 8 s := by
  by_cases hu0 : u < 0
  · rw [fPow_eq_zero_of_neg hu0]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [fPow_eq_zero_of_neg (by
      have h1 : (0 : ℤ) ≤ s := by positivity
      omega), zero_mul]
  · have hu0' : (0 : ℤ) ≤ u := by omega
    have hsub : ∑ s ∈ Finset.range (E + 1), fPow 2 (u - s) * dinvPow 8 s
        = ∑ s ∈ Finset.range (u.toNat + 1),
            fPow 2 (u - s) * dinvPow 8 s := by
      symm
      apply Finset.sum_subset
      · intro s hs
        rw [Finset.mem_range] at hs ⊢
        have h1 : u.toNat ≤ E := by omega
        omega
      · intro s hs hs'
        rw [Finset.mem_range] at hs hs'
        rw [fPow_eq_zero_of_neg (by omega), zero_mul]
    rw [hsub]
    have hrefl : ∑ s ∈ Finset.range (u.toNat + 1),
          fPow 2 (u - s) * dinvPow 8 s
        = ∑ e ∈ Finset.range (u.toNat + 1),
            dinvPow 2 e * dinvPow 8 (u.toNat - e) := by
      rw [← Finset.sum_range_reflect
        (fun e ↦ dinvPow 2 e * dinvPow 8 (u.toNat - e)) (u.toNat + 1)]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_range] at hs
      have h1 : u.toNat + 1 - 1 - s = u.toNat - s := by omega
      rw [h1]
      have h2 : fPow 2 (u - s) = dinvPow 2 (u.toNat - s) := by
        unfold fPow
        rw [if_pos (by omega : (0 : ℤ) ≤ u - s)]
        congr 1
        omega
      rw [h2, show u.toNat - (u.toNat - s) = s by omega, mul_comm]
    rw [hrefl, dinvPow_convolution]
    unfold fPow
    rw [if_pos hu0']

/-- `coeffSign 10` as convolution of `coeffSign 2` with `D^{-8}`. -/
theorem coeffSign_ten_eq_sum {ε : Fin 5 → ℤ} {C E j : ℤ}
    (hε : ∀ s, ε s = 1 ∨ ε s = -1) :
    coeffSign 10 ε C E j
      = ∑ s ∈ Finset.range (E.toNat + 1),
          coeffSign 2 ε C (E - s) j * dinvPow 8 s := by
  by_cases hE : E < 0
  · rw [coeffSign_eq_zero_of_neg hE hε]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [coeffSign_eq_zero_of_neg (by
      have h1 : (0 : ℤ) ≤ s := by positivity
      omega) hε, zero_mul]
  · have hE' : (0 : ℤ) ≤ E := by omega
    set B : ℤ := |E| + 1 with hBdef
    have hB : E ≤ B := by
      have h1 : E ≤ |E| := le_abs_self E
      omega
    have hB0 : 0 ≤ B := by
      have h1 : 0 ≤ |E| := abs_nonneg E
      omega
    rw [coeffSign_eq_coeffSignB hε hB hB0]
    have hRhs : ∀ s : ℕ, coeffSign 2 ε C (E - s) j
        = coeffSignB 2 ε C (E - s) j B := by
      intro s
      apply coeffSign_eq_coeffSignB hε _ hB0
      have h1 : (0 : ℤ) ≤ s := by positivity
      omega
    rw [Finset.sum_congr rfl (fun s _ ↦ by rw [hRhs s])]
    unfold coeffSignB
    have hRhs2 : (∑ s ∈ Finset.range (E.toNat + 1),
          (∑ a ∈ Fintype.piFinset (fun _ : Fin 5 ↦ Finset.Icc (-B) B),
            if (∑ t : Fin 5, a t) + C = j
            then fPow 2 (E - s - ∑ t : Fin 5, thetaExp (ε t) (a t))
            else 0) * dinvPow 8 s)
        = ∑ s ∈ Finset.range (E.toNat + 1),
            ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 ↦ Finset.Icc (-B) B),
              (if (∑ t : Fin 5, a t) + C = j
              then fPow 2 (E - s - ∑ t : Fin 5, thetaExp (ε t) (a t))
              else 0) * dinvPow 8 s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
    rw [hRhs2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hcond : (∑ s : Fin 5, a s) + C = j
    · rw [if_pos hcond]
      have hconv := fPow_ten_convolution
        (u := E - ∑ t : Fin 5, thetaExp (ε t) (a t)) (E := E.toNat) (by
          have hsum : 0 ≤ ∑ t : Fin 5, thetaExp (ε t) (a t) :=
            Finset.sum_nonneg fun t _ ↦ thetaExp_nonneg (hε t) (a t)
          omega)
      rw [hconv]
      apply Finset.sum_congr rfl
      intro s _
      rw [if_pos hcond]
      congr 1
      congr 1
      ring
    · rw [if_neg hcond]
      symm
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg hcond, zero_mul]

end Opac005
