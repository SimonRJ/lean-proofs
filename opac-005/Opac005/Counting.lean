module

public import Opac005.Coeff

@[expose] public section

/-!
# Counting partitions by BG-rank and crank

The coefficient of `z^c` in `K_{n,j}` equals a lattice sum of
`wCoeff 10` terms, via the 5-runner (core–quotient) decomposition and
the 2-runner decomposition of each quotient partition.
-/

namespace Opac005

open Classical

/-- Number of partitions of `5n+4` with BG-rank `j` and crank `c`. -/
noncomputable def crankCoeff (n : ℕ) (j c : ℤ) : ℤ :=
  ((Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦
    partBgRank p = j ∧ partCrank p = c)).card : ℤ)

theorem crankPoly_coeff (n : ℕ) (j c : ℤ) :
    (crankPoly n j).coeff c = crankCoeff n j c := by
  unfold crankPoly crankCoeff
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  have hterm : ∀ p : Nat.Partition (5 * n + 4),
      ((LaurentPolynomial.T (partCrank p) : LaurentPolynomial ℤ)).coeff c
        = if partCrank p = c then 1 else 0 := by
    intro p
    rw [LaurentPolynomial.T_apply]
    by_cases h : partCrank p = c
    · simp [h]
    · simp [h, show ¬c = partCrank p from fun hh ↦ h hh.symm]
  have hcard : ((Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦
        partBgRank p = j ∧ partCrank p = c)).card : ℤ)
      = ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦
          partBgRank p = j),
        (if partCrank p = c then (1 : ℤ) else 0) := by
    have hfilter : Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦
          partBgRank p = j ∧ partCrank p = c)
        = (Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦
            partBgRank p = j)).filter (fun p ↦ partCrank p = c) := by
      ext p
      simp [and_comm]
    rw [hfilter, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : partCrank p = c <;> simp [h]
  rw [hcard]
  apply Finset.sum_congr rfl
  intro p _
  exact hterm p

/-- 2-runner statistics of a charge-zero beta set. -/
theorem beta_two_runner {B : Beta} (hcharge : B.charge = 0) :
    bgRank (diagramOfBeta B)
        = (B.runner 2 0 (by norm_num) (by norm_num)).charge
      ∧ ((diagramOfBeta B).card : ℤ)
        = 2 * (B.runner 2 0 (by norm_num) (by norm_num)).charge ^ 2
          - (B.runner 2 0 (by norm_num) (by norm_num)).charge
          + 2 * (((quotientDiagram B (by norm_num : 0 < 2) 0).card : ℤ)
            + ((quotientDiagram B (by norm_num : 0 < 2) 1).card : ℤ)) := by
  constructor
  · rw [← F_phiBg_eq_bgRank hcharge, F_phiBg_two_runner hcharge]
  · rw [← F_phiSize_eq_card hcharge, F_phiSize_two_runner hcharge]
    ring

/-- 5-runner statistics of a charge-zero beta set. -/
theorem beta_five_runner {B : Beta} (hcharge : B.charge = 0) :
    ((diagramOfBeta B).card : ℤ)
        = 5 * ∑ r : Fin 5, ((quotientDiagram B (by norm_num : 0 < 5) r).card : ℤ)
          + Lattice.coreSizeOfCharges
            (fun r : Fin 5 ↦ (B.runner 5 r (by norm_num) r.2).charge)
      ∧ bgRank (diagramOfBeta B)
        = bgConst (fun r : Fin 5 ↦ (B.runner 5 r (by norm_num) r.2).charge)
          + ∑ r : Fin 5,
              epsOf (B.runner 5 r (by norm_num) r.2).charge r
                * bgRank (quotientDiagram B (by norm_num : 0 < 5) r)
      ∧ fiveCoreCrank (diagramOfBeta B)
        = 1 + (B.runner 5 1 (by norm_num) (by norm_num)).charge
          + (B.runner 5 2 (by norm_num) (by norm_num)).charge
          - 2 * (B.runner 5 4 (by norm_num) (by norm_num)).charge := by
  refine ⟨?_, ?_, fiveCoreCrank_eq_runner_charges hcharge⟩
  · rw [← F_phiSize_eq_card hcharge, F_phiSize_runner B (by norm_num : 0 < 5)]
    unfold Lattice.coreSizeOfCharges
    ring
  · rw [← F_phiBg_eq_bgRank hcharge, F_phiBg_five_runner B]

instance finite_diagram_card (m : ℕ) :
    Finite {μ : YoungDiagram // μ.card = m} :=
  Finite.of_equiv (Nat.Partition m) YoungDiagram.equivPartition.symm

instance finite_diagram_card_le (m : ℕ) :
    Finite {μ : YoungDiagram // μ.card ≤ m} := by
  apply Finite.of_injective
    (fun μ : {μ : YoungDiagram // μ.card ≤ m} ↦
      (⟨⟨μ.1.card, by have h := μ.2; omega⟩, ⟨μ.1, rfl⟩⟩ :
        Σ a : Fin (m + 1), {μ : YoungDiagram // μ.card = a}))
  intro μ ν h
  apply Subtype.ext
  have h2 := Sigma.mk.inj_iff.mp h
  have hcard : μ.1.card = ν.1.card := Fin.mk.inj h2.1
  exact (Subtype.heq_iff_coe_eq (p := fun δ : YoungDiagram ↦ δ.card = ((⟨μ.1.card, by have h := μ.2; omega⟩ : Fin (m + 1)) : ℕ)) (q := fun δ : YoungDiagram ↦ δ.card = ((⟨ν.1.card, by have h := ν.2; omega⟩ : Fin (m + 1)) : ℕ)) (fun δ ↦ by show δ.card = μ.1.card ↔ δ.card = ν.1.card; rw [hcard])).mp h2.2

instance finite_tuple_diagram (r m : ℕ) :
    Finite {ν : Fin r → YoungDiagram // ∑ i : Fin r, (ν i).card = m} := by
  apply Finite.of_injective
    (fun ν : {ν : Fin r → YoungDiagram // ∑ i : Fin r, (ν i).card = m} ↦
      fun i : Fin r ↦
        (⟨ν.1 i, by
            have hle : (ν.1 i).card ≤ ∑ j : Fin r, (ν.1 j).card :=
              Finset.single_le_sum (f := fun j : Fin r ↦ (ν.1 j).card)
                (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega⟩ : {μ : YoungDiagram // μ.card ≤ m}))
  intro ν ω h
  apply Subtype.ext
  funext i
  have hi := congrFun h i
  exact Subtype.mk.inj hi

/-- Number of `r`-tuples of Young diagrams of total size `m`. -/
theorem partCoeff_eq_card_tuple : ∀ (r m : ℕ),
    partCoeff r m
      = (Nat.card {ν : Fin r → YoungDiagram //
          ∑ i : Fin r, (ν i).card = m} : ℤ)
  | 0, m => by
      rw [partCoeff_zero]
      by_cases hm : m = 0
      · subst hm
        rw [if_pos rfl]
        have hequiv : {ν : Fin 0 → YoungDiagram //
              ∑ i : Fin 0, (ν i).card = 0} ≃ Unit := {
          toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨fun i ↦ i.elim0, by simp⟩
          left_inv := fun ν ↦ by
            apply Subtype.ext
            funext i
            exact i.elim0
          right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr hequiv]
        simp
      · rw [if_neg hm]
        have hequiv : {ν : Fin 0 → YoungDiagram //
              ∑ i : Fin 0, (ν i).card = m} ≃ Empty := {
          toFun := fun ν ↦ absurd (by simpa using ν.2.symm) hm
          invFun := fun e ↦ e.elim
          left_inv := fun ν ↦ by
            have h := ν.2
            simp at h
            exact absurd h.symm hm
          right_inv := fun e ↦ e.elim }
        rw [Nat.card_congr hequiv]
        simp
  | r + 1, m => by
      rw [partCoeff_succ]
      have hequiv : {ν : Fin (r + 1) → YoungDiagram //
            ∑ i : Fin (r + 1), (ν i).card = m}
          ≃ Σ a : Fin (m + 1),
              {μ : YoungDiagram // μ.card = a} ×
                {ν : Fin r → YoungDiagram //
                  ∑ i : Fin r, (ν i).card = m - a} := {
        toFun := fun ν ↦
          ⟨⟨(ν.1 0).card, by
              have h := ν.2
              rw [Fin.sum_univ_succ] at h
              omega⟩,
            ⟨ν.1 0, rfl⟩,
            ⟨fun i ↦ ν.1 i.succ, by
              have h := ν.2
              rw [Fin.sum_univ_succ] at h
              show ∑ i : Fin r, (ν.1 i.succ).card = m - (ν.1 0).card
              omega⟩⟩
        invFun := fun p ↦
          ⟨Fin.cons p.2.1.1 p.2.2.1, by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have h1 : p.2.1.1.card = p.1 := p.2.1.2
            have h2 : ∑ i : Fin r, (p.2.2.1 i).card = m - p.1 := p.2.2.2
            omega⟩
        left_inv := fun ν ↦ by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro i
            rfl
        right_inv := fun p ↦ by
          obtain ⟨⟨a, ha⟩, ⟨μ, hμ⟩, ν⟩ := p
          cases hμ
          apply Sigma.ext rfl
          exact HEq.rfl }
      rw [Nat.card_congr hequiv, Nat.card_sigma]
      rw [Fin.sum_univ_eq_sum_range
        (fun a ↦ Nat.card ({μ : YoungDiagram // μ.card = a} ×
          {ν : Fin r → YoungDiagram // ∑ i : Fin r, (ν i).card = m - a}))
        (m + 1)]
      push_cast
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_range] at ha
      rw [Nat.card_prod]
      push_cast
      rw [← partCoeff_eq_card_tuple r (m - a)]
      congr 1
      unfold partitionCount
      rw [← Nat.card_eq_fintype_card]
      exact congrArg Nat.cast (Nat.card_congr YoungDiagram.equivPartition.symm)




instance finite_nu_subtype (K : ℤ) :
    Finite {ν : Fin 5 → Fin 2 → YoungDiagram //
      2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ)) = K} := by
  apply Finite.of_injective
    (fun ν : {ν : Fin 5 → Fin 2 → YoungDiagram //
        2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ)) = K} ↦
      fun p : Fin 5 × Fin 2 ↦
        (⟨ν.1 p.1 p.2, by
          have hle1 : ((ν.1 p.1 p.2).card : ℤ)
              ≤ ∑ i : Fin 2, ((ν.1 p.1 i).card : ℤ) :=
            Finset.single_le_sum
              (f := fun i : Fin 2 ↦ ((ν.1 p.1 i).card : ℤ))
              (fun i _ ↦ by positivity) (Finset.mem_univ p.2)
          have hle2 : (∑ i : Fin 2, ((ν.1 p.1 i).card : ℤ))
              ≤ ∑ r : Fin 5, ∑ i : Fin 2, ((ν.1 r i).card : ℤ) :=
            Finset.single_le_sum
              (f := fun r : Fin 5 ↦ ∑ i : Fin 2, ((ν.1 r i).card : ℤ))
              (fun r _ ↦ Finset.sum_nonneg fun i _ ↦ by positivity)
              (Finset.mem_univ p.1)
          have hsum_nonneg : (0 : ℤ)
              ≤ ∑ r : Fin 5, ∑ i : Fin 2, ((ν.1 r i).card : ℤ) :=
            Finset.sum_nonneg fun r _ ↦
              Finset.sum_nonneg fun i _ ↦ by positivity
          omega⟩ : {μ : YoungDiagram // μ.card ≤ K.toNat}))
  intro ν ω h
  apply Subtype.ext
  funext r i
  have hi := congrFun h (r, i)
  exact Subtype.mk.inj hi

/-- Cardinality of the `ν`-fiber: `10`-tuples of diagrams with
`2 * total size = K` are counted by `fPow 10 K`. -/
theorem nu_fiber_card (K : ℤ) :
    (Nat.card {ν : Fin 5 → Fin 2 → YoungDiagram //
      2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ)) = K} : ℤ)
      = fPow 10 K := by
  by_cases hK : ∃ m : ℕ, K = 2 * m
  · obtain ⟨m, rfl⟩ := hK
    have hequiv : {ν : Fin 5 → Fin 2 → YoungDiagram //
          2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ)) = 2 * m}
        ≃ {ν : Fin 10 → YoungDiagram // ∑ i : Fin 10, (ν i).card = m} := {
      toFun := fun ν ↦ ⟨fun i ↦ ν.1 ((@finProdFinEquiv 5 2).symm i).1
          ((@finProdFinEquiv 5 2).symm i).2, by
        have hsum : ∑ i : Fin 10,
            (ν.1 ((@finProdFinEquiv 5 2).symm i).1
              ((@finProdFinEquiv 5 2).symm i).2).card
            = ∑ r : Fin 5, ∑ i : Fin 2, (ν.1 r i).card := by
          calc ∑ i : Fin 10,
                (ν.1 ((@finProdFinEquiv 5 2).symm i).1
                  ((@finProdFinEquiv 5 2).symm i).2).card
              = ∑ p : Fin 5 × Fin 2, (ν.1 p.1 p.2).card :=
                Equiv.sum_comp (@finProdFinEquiv 5 2).symm
                  (fun p : Fin 5 × Fin 2 ↦ (ν.1 p.1 p.2).card)
            _ = ∑ r : Fin 5, ∑ i : Fin 2, (ν.1 r i).card :=
                Fintype.sum_prod_type _
        rw [hsum]
        have h := ν.2
        apply Nat.cast_injective (R := ℤ)
        push_cast
        push_cast at h
        omega⟩
      invFun := fun ν ↦ ⟨fun r i ↦ ν.1 ((@finProdFinEquiv 5 2) (r, i)), by
        have hsum : ∑ r : Fin 5, ∑ i : Fin 2,
              ((ν.1 ((@finProdFinEquiv 5 2) (r, i))).card : ℤ)
            = ∑ i : Fin 10, ((ν.1 i).card : ℤ) := by
          calc ∑ r : Fin 5, ∑ i : Fin 2,
                ((ν.1 ((@finProdFinEquiv 5 2) (r, i))).card : ℤ)
              = ∑ p : Fin 5 × Fin 2,
                  ((ν.1 ((@finProdFinEquiv 5 2) p)).card : ℤ) :=
                (Fintype.sum_prod_type (fun p : Fin 5 × Fin 2 ↦
                  ((ν.1 ((@finProdFinEquiv 5 2) p)).card : ℤ))).symm
            _ = ∑ i : Fin 10, ((ν.1 i).card : ℤ) :=
                Equiv.sum_comp (@finProdFinEquiv 5 2)
                  (fun i : Fin 10 ↦ ((ν.1 i).card : ℤ))
        rw [hsum, ← Nat.cast_sum, ν.2]⟩
      left_inv := fun ν ↦ by
        apply Subtype.ext
        funext r i
        simp only [Equiv.symm_apply_apply]
      right_inv := fun ν ↦ by
        apply Subtype.ext
        funext i
        have hi : (@finProdFinEquiv 5 2)
            (((@finProdFinEquiv 5 2).symm i).1,
              ((@finProdFinEquiv 5 2).symm i).2) = i := by
          rw [Prod.mk.eta]
          exact Equiv.apply_symm_apply (@finProdFinEquiv 5 2) i
        show ν.1 ((@finProdFinEquiv 5 2)
            (((@finProdFinEquiv 5 2).symm i).1,
              ((@finProdFinEquiv 5 2).symm i).2)) = ν.1 i
        rw [hi] }
    rw [Nat.card_congr hequiv, ← partCoeff_eq_card_tuple 10 m]
    unfold fPow dinvPow
    rw [if_pos (by positivity : (0 : ℤ) ≤ 2 * m),
      if_pos (by exact ⟨m, by omega⟩ : Even ((2 * (m : ℤ)).toNat))]
    congr 2
    omega
  · have hempty : IsEmpty {ν : Fin 5 → Fin 2 → YoungDiagram //
        2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ)) = K} := by
      refine ⟨fun ν ↦ ?_⟩
      apply hK
      refine ⟨(∑ r : Fin 5, ∑ i : Fin 2, (ν.1 r i).card), ?_⟩
      have h := ν.2
      push_cast
      push_cast at h
      omega
    haveI := hempty
    rw [Nat.card_of_isEmpty]
    simp only [Nat.cast_zero]
    unfold fPow dinvPow
    by_cases hK0 : 0 ≤ K
    · rw [if_pos hK0, if_neg]
      intro hev
      apply hK
      obtain ⟨m, hm⟩ := hev
      refine ⟨m, ?_⟩
      omega
    · rw [if_neg hK0]



/-- Assemble a diagram from 5-runner charges and quotient diagrams. -/
noncomputable def diagramOfTuple (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (μ : Fin 5 → YoungDiagram) : YoungDiagram :=
  diagramOfBeta (Beta.assemble 5 (by norm_num)
    (fun r ↦ (betaOfDiagram (μ r)).shift (s r)))

theorem charge_assemble_tuple (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (μ : Fin 5 → YoungDiagram) :
    (Beta.assemble 5 (by norm_num)
      (fun r ↦ (betaOfDiagram (μ r)).shift (s r))).charge = 0 := by
  rw [Beta.charge_assemble]
  have h : ∀ r : Fin 5,
      ((betaOfDiagram (μ r)).shift (s r)).charge = s r := by
    intro r
    rw [Beta.charge_shift, charge_betaOfDiagram]
    simp
  rw [Finset.sum_congr rfl (fun r _ ↦ h r)]
  exact hs

theorem betaOfDiagram_diagramOfTuple (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (μ : Fin 5 → YoungDiagram) :
    betaOfDiagram (diagramOfTuple s hs μ)
      = Beta.assemble 5 (by norm_num)
          (fun r ↦ (betaOfDiagram (μ r)).shift (s r)) :=
  betaOfDiagram_diagramOfBeta (charge_assemble_tuple s hs μ)

theorem runner_charge_diagramOfTuple (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (μ : Fin 5 → YoungDiagram) (r : Fin 5) {ht : 0 < 5} {hr : (r : ℕ) < 5} :
    ((betaOfDiagram (diagramOfTuple s hs μ)).runner 5 r ht hr).charge
      = s r := by
  rw [betaOfDiagram_diagramOfTuple, Beta.runner_assemble,
    Beta.charge_shift, charge_betaOfDiagram]
  simp

theorem runner_charge_diagramOfTuple_one (s : Fin 5 → ℤ)
    (hs : ∑ r, s r = 0) (μ : Fin 5 → YoungDiagram)
    {ht : 0 < 5} {hr : 1 < 5} :
    ((betaOfDiagram (diagramOfTuple s hs μ)).runner 5 1 ht hr).charge
      = s 1 :=
  runner_charge_diagramOfTuple s hs μ 1

theorem runner_charge_diagramOfTuple_two (s : Fin 5 → ℤ)
    (hs : ∑ r, s r = 0) (μ : Fin 5 → YoungDiagram)
    {ht : 0 < 5} {hr : 2 < 5} :
    ((betaOfDiagram (diagramOfTuple s hs μ)).runner 5 2 ht hr).charge
      = s 2 :=
  runner_charge_diagramOfTuple s hs μ 2

theorem runner_charge_diagramOfTuple_four (s : Fin 5 → ℤ)
    (hs : ∑ r, s r = 0) (μ : Fin 5 → YoungDiagram)
    {ht : 0 < 5} {hr : 4 < 5} :
    ((betaOfDiagram (diagramOfTuple s hs μ)).runner 5 4 ht hr).charge
      = s 4 :=
  runner_charge_diagramOfTuple s hs μ 4

theorem quotientDiagram_diagramOfTuple (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (μ : Fin 5 → YoungDiagram) (r : Fin 5) {ht : 0 < 5} :
    quotientDiagram (betaOfDiagram (diagramOfTuple s hs μ)) ht r
      = μ r := by
  unfold quotientDiagram quotientBeta
  rw [betaOfDiagram_diagramOfTuple, Beta.runner_assemble]
  have hcharge : ((betaOfDiagram (μ r)).shift (s r)).charge = s r := by
    rw [Beta.charge_shift, charge_betaOfDiagram]
    simp
  rw [hcharge, Beta.shift_shift]
  simp [Beta.shift_zero, diagramOfBeta_betaOfDiagram]

theorem diagramOfTuple_stats (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (μ : Fin 5 → YoungDiagram) :
    ((diagramOfTuple s hs μ).card : ℤ)
        = 5 * ∑ r : Fin 5, ((μ r).card : ℤ)
          + Lattice.coreSizeOfCharges s
      ∧ bgRank (diagramOfTuple s hs μ)
        = bgConst s + ∑ r : Fin 5, epsOf (s r) r * bgRank (μ r)
      ∧ fiveCoreCrank (diagramOfTuple s hs μ)
        = 1 + s 1 + s 2 - 2 * s 4 := by
  have h := beta_five_runner (B := betaOfDiagram (diagramOfTuple s hs μ))
    (by rw [charge_betaOfDiagram])
  rw [diagramOfBeta_betaOfDiagram] at h
  simpa only [runner_charge_diagramOfTuple,
    runner_charge_diagramOfTuple_one, runner_charge_diagramOfTuple_two,
    runner_charge_diagramOfTuple_four,
    quotientDiagram_diagramOfTuple] using h



/-- Assemble a diagram from 2-runner charge `b` and quotient diagrams. -/
noncomputable def diagramOfTuple2 (b : ℤ) (ν : Fin 2 → YoungDiagram) :
    YoungDiagram :=
  diagramOfBeta (Beta.assemble 2 (by norm_num)
    (fun i ↦ (betaOfDiagram (ν i)).shift (if i = 0 then b else -b)))

theorem charge_assemble_tuple2 (b : ℤ) (ν : Fin 2 → YoungDiagram) :
    (Beta.assemble 2 (by norm_num)
      (fun i ↦ (betaOfDiagram (ν i)).shift
        (if i = 0 then b else -b))).charge = 0 := by
  rw [Beta.charge_assemble, Fin.sum_univ_two]
  have h : ∀ i : Fin 2,
      ((betaOfDiagram (ν i)).shift (if i = 0 then b else -b)).charge
        = if i = 0 then b else -b := by
    intro i
    rw [Beta.charge_shift, charge_betaOfDiagram]
    simp
  rw [h 0, h 1]
  norm_num

theorem betaOfDiagram_diagramOfTuple2 (b : ℤ) (ν : Fin 2 → YoungDiagram) :
    betaOfDiagram (diagramOfTuple2 b ν)
      = Beta.assemble 2 (by norm_num)
          (fun i ↦ (betaOfDiagram (ν i)).shift
            (if i = 0 then b else -b)) :=
  betaOfDiagram_diagramOfBeta (charge_assemble_tuple2 b ν)

theorem runner_charge_diagramOfTuple2 (b : ℤ) (ν : Fin 2 → YoungDiagram)
    (i : Fin 2) {ht : 0 < 2} {hr : (i : ℕ) < 2} :
    ((betaOfDiagram (diagramOfTuple2 b ν)).runner 2 i ht hr).charge
      = if i = 0 then b else -b := by
  rw [betaOfDiagram_diagramOfTuple2, Beta.runner_assemble,
    Beta.charge_shift, charge_betaOfDiagram]
  simp

theorem runner_charge_diagramOfTuple2_zero (b : ℤ)
    (ν : Fin 2 → YoungDiagram) {ht : 0 < 2} {hr : 0 < 2} :
    ((betaOfDiagram (diagramOfTuple2 b ν)).runner 2 0 ht hr).charge
      = b :=
  runner_charge_diagramOfTuple2 b ν 0

theorem quotientDiagram_diagramOfTuple2 (b : ℤ) (ν : Fin 2 → YoungDiagram)
    (i : Fin 2) {ht : 0 < 2} :
    quotientDiagram (betaOfDiagram (diagramOfTuple2 b ν)) ht i = ν i := by
  unfold quotientDiagram quotientBeta
  rw [betaOfDiagram_diagramOfTuple2, Beta.runner_assemble]
  have hcharge : ((betaOfDiagram (ν i)).shift
      (if i = 0 then b else -b)).charge = if i = 0 then b else -b := by
    rw [Beta.charge_shift, charge_betaOfDiagram]
    simp
  rw [hcharge, Beta.shift_shift]
  simp [Beta.shift_zero, diagramOfBeta_betaOfDiagram]

theorem diagramOfTuple2_stats (b : ℤ) (ν : Fin 2 → YoungDiagram) :
    bgRank (diagramOfTuple2 b ν) = b
      ∧ ((diagramOfTuple2 b ν).card : ℤ)
        = 2 * b ^ 2 - b
          + 2 * (((ν 0).card : ℤ) + ((ν 1).card : ℤ)) := by
  have h := beta_two_runner (B := betaOfDiagram (diagramOfTuple2 b ν))
    (by rw [charge_betaOfDiagram])
  rw [diagramOfBeta_betaOfDiagram] at h
  simpa only [runner_charge_diagramOfTuple2_zero,
    quotientDiagram_diagramOfTuple2] using h

theorem diagramOfTuple2_eq (μ : YoungDiagram) :
    diagramOfTuple2
        ((betaOfDiagram μ).runner 2 0 (by norm_num) (by norm_num)).charge
        (fun i ↦ quotientDiagram (betaOfDiagram μ) (by norm_num) i)
      = μ := by
  have hbeta : betaOfDiagram (diagramOfTuple2
        ((betaOfDiagram μ).runner 2 0 (by norm_num) (by norm_num)).charge
        (fun i ↦ quotientDiagram (betaOfDiagram μ) (by norm_num) i))
      = betaOfDiagram μ := by
    rw [betaOfDiagram_diagramOfTuple2]
    have hfun : (fun i : Fin 2 ↦
          (betaOfDiagram (quotientDiagram (betaOfDiagram μ)
            (by norm_num) i)).shift
            (if i = 0
            then ((betaOfDiagram μ).runner 2 0 (by norm_num)
              (by norm_num)).charge
            else -((betaOfDiagram μ).runner 2 0 (by norm_num)
              (by norm_num)).charge))
        = fun i : Fin 2 ↦ (betaOfDiagram μ).runner 2 i (by norm_num) i.2 := by
      funext i
      rw [betaOfDiagram_quotientDiagram]
      fin_cases i
      · simp only [Fin.isValue, Fin.mk_zero, ↓reduceIte]
        exact (runner_eq_shift_quotientBeta (betaOfDiagram μ)
          (by norm_num) 0).symm
      · have hcharge1 : ((betaOfDiagram μ).runner 2 1 (by norm_num)
            (by norm_num)).charge
            = -((betaOfDiagram μ).runner 2 0 (by norm_num)
              (by norm_num)).charge :=
          runner_two_charges (by rw [charge_betaOfDiagram])
        simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
        rw [← hcharge1]
        exact (runner_eq_shift_quotientBeta (betaOfDiagram μ)
          (by norm_num) 1).symm
    rw [hfun, Beta.assemble_runner]
  apply diagramEquivBeta.injective
  apply Subtype.ext
  exact hbeta



/-- Quotient tuples `μ` of total size `E` with BG contribution `j`
are counted by `wCoeff 10 x E j`. -/
theorem muTupleCount_eq_wCoeff (x : Lattice) (E j : ℤ) :
    (Nat.card {μ : Fin 5 → YoungDiagram //
      (∑ r : Fin 5, ((μ r).card : ℤ)) = E
        ∧ x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j} : ℤ)
      = wCoeff 10 x E j := by
  set B : ℤ := (E.natAbs : ℤ) + 2 with hBdef
  have hequiv : {μ : Fin 5 → YoungDiagram //
        (∑ r : Fin 5, ((μ r).card : ℤ)) = E
          ∧ x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j}
      ≃ Σ a : {a : Fin 5 → ℤ // a ∈ (Fintype.piFinset
            (fun _ : Fin 5 ↦ Finset.Icc (-B) B)).filter
              (fun a ↦ (∑ s : Fin 5, a s) + x.C = j)},
          {ν : Fin 5 → Fin 2 → YoungDiagram //
            2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ))
              = E - ∑ s : Fin 5, thetaExp (x.eps s) (a.1 s)} := {
    toFun := fun μsub ↦
      let b : Fin 5 → ℤ := fun r ↦
        ((betaOfDiagram (μsub.1 r)).runner 2 0 (by norm_num)
          (by norm_num)).charge
      let ν : Fin 5 → Fin 2 → YoungDiagram := fun r i ↦
        quotientDiagram (betaOfDiagram (μsub.1 r)) (by norm_num) i
      ⟨⟨fun r ↦ x.eps r * b r, by
        have hstats : ∀ r : Fin 5,
            bgRank (μsub.1 r) = b r
              ∧ ((μsub.1 r).card : ℤ)
                = 2 * b r ^ 2 - b r
                  + 2 * (((ν r 0).card : ℤ) + ((ν r 1).card : ℤ)) := by
          intro r
          have h := beta_two_runner (B := betaOfDiagram (μsub.1 r))
            (by rw [charge_betaOfDiagram])
          rw [diagramOfBeta_betaOfDiagram] at h
          exact h
        have htheta : ∀ r : Fin 5,
            thetaExp (x.eps r) (x.eps r * b r) = 2 * b r ^ 2 - b r := by
          intro r
          unfold thetaExp
          rcases x.eps_eq_one_or_neg_one r with hε | hε <;> rw [hε] <;> ring
        rw [Finset.mem_filter]
        constructor
        · rw [Fintype.mem_piFinset]
          intro r
          rw [Finset.mem_Icc]
          have hcard_le : ((μsub.1 r).card : ℤ) ≤ E := by
            have hle : ((μsub.1 r).card : ℤ)
                ≤ ∑ s : Fin 5, ((μsub.1 s).card : ℤ) :=
              Finset.single_le_sum
                (f := fun s : Fin 5 ↦ ((μsub.1 s).card : ℤ))
                (fun s _ ↦ by positivity) (Finset.mem_univ r)
            omega
          have habs : |x.eps r * b r| ≤ B := by
            have h1 : |x.eps r * b r|
                ≤ thetaExp (x.eps r) (x.eps r * b r) :=
              abs_le_thetaExp (x.eps_eq_one_or_neg_one r) _
            have h2 : thetaExp (x.eps r) (x.eps r * b r)
                ≤ ((μsub.1 r).card : ℤ) := by
              rw [htheta r, (hstats r).2]
              have hν : (0 : ℤ)
                  ≤ ((ν r 0).card : ℤ) + ((ν r 1).card : ℤ) := by positivity
              omega
            have h3 : E ≤ B := by
              have hE : E ≤ (E.natAbs : ℤ) := Int.le_natAbs
              omega
            omega
          have h4 := abs_le.mp habs
          omega
        · have hsum : ∑ s : Fin 5, x.eps s * b s
              = ∑ s : Fin 5, x.eps s * bgRank (μsub.1 s) :=
            Finset.sum_congr rfl (fun s _ ↦ by rw [(hstats s).1])
          rw [hsum]
          omega⟩,
       ⟨ν, by
        have hstats : ∀ r : Fin 5,
            ((μsub.1 r).card : ℤ)
              = thetaExp (x.eps r) (x.eps r * b r)
                + 2 * ∑ i : Fin 2, ((ν r i).card : ℤ) := by
          intro r
          have h := beta_two_runner (B := betaOfDiagram (μsub.1 r))
            (by rw [charge_betaOfDiagram])
          rw [diagramOfBeta_betaOfDiagram] at h
          have htheta : thetaExp (x.eps r) (x.eps r * b r)
              = 2 * b r ^ 2 - b r := by
            unfold thetaExp
            rcases x.eps_eq_one_or_neg_one r with hε | hε <;>
              rw [hε] <;> ring
          rw [htheta, Fin.sum_univ_two]
          exact h.2
        have hsum : (∑ r : Fin 5, ((μsub.1 r).card : ℤ))
            = ∑ r : Fin 5, (thetaExp (x.eps r) (x.eps r * b r)
                + 2 * ∑ i : Fin 2, ((ν r i).card : ℤ)) :=
          Finset.sum_congr rfl (fun r _ ↦ hstats r)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        have hE := μsub.2.1
        show 2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ))
            = E - ∑ s : Fin 5, thetaExp (x.eps s) (x.eps s * b s)
        omega⟩⟩
    invFun := fun p ↦
      ⟨fun r ↦ diagramOfTuple2 (x.eps r * p.1.1 r) (p.2.1 r), by
        have hstats : ∀ r : Fin 5,
            bgRank (diagramOfTuple2 (x.eps r * p.1.1 r) (p.2.1 r))
                = x.eps r * p.1.1 r
              ∧ ((diagramOfTuple2 (x.eps r * p.1.1 r) (p.2.1 r)).card : ℤ)
                = thetaExp (x.eps r) (p.1.1 r)
                  + 2 * ∑ i : Fin 2, ((p.2.1 r i).card : ℤ) := by
          intro r
          obtain ⟨hbg, hcard⟩ := diagramOfTuple2_stats
            (x.eps r * p.1.1 r) (p.2.1 r)
          refine ⟨hbg, ?_⟩
          rw [hcard, Fin.sum_univ_two]
          unfold thetaExp
          rcases x.eps_eq_one_or_neg_one r with hε | hε <;> rw [hε] <;> ring
        constructor
        · have hsum : (∑ r : Fin 5,
                ((diagramOfTuple2 (x.eps r * p.1.1 r) (p.2.1 r)).card : ℤ))
              = ∑ r : Fin 5, (thetaExp (x.eps r) (p.1.1 r)
                  + 2 * ∑ i : Fin 2, ((p.2.1 r i).card : ℤ)) :=
            Finset.sum_congr rfl (fun r _ ↦ (hstats r).2)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
          have hν := p.2.2
          show (∑ r : Fin 5,
              ((diagramOfTuple2 (x.eps r * p.1.1 r) (p.2.1 r)).card : ℤ)) = E
          omega
        · have hsum : ∑ r : Fin 5,
                x.eps r * bgRank (diagramOfTuple2 (x.eps r * p.1.1 r)
                  (p.2.1 r))
              = ∑ r : Fin 5, p.1.1 r := by
            apply Finset.sum_congr rfl
            intro r _
            rw [(hstats r).1]
            rcases x.eps_eq_one_or_neg_one r with hε | hε <;> rw [hε] <;> ring
          rw [hsum]
          have hcond := (Finset.mem_filter.mp p.1.2).2
          omega⟩
    left_inv := fun μsub ↦ by
      apply Subtype.ext
      funext r
      show diagramOfTuple2
          (x.eps r * (x.eps r
            * ((betaOfDiagram (μsub.1 r)).runner 2 0 (by norm_num)
              (by norm_num)).charge))
          (fun i ↦ quotientDiagram (betaOfDiagram (μsub.1 r))
            (by norm_num) i) = μsub.1 r
      have heps : x.eps r * (x.eps r
            * ((betaOfDiagram (μsub.1 r)).runner 2 0 (by norm_num)
              (by norm_num)).charge)
          = ((betaOfDiagram (μsub.1 r)).runner 2 0 (by norm_num)
              (by norm_num)).charge := by
        rcases x.eps_eq_one_or_neg_one r with hε | hε <;> rw [hε] <;> ring
      rw [heps]
      exact diagramOfTuple2_eq (μsub.1 r)
    right_inv := fun p ↦ by
      apply Sigma.ext
      · apply Subtype.ext
        funext r
        show x.eps r
            * ((betaOfDiagram (diagramOfTuple2 (x.eps r * p.1.1 r)
                (p.2.1 r))).runner 2 0 (by norm_num) (by norm_num)).charge
            = p.1.1 r
        rw [runner_charge_diagramOfTuple2_zero]
        rcases x.eps_eq_one_or_neg_one r with hε | hε <;> rw [hε] <;> ring
      · apply (Subtype.heq_iff_coe_eq (p := fun ν : Fin 5 → Fin 2 →
              YoungDiagram ↦
            2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ))
              = E - ∑ s : Fin 5, thetaExp (x.eps s)
                  ((fun r ↦ x.eps r
                    * ((betaOfDiagram (diagramOfTuple2
                        (x.eps r * p.1.1 r) (p.2.1 r))).runner 2 0
                        (by norm_num) (by norm_num)).charge) s))
          (q := fun ν : Fin 5 → Fin 2 → YoungDiagram ↦
            2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ))
              = E - ∑ s : Fin 5, thetaExp (x.eps s) (p.1.1 s))
          (fun ν ↦ by
            have hfun : (fun r ↦ x.eps r
                  * ((betaOfDiagram (diagramOfTuple2
                      (x.eps r * p.1.1 r) (p.2.1 r))).runner 2 0
                      (by norm_num) (by norm_num)).charge) = p.1.1 := by
              funext r
              rw [runner_charge_diagramOfTuple2_zero]
              rcases x.eps_eq_one_or_neg_one r with hε | hε <;>
                rw [hε] <;> ring
            rw [hfun])).mpr
        funext r i
        exact quotientDiagram_diagramOfTuple2 (x.eps r * p.1.1 r)
          (p.2.1 r) i }
  rw [Nat.card_congr hequiv, Nat.card_sigma]
  push_cast
  unfold wCoeff coeffSign coeffSignB
  rw [← hBdef, ← Finset.sum_filter]
  have hattach : (∑ a : {a : Fin 5 → ℤ // a ∈ (Fintype.piFinset
          (fun _ : Fin 5 ↦ Finset.Icc (-B) B)).filter
            (fun a ↦ (∑ s : Fin 5, a s) + x.C = j)},
        (Nat.card {ν : Fin 5 → Fin 2 → YoungDiagram //
          2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ))
            = E - ∑ s : Fin 5, thetaExp (x.eps s) (a.1 s)} : ℤ))
      = ∑ a ∈ (Fintype.piFinset
          (fun _ : Fin 5 ↦ Finset.Icc (-B) B)).filter
            (fun a ↦ (∑ s : Fin 5, a s) + x.C = j),
        (Nat.card {ν : Fin 5 → Fin 2 → YoungDiagram //
          2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ))
            = E - ∑ s : Fin 5, thetaExp (x.eps s) (a s)} : ℤ) :=
    Finset.sum_attach _ (fun a : Fin 5 → ℤ ↦
      (Nat.card {ν : Fin 5 → Fin 2 → YoungDiagram //
        2 * (∑ r : Fin 5, ∑ i : Fin 2, ((ν r i).card : ℤ))
          = E - ∑ s : Fin 5, thetaExp (x.eps s) (a s)} : ℤ))
  rw [hattach]
  apply Finset.sum_congr rfl
  intro a _
  rw [nu_fiber_card]




instance finite_mu_subtype {P : (Fin 5 → YoungDiagram) → Prop} (E : ℤ) :
    Finite {μ : Fin 5 → YoungDiagram //
      (∑ r : Fin 5, ((μ r).card : ℤ)) = E ∧ P μ} := by
  apply Finite.of_injective
    (fun μ : {μ : Fin 5 → YoungDiagram //
        (∑ r : Fin 5, ((μ r).card : ℤ)) = E ∧ P μ} ↦
      fun r : Fin 5 ↦
        (⟨μ.1 r, by
          have hle : ((μ.1 r).card : ℤ)
              ≤ ∑ s : Fin 5, ((μ.1 s).card : ℤ) :=
            Finset.single_le_sum
              (f := fun s : Fin 5 ↦ ((μ.1 s).card : ℤ))
              (fun s _ ↦ by positivity) (Finset.mem_univ r)
          omega⟩ : {δ : YoungDiagram // δ.card ≤ E.toNat}))
  intro μ ν h
  apply Subtype.ext
  funext r
  have hi := congrFun h r
  exact Subtype.mk.inj hi

set_option maxHeartbeats 800000 in
/-- The crank coefficient as a lattice sum of `wCoeff 10` terms. -/
theorem crankCoeff_eq_sum_lattice (n : ℕ) (j c : ℤ) :
    crankCoeff n j c
      = ∑ x ∈ Lattice.latticeFinset (n + 1),
          if x.cc = c then wCoeff 10 x ((n : ℤ) + 1 - x.Q) j else 0 := by
  have hequiv : {p : Nat.Partition (5 * n + 4) //
        partBgRank p = j ∧ partCrank p = c}
      ≃ Σ x : {x : Lattice // x ∈ Lattice.latticeFinset (n + 1)},
          {μ : Fin 5 → YoungDiagram //
            (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.1.Q
              ∧ x.1.cc = c
              ∧ x.1.C + ∑ r : Fin 5, x.1.eps r * bgRank (μ r) = j} := {
    toFun := fun psub ↦
      let μd : YoungDiagram := YoungDiagram.ofPartition psub.1
      let B : Beta := betaOfDiagram μd
      let s : Fin 5 → ℤ := fun r ↦ (B.runner 5 r (by norm_num) r.2).charge
      let μ : Fin 5 → YoungDiagram := fun r ↦
        quotientDiagram B (by norm_num) r
      have hs : ∑ r, s r = 0 := by
        have h := Beta.charge_runner_sum B (by norm_num : 0 < 5)
        rw [charge_betaOfDiagram] at h
        exact h.symm
      have hstats := beta_five_runner (B := B) (by
        show (betaOfDiagram μd).charge = 0
        rw [charge_betaOfDiagram])
      have hcard : (5 * n + 4 : ℤ)
          = 5 * ∑ r : Fin 5, ((μ r).card : ℤ)
            + Lattice.coreSizeOfCharges s := by
        have h := hstats.1
        rw [diagramOfBeta_betaOfDiagram] at h
        have hcardμd : μd.card = 5 * n + 4 :=
          YoungDiagram.card_ofPartition psub.1
        rw [hcardμd] at h
        push_cast at h ⊢
        exact h
      have hcore : Lattice.coreSizeOfCharges s % 5 = 4 := by omega
      let x : Lattice := Lattice.latticeOfCharges s hs hcore
      have hsVec : x.sVec = s := Lattice.sVec_latticeOfCharges s hs hcore
      have hQ : Lattice.coreSizeOfCharges s = 5 * x.Q - 1 := by
        have h := Lattice.coreSizeOfCharges_sVec x
        rw [hsVec] at h
        exact h
      have hsumμ : (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.Q := by
        omega
      ⟨⟨x, by
        rw [Lattice.mem_latticeFinset]
        have hnonneg : (0 : ℤ) ≤ ∑ r : Fin 5, ((μ r).card : ℤ) :=
          Finset.sum_nonneg fun r _ ↦ by positivity
        push_cast
        omega⟩,
       ⟨μ, hsumμ, by
        have hcc : x.cc = 1 + s 1 + s 2 - 2 * s 4 := by
          have h := Lattice.cc_eq_runner_charges x
          rw [hsVec] at h
          exact h
        have hcrank : fiveCoreCrank μd = 1 + s 1 + s 2 - 2 * s 4 := by
          have h := hstats.2.2
          rw [diagramOfBeta_betaOfDiagram] at h
          exact h
        have hc : partCrank psub.1 = c := psub.2.2
        unfold partCrank at hc
        have hc' : fiveCoreCrank μd = c := hc
        show x.cc = c
        omega, by
        have hC : x.C = bgConst s := by
          unfold Lattice.C
          rw [hsVec]
        have heps : ∀ r : Fin 5, x.eps r = epsOf (s r) r := by
          intro r
          unfold Lattice.eps
          rw [hsVec]
        have hbg : bgRank μd
            = bgConst s + ∑ r : Fin 5, epsOf (s r) r * bgRank (μ r) := by
          have h := hstats.2.1
          rw [diagramOfBeta_betaOfDiagram] at h
          exact h
        have hj : partBgRank psub.1 = j := psub.2.1
        unfold partBgRank at hj
        have hj' : bgRank μd = j := hj
        show x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j
        rw [hC, Finset.sum_congr rfl (fun r _ ↦ by rw [heps r])]
        omega⟩⟩
    invFun := fun p ↦
      let x : Lattice := p.1.1
      let μ : Fin 5 → YoungDiagram := p.2.1
      have hstats := diagramOfTuple_stats x.sVec x.sum_sVec μ
      have hcard : (diagramOfTuple x.sVec x.sum_sVec μ).card
          = 5 * n + 4 := by
        have h := hstats.1
        have hcore : Lattice.coreSizeOfCharges x.sVec = 5 * x.Q - 1 :=
          Lattice.coreSizeOfCharges_sVec x
        have hsumμ : (∑ r : Fin 5, ((μ r).card : ℤ))
            = (n : ℤ) + 1 - x.Q := p.2.2.1
        apply Nat.cast_injective (R := ℤ)
        push_cast
        push_cast at h
        omega
      ⟨YoungDiagram.equivPartition ⟨diagramOfTuple x.sVec x.sum_sVec μ,
          hcard⟩, by
        constructor
        · unfold partBgRank
          have hof : YoungDiagram.ofPartition
                (YoungDiagram.equivPartition
                  ⟨diagramOfTuple x.sVec x.sum_sVec μ, hcard⟩)
              = diagramOfTuple x.sVec x.sum_sVec μ :=
            YoungDiagram.ofPartition_toPartition hcard
          rw [hof]
          have h := hstats.2.1
          have hC : x.C = bgConst x.sVec := rfl
          have heps : ∀ r : Fin 5, x.eps r = epsOf (x.sVec r) r :=
            fun r ↦ rfl
          have hj : x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j :=
            p.2.2.2.2
          rw [h]
          rw [← hC, Finset.sum_congr rfl (fun r _ ↦ by rw [← heps r])]
          exact hj
        · unfold partCrank
          have hof : YoungDiagram.ofPartition
                (YoungDiagram.equivPartition
                  ⟨diagramOfTuple x.sVec x.sum_sVec μ, hcard⟩)
              = diagramOfTuple x.sVec x.sum_sVec μ :=
            YoungDiagram.ofPartition_toPartition hcard
          rw [hof]
          have h := hstats.2.2
          have hcc : x.cc = 1 + x.sVec 1 + x.sVec 2 - 2 * x.sVec 4 :=
            Lattice.cc_eq_runner_charges x
          have hc : x.cc = c := p.2.2.2.1
          omega⟩
    left_inv := fun psub ↦ by
      apply Subtype.ext
      have hdiagram : ∀ (hs : ∑ r : Fin 5, ((betaOfDiagram
              (YoungDiagram.ofPartition psub.1)).runner 5 r
                (by norm_num) r.2).charge = 0)
            (hcore : Lattice.coreSizeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition psub.1)).runner 5 r
                  (by norm_num) r.2).charge) % 5 = 4)
            (hsum : ∑ r : Fin 5, (Lattice.latticeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition psub.1)).runner 5 r
                  (by norm_num) r.2).charge) hs hcore).sVec r = 0),
          diagramOfTuple
            (Lattice.latticeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition psub.1)).runner 5 r
                  (by norm_num) r.2).charge) hs hcore).sVec hsum
            (fun r ↦ quotientDiagram
              (betaOfDiagram (YoungDiagram.ofPartition psub.1))
                (by norm_num) r)
          = YoungDiagram.ofPartition psub.1 := by
        intro hs hcore hsum
        apply diagramEquivBeta.injective
        apply Subtype.ext
        show betaOfDiagram (diagramOfTuple _ _ _) = _
        rw [betaOfDiagram_diagramOfTuple]
        have hsVec : (Lattice.latticeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition psub.1)).runner 5 r
                  (by norm_num) r.2).charge) hs hcore).sVec
            = fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition psub.1)).runner 5 r
                  (by norm_num) r.2).charge :=
          Lattice.sVec_latticeOfCharges _ _ _
        rw [hsVec]
        have hfun : (fun r : Fin 5 ↦
              (betaOfDiagram (quotientDiagram
                (betaOfDiagram (YoungDiagram.ofPartition psub.1))
                  (by norm_num) r)).shift
                ((betaOfDiagram
                  (YoungDiagram.ofPartition psub.1)).runner 5 r
                    (by norm_num) r.2).charge)
            = fun r : Fin 5 ↦ (betaOfDiagram
                (YoungDiagram.ofPartition psub.1)).runner 5 r
                  (by norm_num) r.2 := by
          funext r
          rw [betaOfDiagram_quotientDiagram]
          exact (runner_eq_shift_quotientBeta _ (by norm_num) r).symm
        rw [hfun, Beta.assemble_runner]
        rfl
      have hsub : (⟨diagramOfTuple
              (Lattice.latticeOfCharges
                (fun r : Fin 5 ↦ ((betaOfDiagram
                  (YoungDiagram.ofPartition psub.1)).runner 5 r
                    (by norm_num) r.2).charge)
                (by
                  have h := Beta.charge_runner_sum
                    (betaOfDiagram (YoungDiagram.ofPartition psub.1))
                    (by norm_num : 0 < 5)
                  rw [charge_betaOfDiagram] at h
                  exact h.symm)
                (by
                  have hstats := beta_five_runner
                    (B := betaOfDiagram
                      (YoungDiagram.ofPartition psub.1))
                    (by rw [charge_betaOfDiagram])
                  have h := hstats.1
                  rw [diagramOfBeta_betaOfDiagram,
                    YoungDiagram.card_ofPartition] at h
                  push_cast at h
                  omega)).sVec (Lattice.sum_sVec _)
              (fun r : Fin 5 ↦ quotientDiagram
                (betaOfDiagram (YoungDiagram.ofPartition psub.1))
                  (by norm_num) r), by
              rw [hdiagram _ _ (Lattice.sum_sVec _)]
              exact YoungDiagram.card_ofPartition psub.1⟩ :
            {μ : YoungDiagram // μ.card = 5 * n + 4})
          = ⟨YoungDiagram.ofPartition psub.1,
              YoungDiagram.card_ofPartition psub.1⟩ :=
        Subtype.ext (hdiagram _ _ (Lattice.sum_sVec _))
      change YoungDiagram.equivPartition ⟨diagramOfTuple _ _ _, _⟩ = psub.1
      exact (congrArg YoungDiagram.equivPartition hsub).trans
        (YoungDiagram.equivPartition.right_inv psub.1)
    right_inv := fun p ↦ by
      have hcard : (diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1).card
          = 5 * n + 4 := by
        have hstats := diagramOfTuple_stats p.1.1.sVec p.1.1.sum_sVec p.2.1
        have h := hstats.1
        have hcore : Lattice.coreSizeOfCharges p.1.1.sVec
            = 5 * p.1.1.Q - 1 :=
          Lattice.coreSizeOfCharges_sVec p.1.1
        have hsumμ : (∑ r : Fin 5, ((p.2.1 r).card : ℤ))
            = (n : ℤ) + 1 - p.1.1.Q := p.2.2.1
        apply Nat.cast_injective (R := ℤ)
        push_cast
        push_cast at h
        omega
      have hx : ∀ (hs : ∑ r : Fin 5, ((betaOfDiagram
              (YoungDiagram.ofPartition (YoungDiagram.equivPartition
                ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1,
                  hcard⟩))).runner 5 r (by norm_num) r.2).charge = 0)
            (hcore : Lattice.coreSizeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition (YoungDiagram.equivPartition
                  ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1,
                    hcard⟩))).runner 5 r (by norm_num) r.2).charge)
                % 5 = 4),
          Lattice.latticeOfCharges
            (fun r : Fin 5 ↦ ((betaOfDiagram
              (YoungDiagram.ofPartition (YoungDiagram.equivPartition
                ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1,
                  hcard⟩))).runner 5 r (by norm_num) r.2).charge)
            hs hcore = p.1.1 := by
        intro hs hcore
        have hs' : (fun r : Fin 5 ↦ ((betaOfDiagram
              (YoungDiagram.ofPartition (YoungDiagram.equivPartition
                ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1,
                  hcard⟩))).runner 5 r (by norm_num) r.2).charge)
            = p.1.1.sVec := by
          funext r
          have hof : YoungDiagram.ofPartition
                (YoungDiagram.equivPartition
                  ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1, hcard⟩)
              = diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1 :=
            YoungDiagram.ofPartition_toPartition hcard
          rw [hof]
          exact runner_charge_diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
            p.2.1 r
        obtain ⟨h0, h1, h2, h3, h4⟩ :=
          Lattice.five_mul_latticeOfCharges _ hs hcore
        have h0' : 5 * (Lattice.latticeOfCharges _ hs hcore).x0
            = 1 + p.1.1.sVec 0 - 3 * p.1.1.sVec 1 - 2 * p.1.1.sVec 2
              - p.1.1.sVec 3 := by
          conv_rhs => rw [← hs']
          exact h0
        have h1' : 5 * (Lattice.latticeOfCharges _ hs hcore).x1
            = 2 - 3 * p.1.1.sVec 0 - p.1.1.sVec 1 - 4 * p.1.1.sVec 2
              - 2 * p.1.1.sVec 3 := by
          conv_rhs => rw [← hs']
          exact h1
        have h2' : 5 * (Lattice.latticeOfCharges _ hs hcore).x2
            = 2 - 3 * p.1.1.sVec 0 - p.1.1.sVec 1 + p.1.1.sVec 2
              - 2 * p.1.1.sVec 3 := by
          conv_rhs => rw [← hs']
          exact h2
        have h3' : 5 * (Lattice.latticeOfCharges _ hs hcore).x3
            = 1 + p.1.1.sVec 0 + 2 * p.1.1.sVec 1 + 3 * p.1.1.sVec 2
              + 4 * p.1.1.sVec 3 := by
          conv_rhs => rw [← hs']
          exact h3
        have h4' : 5 * (Lattice.latticeOfCharges _ hs hcore).x4
            = -1 + 4 * p.1.1.sVec 0 + 3 * p.1.1.sVec 1
              + 2 * p.1.1.sVec 2 + p.1.1.sVec 3 := by
          conv_rhs => rw [← hs']
          exact h4
        have hsum := p.1.1.sum_eq
        have e0 : p.1.1.sVec 0 = p.1.1.x0 + p.1.1.x4 := rfl
        have e1 : p.1.1.sVec 1 = -p.1.1.x0 + p.1.1.x1 + p.1.1.x4 := rfl
        have e2 : p.1.1.sVec 2 = -p.1.1.x1 + p.1.1.x2 := rfl
        have e3 : p.1.1.sVec 3 = -p.1.1.x2 + p.1.1.x3 - p.1.1.x4 := rfl
        rw [e0, e1, e2, e3] at h0' h1' h2' h3' h4'
        apply Lattice.ext <;> omega
      have hsProof : ∑ r : Fin 5, ((betaOfDiagram
              (YoungDiagram.ofPartition (YoungDiagram.equivPartition
                ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1,
                  hcard⟩))).runner 5 r (by norm_num) r.2).charge = 0 := by
        have h := Beta.charge_runner_sum
          (betaOfDiagram (YoungDiagram.ofPartition
            (YoungDiagram.equivPartition
              ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1, hcard⟩)))
          (by norm_num : 0 < 5)
        rw [charge_betaOfDiagram] at h
        exact h.symm
      have hcoreProof : Lattice.coreSizeOfCharges
            (fun r : Fin 5 ↦ ((betaOfDiagram
              (YoungDiagram.ofPartition (YoungDiagram.equivPartition
                ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1,
                  hcard⟩))).runner 5 r (by norm_num) r.2).charge) % 5 = 4 := by
        have hstats := beta_five_runner
          (B := betaOfDiagram (YoungDiagram.ofPartition
            (YoungDiagram.equivPartition
              ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1, hcard⟩)))
          (by rw [charge_betaOfDiagram])
        have h := hstats.1
        rw [diagramOfBeta_betaOfDiagram] at h
        have hof : YoungDiagram.ofPartition
              (YoungDiagram.equivPartition
                ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1, hcard⟩)
            = diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1 :=
          YoungDiagram.ofPartition_toPartition hcard
        rw [hof] at h
        have hstats2 := diagramOfTuple_stats p.1.1.sVec
          p.1.1.sum_sVec p.2.1
        have h2 := hstats2.1
        simp only [quotientDiagram_diagramOfTuple] at h
        have hcoreEq : Lattice.coreSizeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition
                  (YoungDiagram.equivPartition
                    ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
                      p.2.1, hcard⟩))).runner 5 r
                        (by norm_num) r.2).charge)
            = Lattice.coreSizeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
                  p.2.1)).runner 5 r (by norm_num) r.2).charge) := by
          congr 1
          funext r
          rw [hof]
        have hcore : Lattice.coreSizeOfCharges p.1.1.sVec
            = 5 * p.1.1.Q - 1 :=
          Lattice.coreSizeOfCharges_sVec p.1.1
        omega
      have hfst : (⟨Lattice.latticeOfCharges
              (fun r : Fin 5 ↦ ((betaOfDiagram
                (YoungDiagram.ofPartition (YoungDiagram.equivPartition
                  ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1,
                    hcard⟩))).runner 5 r (by norm_num) r.2).charge)
                hsProof hcoreProof,
            by
              rw [hx hsProof hcoreProof]
              exact p.1.2⟩ :
            {x : Lattice // x ∈ Lattice.latticeFinset (n + 1)}) = p.1 :=
        Subtype.ext (hx hsProof hcoreProof)
      refine Sigma.ext ?_ ?_
      · change (⟨Lattice.latticeOfCharges _ _ _, _⟩ :
            {x : Lattice // x ∈ Lattice.latticeFinset (n + 1)}) = p.1
        exact hfst
      · apply (Subtype.heq_iff_coe_eq (fun μ ↦ by
          change ((∑ r : Fin 5, ((μ r).card : ℤ))
                = (n : ℤ) + 1 - (Lattice.latticeOfCharges
                    (fun r : Fin 5 ↦ ((betaOfDiagram
                      (YoungDiagram.ofPartition
                        (YoungDiagram.equivPartition
                          ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
                            p.2.1, hcard⟩))).runner 5 r
                              (by norm_num) r.2).charge)
                    hsProof hcoreProof).Q
              ∧ (Lattice.latticeOfCharges
                    (fun r : Fin 5 ↦ ((betaOfDiagram
                      (YoungDiagram.ofPartition
                        (YoungDiagram.equivPartition
                          ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
                            p.2.1, hcard⟩))).runner 5 r
                              (by norm_num) r.2).charge)
                    hsProof hcoreProof).cc = c
              ∧ (Lattice.latticeOfCharges
                    (fun r : Fin 5 ↦ ((betaOfDiagram
                      (YoungDiagram.ofPartition
                        (YoungDiagram.equivPartition
                          ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
                            p.2.1, hcard⟩))).runner 5 r
                              (by norm_num) r.2).charge)
                    hsProof hcoreProof).C
                + ∑ r : Fin 5, (Lattice.latticeOfCharges
                    (fun r : Fin 5 ↦ ((betaOfDiagram
                      (YoungDiagram.ofPartition
                        (YoungDiagram.equivPartition
                          ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
                            p.2.1, hcard⟩))).runner 5 r
                              (by norm_num) r.2).charge)
                    hsProof hcoreProof).eps r * bgRank (μ r) = j) ↔ _
          rw [hx hsProof hcoreProof])).mpr
        funext r
        show quotientDiagram (betaOfDiagram
            (YoungDiagram.ofPartition (YoungDiagram.equivPartition
              ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1, hcard⟩)))
            (by norm_num) r = p.2.1 r
        have hof : YoungDiagram.ofPartition
              (YoungDiagram.equivPartition
                ⟨diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1, hcard⟩)
            = diagramOfTuple p.1.1.sVec p.1.1.sum_sVec p.2.1 :=
          YoungDiagram.ofPartition_toPartition hcard
        rw [hof]
        exact quotientDiagram_diagramOfTuple p.1.1.sVec p.1.1.sum_sVec
          p.2.1 r }
  unfold crankCoeff
  have hcard : ((Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦
        partBgRank p = j ∧ partCrank p = c)).card : ℤ)
      = (Nat.card {p : Nat.Partition (5 * n + 4) //
          partBgRank p = j ∧ partCrank p = c} : ℤ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, Nat.card_congr hequiv, Nat.card_sigma]
  push_cast
  have hattach : (∑ x : {x : Lattice // x ∈ Lattice.latticeFinset (n + 1)},
        (Nat.card {μ : Fin 5 → YoungDiagram //
          (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.1.Q
            ∧ x.1.cc = c
            ∧ x.1.C + ∑ r : Fin 5, x.1.eps r * bgRank (μ r) = j} : ℤ))
      = ∑ x ∈ Lattice.latticeFinset (n + 1),
        (Nat.card {μ : Fin 5 → YoungDiagram //
          (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.Q
            ∧ x.cc = c
            ∧ x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j} : ℤ) :=
    Finset.sum_attach _ (fun x : Lattice ↦
      (Nat.card {μ : Fin 5 → YoungDiagram //
        (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.Q
          ∧ x.cc = c
          ∧ x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j} : ℤ))
  rw [hattach]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hcc : x.cc = c
  · rw [if_pos hcc]
    have hequiv2 : {μ : Fin 5 → YoungDiagram //
          (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.Q
            ∧ x.cc = c
            ∧ x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j}
        ≃ {μ : Fin 5 → YoungDiagram //
          (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.Q
            ∧ x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j} := {
      toFun := fun μ ↦ ⟨μ.1, μ.2.1, μ.2.2.2⟩
      invFun := fun μ ↦ ⟨μ.1, μ.2.1, hcc, μ.2.2⟩
      left_inv := fun μ ↦ rfl
      right_inv := fun μ ↦ rfl }
    rw [Nat.card_congr hequiv2]
    exact muTupleCount_eq_wCoeff x ((n : ℤ) + 1 - x.Q) j
  · rw [if_neg hcc]
    have hempty : IsEmpty {μ : Fin 5 → YoungDiagram //
          (∑ r : Fin 5, ((μ r).card : ℤ)) = (n : ℤ) + 1 - x.Q
            ∧ x.cc = c
            ∧ x.C + ∑ r : Fin 5, x.eps r * bgRank (μ r) = j} :=
      ⟨fun μ ↦ absurd μ.2.2.1 hcc⟩
    haveI := hempty
    rw [Nat.card_of_isEmpty]
    simp

end Opac005
