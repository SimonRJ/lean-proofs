module

public import Opac005.Basic

@[expose] public section

/-!
# Beta sets (Maya diagrams)

A beta set is a subset of `ℤ` differing finitely from `{z | z < 0}`.
Partitions correspond to beta sets of charge zero via
`B = {rowLen i - i - 1 | i}`.  Size, BG-rank and the five-core crank are
additive functionals of `B`, which makes the runner (core–quotient)
decomposition a matter of partitioning a finite symmetric difference.
-/

namespace Opac005

open scoped symmDiff
open Classical

/-- The beta set of the empty partition. -/
def B0 : Set ℤ := {z | z < 0}

theorem mem_B0 {z : ℤ} : z ∈ B0 ↔ z < 0 := Iff.rfl

/-- A beta set: a subset of `ℤ` differing finitely from `B0`. -/
structure Beta where
  carrier : Set ℤ
  finite_symmDiff : (carrier ∆ B0).Finite

namespace Beta

instance : SetLike Beta ℤ where
  coe B := B.carrier
  coe_injective B C h := by
    cases B; cases C; simp_all

@[ext]
theorem ext {B C : Beta} (h : ∀ z, z ∈ B ↔ z ∈ C) : B = C :=
  SetLike.ext h

theorem mem_carrier {B : Beta} {z : ℤ} : z ∈ B.carrier ↔ z ∈ B := Iff.rfl

theorem finite_pos (B : Beta) : (B.carrier \ B0).Finite :=
  B.finite_symmDiff.subset (fun z hz ↦ by
    simp only [Set.mem_diff, B0, Set.mem_setOf_eq] at hz
    simp [Set.mem_symmDiff, B0, hz.1, hz.2])

theorem finite_gap (B : Beta) : (B0 \ B.carrier).Finite :=
  B.finite_symmDiff.subset (fun z hz ↦ by
    simp only [Set.mem_diff, B0, Set.mem_setOf_eq] at hz
    simp [Set.mem_symmDiff, B0, hz.1, hz.2])

/-- Positive beads: elements of `B` that are `≥ 0`. -/
noncomputable def pos (B : Beta) : Finset ℤ :=
  B.finite_pos.toFinset

/-- Gaps: negative integers not in `B`. -/
noncomputable def gap (B : Beta) : Finset ℤ :=
  B.finite_gap.toFinset

@[simp]
theorem mem_pos {B : Beta} {z : ℤ} : z ∈ B.pos ↔ z ∈ B ∧ 0 ≤ z := by
  simp only [pos, Set.Finite.mem_toFinset, Set.mem_diff, B0, Set.mem_setOf_eq, not_lt]
  exact Iff.rfl

@[simp]
theorem mem_gap {B : Beta} {z : ℤ} : z ∈ B.gap ↔ z ∉ B ∧ z < 0 := by
  simp only [gap, Set.Finite.mem_toFinset, Set.mem_diff, B0, Set.mem_setOf_eq]; tauto

/-- Charge: `#positive beads - #gaps`. -/
noncomputable def charge (B : Beta) : ℤ := B.pos.card - B.gap.card

/-- Additive functional `F_φ(B) = Σ_{b ∈ B\B0} φ b - Σ_{b ∈ B0\B} φ b`. -/
noncomputable def F (φ : ℤ → ℤ) (B : Beta) : ℤ :=
  ∑ b ∈ B.pos, φ b - ∑ b ∈ B.gap, φ b

theorem F_add (φ ψ : ℤ → ℤ) (B : Beta) : F (fun b ↦ φ b + ψ b) B = F φ B + F ψ B := by
  simp [F, Finset.sum_add_distrib]; ring

theorem F_sub (φ ψ : ℤ → ℤ) (B : Beta) : F (fun b ↦ φ b - ψ b) B = F φ B - F ψ B := by
  simp [F, Finset.sum_sub_distrib]; ring

theorem F_const (c : ℤ) (B : Beta) : F (fun _ ↦ c) B = c * B.charge := by
  simp [F, charge, Finset.sum_const, nsmul_eq_mul]; ring

theorem F_one (B : Beta) : F (fun _ ↦ 1) B = B.charge := by
  simpa using F_const 1 B

/-- Indicator of a beta set, as an integer. -/
noncomputable def ind (B : Beta) (z : ℤ) : ℤ := by classical exact if z ∈ B then 1 else 0

theorem ind_B0 (z : ℤ) : (if z ∈ B0 then (1 : ℤ) else 0) = if z < 0 then 1 else 0 := by by_cases h : z < 0 <;> simp [B0, h]

/-- There is a bound outside which `B` agrees with `B0`. -/
theorem exists_bound (B : Beta) :
    ∃ N : ℕ, (∀ z : ℤ, N < z → z ∉ B) ∧ ∀ z : ℤ, z < -(N : ℤ) → z ∈ B := by
  obtain ⟨N, hN⟩ := B.finite_symmDiff.bddAbove
  obtain ⟨M, hM⟩ := B.finite_symmDiff.bddBelow
  refine ⟨N.natAbs + M.natAbs + 1, ?_, ?_⟩
  · intro z hz
    by_contra hzB
    have : z ∈ B.carrier ∆ B0 := by
      simp only [Set.mem_symmDiff, B0, Set.mem_setOf_eq]
      exact Or.inl ⟨hzB, by omega⟩
    have hle : z ≤ N := hN this
    have h1 : (N : ℤ) ≤ N.natAbs := Int.le_natAbs
    omega
  · intro z hz
    by_contra hzB
    have : z ∈ B.carrier ∆ B0 := by
      simp only [Set.mem_symmDiff, B0, Set.mem_setOf_eq]
      exact Or.inr ⟨by omega, hzB⟩
    have hle : M ≤ z := hM this
    have h1 : -(M.natAbs : ℤ) ≤ M := by
      have := Int.le_natAbs (a := -M); omega
    omega

/-- Interval-sum representation of `F`, for a large enough interval. -/
theorem F_eq_sum_Icc {B : Beta} {N : ℕ}
    (hN : ∀ z : ℤ, (N : ℤ) < z → z ∉ B)
    (hN' : ∀ z : ℤ, z < -(N : ℤ) → z ∈ B) (φ : ℤ → ℤ) :
    F φ B = ∑ z ∈ Finset.Icc (-(N : ℤ)) N,
      φ z * (ind B z - (if z < 0 then 1 else 0)) := by
  have hpos : B.pos ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro z hz
    rw [mem_pos] at hz
    simp only [Finset.mem_Icc]
    refine ⟨by omega, ?_⟩; by_contra h; push_neg at h; exact hN z h hz.1
  have hgap : B.gap ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro z hz
    rw [mem_gap] at hz
    simp only [Finset.mem_Icc]
    refine ⟨?_, by omega⟩; by_contra h; push_neg at h; exact hz.1 (hN' z h)
  have hdisj : Disjoint B.pos B.gap := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_pos] at hz1; rw [mem_gap] at hz2; omega
  have hunion : B.pos ∪ B.gap ⊆ Finset.Icc (-(N : ℤ)) N :=
    Finset.union_subset hpos hgap
  have hsum : ∑ z ∈ Finset.Icc (-(N : ℤ)) N,
        φ z * (ind B z - (if z < 0 then 1 else 0)) =
      ∑ z ∈ B.pos, φ z * (ind B z - (if z < 0 then 1 else 0)) +
      ∑ z ∈ B.gap, φ z * (ind B z - (if z < 0 then 1 else 0)) := by
    rw [← Finset.sum_union hdisj]
    symm
    apply Finset.sum_subset hunion
    intro z _ hz
    simp only [Finset.mem_union, mem_pos, mem_gap, not_or, not_and] at hz
    by_cases hzB : z ∈ B
    · have hz0 : z < 0 := by
        by_contra h; exact hz.1 hzB (by omega)
      simp [ind, hzB, hz0]
    · have hz0 : ¬ z < 0 := fun h ↦ hz.2 hzB h
      simp [ind, hzB, hz0]
  rw [F, hsum]
  have h1 : ∑ z ∈ B.pos, φ z * (ind B z - (if z < 0 then 1 else 0)) =
      ∑ z ∈ B.pos, φ z := by
    apply Finset.sum_congr rfl
    intro z hz; rw [mem_pos] at hz; simp [ind, hz.1, show ¬ z < 0 by omega]
  have h2 : ∑ z ∈ B.gap, φ z * (ind B z - (if z < 0 then 1 else 0)) =
      -∑ z ∈ B.gap, φ z := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z hz; rw [mem_gap] at hz; simp [ind, hz.1, hz.2]
  rw [h1, h2]; ring

/-- Shift a beta set by `t`: `shift B t = {b + t | b ∈ B}`. -/
def shift (B : Beta) (t : ℤ) : Beta where
  carrier := {z | z - t ∈ B}
  finite_symmDiff := by
    obtain ⟨N, hN, hN'⟩ := B.exists_bound
    apply Set.Finite.subset (Finset.finite_toSet
      (Finset.Icc (-((N : ℤ) + t.natAbs + 1)) ((N : ℤ) + t.natAbs + 1)))
    intro z hz
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hcon
    have hcon : z < -((N : ℤ) + t.natAbs + 1) ∨ (N : ℤ) + t.natAbs + 1 < z := by
      by_contra hc; push_neg at hc; exact hcon ⟨by omega, by omega⟩
    simp only [Set.mem_symmDiff, Set.mem_setOf_eq, B0] at hz
    have ht1 : -(t.natAbs : ℤ) ≤ t := by
      have := Int.le_natAbs (a := -t); omega
    have ht2 : t ≤ t.natAbs := Int.le_natAbs
    rcases hcon with h | h
    · -- z very negative: z - t < -N, so z - t ∈ B and z < 0
      have h1 : z - t ∈ B := hN' _ (by omega)
      rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · omega
      · exact h3 h1
    · have h1 : z - t ∉ B := hN _ (by omega)
      rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact h1 h2
      · omega

@[simp]
theorem mem_shift {B : Beta} {t z : ℤ} : z ∈ B.shift t ↔ z - t ∈ B := Iff.rfl

theorem shift_zero (B : Beta) : B.shift 0 = B := by
  ext z; simp

theorem shift_shift (B : Beta) (s t : ℤ) : (B.shift s).shift t = B.shift (s + t) := by
  ext z; simp only [mem_shift]; rw [show z - (s + t) = z - t - s by ring]

theorem F_shift_one (φ : ℤ → ℤ) (B : Beta) :
    F φ (B.shift 1) = F (fun b ↦ φ (b + 1)) B + φ 0 := by
  have hinj : ∀ s : Finset ℤ, Set.InjOn (· + 1 : ℤ → ℤ) s :=
    fun s a _ b _ h ↦ by simpa using h
  by_cases h1 : (-1 : ℤ) ∈ B
  · have hpos : (B.shift 1).pos = B.pos.image (· + 1) ∪ {0} := by
      ext z
      simp only [mem_pos, mem_shift, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hz0⟩
        by_cases hz1 : z = 0
        · exact Or.inr hz1
        · exact Or.inl ⟨z - 1, ⟨hz, by omega⟩, by ring⟩
      · rintro (⟨b, ⟨hb, hb0⟩, rfl⟩ | rfl)
        · constructor <;> [simpa using hb; omega]
        · constructor <;> [simpa using h1; omega]
    have hgap : (B.shift 1).gap = B.gap.image (· + 1) := by
      ext z
      simp only [mem_gap, mem_shift, Finset.mem_image]
      constructor
      · rintro ⟨hz, hz0⟩
        exact ⟨z - 1, ⟨hz, by omega⟩, by ring⟩
      · rintro ⟨b, ⟨hb, hb0⟩, rfl⟩
        constructor
        · simpa using hb
        · by_contra h; push_neg at h
          have : b = -1 := by omega
          exact hb (this ▸ h1)
    have hdisj : Disjoint (B.pos.image (· + 1)) ({0} : Finset ℤ) := by
      rw [Finset.disjoint_left]
      intro z hz hz2
      simp only [Finset.mem_image, mem_pos] at hz
      obtain ⟨b, ⟨-, hb0⟩, rfl⟩ := hz
      simp at hz2; omega
    rw [F, hpos, hgap, Finset.sum_union hdisj, Finset.sum_image (hinj _),
      Finset.sum_image (hinj _)]
    simp [F]; ring
  · have hpos : (B.shift 1).pos = B.pos.image (· + 1) := by
      ext z
      simp only [mem_pos, mem_shift, Finset.mem_image]
      constructor
      · rintro ⟨hz, hz0⟩
        refine ⟨z - 1, ⟨hz, ?_⟩, by ring⟩
        by_contra h; push_neg at h
        have : z - 1 = -1 := by omega
        exact h1 (this ▸ hz)
      · rintro ⟨b, ⟨hb, hb0⟩, rfl⟩
        constructor <;> [simpa using hb; omega]
    have hgap : (B.shift 1).gap = B.gap.image (· + 1) \ {0} := by
      ext z
      simp only [mem_gap, mem_shift, Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hz0⟩
        exact ⟨⟨z - 1, ⟨hz, by omega⟩, by ring⟩, by omega⟩
      · rintro ⟨⟨b, ⟨hb, hb0⟩, rfl⟩, hz⟩
        constructor <;> [simpa using hb; omega]
    have hsub : ({0} : Finset ℤ) ⊆ B.gap.image (· + 1) := by
      simp only [Finset.singleton_subset_iff, Finset.mem_image, mem_gap]
      exact ⟨-1, ⟨h1, by omega⟩, by norm_num⟩
    have hsum := Finset.sum_sdiff hsub (f := φ)
    simp only [Finset.sum_singleton] at hsum
    have hgapimg : ∑ b ∈ B.gap.image (· + 1), φ b = ∑ b ∈ B.gap, φ (b + 1) :=
      Finset.sum_image (hinj _)
    rw [F, hpos, hgap, Finset.sum_image (hinj _)]
    simp only [F]
    linarith [hsum, hgapimg]

/-- Boundary term in the shift formula. -/
noncomputable def boundary (φ : ℤ → ℤ) (t : ℤ) : ℤ :=
  if 0 ≤ t then ∑ c ∈ Finset.range t.toNat, φ c
  else -∑ c ∈ Finset.Ico t 0, φ c

theorem boundary_zero (φ : ℤ → ℤ) : boundary φ 0 = 0 := by simp [boundary]

theorem boundary_succ (φ : ℤ → ℤ) (t : ℤ) :
    boundary φ (t + 1) = boundary φ t + φ t := by
  by_cases ht : 0 ≤ t
  · have h1 : (t + 1).toNat = t.toNat + 1 := by omega
    have h2 : ((t.toNat : ℤ)) = t := Int.toNat_of_nonneg ht
    simp [boundary, ht, show (0 : ℤ) ≤ t + 1 by omega, h1, Finset.sum_range_succ, h2]
  · by_cases ht1 : t = -1
    · subst ht1; norm_num [boundary, show Finset.Ico (-1 : ℤ) 0 = {-1} from by decide]
    · have : ¬ (0 : ℤ) ≤ t + 1 := by omega
      simp only [boundary, ht, this, ↓reduceIte]
      have hIco : Finset.Ico t 0 = insert t (Finset.Ico (t + 1) 0) := by
        ext z; simp; omega
      rw [hIco, Finset.sum_insert (by simp)]
      ring

theorem boundary_add_one (φ : ℤ → ℤ) (t : ℤ) :
    boundary (fun b ↦ φ (b + 1)) t = boundary φ (t + 1) - φ 0 := by
  induction t using Int.induction_on with
  | zero =>
      have h := boundary_succ φ 0
      simp [boundary_zero] at h ⊢
      linarith [h]
  | succ n ih =>
      have h1 := boundary_succ (fun b ↦ φ (b + 1)) n
      have h2 := boundary_succ φ (n + 1)
      push_cast at h1 h2 ih ⊢
      linarith [h1, h2, ih]
  | pred n ih =>
      have h1 := boundary_succ (fun b ↦ φ (b + 1)) (-(n : ℤ) - 1)
      have h2 := boundary_succ φ (-(n : ℤ))
      push_cast at h1 h2 ih ⊢
      ring_nf at h1 h2 ih ⊢
      linarith [h1, h2, ih]

theorem boundary_sub_one (φ : ℤ → ℤ) (t : ℤ) :
    boundary (fun b ↦ φ (b - 1)) t = boundary φ (t - 1) + φ (-1) := by
  induction t using Int.induction_on with
  | zero =>
      have h := boundary_succ φ (-1)
      simp [boundary_zero] at h ⊢
      linarith [h]
  | succ n ih =>
      have h1 := boundary_succ (fun b ↦ φ (b - 1)) n
      have h2 := boundary_succ φ ((n : ℤ) - 1)
      push_cast at h1 h2 ih ⊢
      ring_nf at h1 h2 ih ⊢
      linarith [h1, h2, ih]
  | pred n ih =>
      have h1 := boundary_succ (fun b ↦ φ (b - 1)) (-(n : ℤ) - 1)
      have h2 := boundary_succ φ (-(n : ℤ) - 2)
      push_cast at h1 h2 ih ⊢
      ring_nf at h1 h2 ih ⊢
      linarith [h1, h2, ih]

theorem F_shift_neg_one (φ : ℤ → ℤ) (B : Beta) :
    F φ (B.shift (-1)) = F (fun b ↦ φ (b - 1)) B - φ (-1) := by
  have h := F_shift_one (fun b ↦ φ (b - 1)) (B.shift (-1))
  have h1 : (B.shift (-1)).shift 1 = B := by
    rw [shift_shift]; simp [shift_zero]
  rw [h1] at h
  have h2 : (fun b ↦ φ (b + 1 - 1)) = φ := by funext b; congr 1; ring
  rw [h2] at h
  norm_num at h
  linarith

theorem F_shift (φ : ℤ → ℤ) (B : Beta) (t : ℤ) :
    F φ (B.shift t) = F (fun b ↦ φ (b + t)) B + boundary φ t := by
  have key : ∀ (φ : ℤ → ℤ) (n : ℕ),
      F φ (B.shift n) = F (fun b ↦ φ (b + n)) B + boundary φ n ∧
      F φ (B.shift (-(n : ℤ))) = F (fun b ↦ φ (b + (-(n : ℤ)))) B +
        boundary φ (-(n : ℤ)) := by
    intro φ n
    induction n generalizing φ with
    | zero => simp [boundary_zero, shift_zero]
    | succ n ih =>
        constructor
        · have h1 : B.shift ((n + 1 : ℕ) : ℤ) = (B.shift n).shift 1 := by
            rw [shift_shift]; congr 1
          rw [h1, F_shift_one, (ih (fun b ↦ φ (b + 1))).1]
          have hF : F (fun b ↦ φ (b + (n : ℤ) + 1)) B =
              F (fun b ↦ φ (b + ((n + 1 : ℕ) : ℤ))) B := by
            congr 1; funext b; congr 1; omega
          have hb : boundary (fun b ↦ φ (b + 1)) (n : ℤ) =
              boundary φ ((n + 1 : ℕ) : ℤ) - φ 0 := by
            have := boundary_add_one φ n
            push_cast; exact this
          rw [hF, hb]; ring
        · have h1 : B.shift (-((n + 1 : ℕ) : ℤ)) = (B.shift (-(n : ℤ))).shift (-1) := by
            rw [shift_shift]; congr 1; omega
          rw [h1, F_shift_neg_one, (ih (fun b ↦ φ (b - 1))).2]
          have hF : F (fun b ↦ φ (b + (-(n : ℤ)) - 1)) B =
              F (fun b ↦ φ (b + (-((n + 1 : ℕ) : ℤ)))) B := by
            simp only [Nat.cast_add, Nat.cast_one]; congr 1; funext b; congr 1; ring
          have hb : boundary (fun b ↦ φ (b - 1)) (-(n : ℤ)) =
              boundary φ (-((n + 1 : ℕ) : ℤ)) + φ (-1) := by
            have := boundary_sub_one φ (-(n : ℤ))
            convert this using 2; push_cast; ring
          rw [hF, hb]; ring
  by_cases ht : 0 ≤ t
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by simp [ht]⟩
    exact (key φ n).1
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = -(n : ℤ) :=
      ⟨(-t).toNat, by omega⟩
    exact (key φ n).2

theorem charge_shift (B : Beta) (t : ℤ) : (B.shift t).charge = B.charge + t := by
  have h := F_shift (fun _ ↦ 1) B t
  rw [F_one, F_one] at h
  have hb : boundary (fun _ ↦ (1 : ℤ)) t = t := by
    by_cases ht : 0 ≤ t <;> simp [boundary, ht, Finset.sum_const, Int.card_Ico] <;> omega
  rw [hb] at h
  exact h

/-- Runner `r` of the `t`-abacus: levels `k` with `t*k + r ∈ B`. -/
def runner (B : Beta) (t r : ℕ) (ht : 0 < t) (hr : r < t) : Beta where
  carrier := {k | (t : ℤ) * k + r ∈ B}
  finite_symmDiff := by
    obtain ⟨N, hN, hN'⟩ := B.exists_bound
    apply Set.Finite.subset (Finset.finite_toSet (Finset.Icc (-(N : ℤ) - 1) (N + 1)))
    intro z hz
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hcon
    have hcon : z < -(N : ℤ) - 1 ∨ (N : ℤ) + 1 < z := by
      by_contra hc; push_neg at hc; exact hcon ⟨by omega, by omega⟩
    simp only [Set.mem_symmDiff, Set.mem_setOf_eq, B0] at hz
    have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
    have hr1 : (r : ℤ) < t := by exact_mod_cast hr
    rcases hcon with h | h
    · have h1 : (t : ℤ) * z + r ∈ B := by
        apply hN'
        nlinarith [h, ht1, hr1, show (0 : ℤ) ≤ r by positivity]
      rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · omega
      · exact h3 h1
    · have h1 : (t : ℤ) * z + r ∉ B := by
        apply hN
        nlinarith [h, ht1, show (0 : ℤ) ≤ r by positivity]
      rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact h1 h2
      · omega

@[simp]
theorem mem_runner {B : Beta} {t r : ℕ} {ht : 0 < t} {hr : r < t} {k : ℤ} :
    k ∈ B.runner t r ht hr ↔ (t : ℤ) * k + r ∈ B := Iff.rfl

/-- Assemble a beta set from its runners. -/
def assemble (t : ℕ) (ht : 0 < t) (C : Fin t → Beta) : Beta where
  carrier := {b | ∃ r : Fin t, ∃ k ∈ C r, b = (t : ℤ) * k + r}
  finite_symmDiff := by
    -- bound each runner
    have hex : ∀ r : Fin t, ∃ N : ℕ, (∀ z : ℤ, N < z → z ∉ C r) ∧
        ∀ z : ℤ, z < -(N : ℤ) → z ∈ C r := fun r ↦ (C r).exists_bound
    choose N hN using hex
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ r : Fin t, N r ≤ M := by
      refine ⟨∑ r : Fin t, N r, fun r ↦ ?_⟩
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    apply Set.Finite.subset (Finset.finite_toSet
      (Finset.Icc (-((t : ℤ) * M + t + 1)) ((t : ℤ) * M + t + 1)))
    intro z hz
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hcon
    have hcon : z < -((t : ℤ) * M + t + 1) ∨ (t : ℤ) * M + t + 1 < z := by
      by_contra hc; push_neg at hc; exact hcon ⟨by omega, by omega⟩
    simp only [Set.mem_symmDiff, Set.mem_setOf_eq, B0] at hz
    have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
    rcases hcon with h | h
    · -- z very negative: write z = t*k + r, then k < -M, so k ∈ C r
      obtain ⟨r, hr, k, hk⟩ : ∃ r : ℕ, r < t ∧ ∃ k : ℤ, z = (t : ℤ) * k + r := by
        refine ⟨(z % t).toNat, by
          have h1 : z % (t : ℤ) < t := Int.emod_lt_of_pos z (by exact_mod_cast ht)
          have h2 : 0 ≤ z % (t : ℤ) := Int.emod_nonneg z (by positivity)
          omega, z / t, by
          have h1 : (t : ℤ) * (z / t) + z % t = z := Int.mul_ediv_add_emod z t
          have h2 : ((z % (t : ℤ)).toNat : ℤ) = z % t := by
            apply Int.toNat_of_nonneg
            exact Int.emod_nonneg z (by positivity)
          omega⟩
      have hkC : k ∈ C ⟨r, hr⟩ := by
        apply (hN ⟨r, hr⟩).2
        have hMr : (N ⟨r, hr⟩ : ℤ) ≤ M := by exact_mod_cast hM ⟨r, hr⟩
        by_contra hc
        push_neg at hc
        have hkM : -(M : ℤ) ≤ k := by omega
        have hmul : (t : ℤ) * (-(M : ℤ)) ≤ (t : ℤ) * k :=
          mul_le_mul_of_nonneg_left hkM (by positivity)
        have hr1 : (r : ℤ) < t := by exact_mod_cast hr
        ring_nf at hmul
        omega
      have htm : (0 : ℤ) ≤ (t : ℤ) * M := by positivity
      rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · omega
      · exact h3 ⟨⟨r, hr⟩, k, hkC, hk⟩
    · rcases hz with ⟨⟨r, k, hkC, rfl⟩, h3⟩ | ⟨h2, h3⟩
      · have hk : k ≤ M := by
          by_contra hc; push_neg at hc
          exact (hN r).1 k (by
            have hMr : (N r : ℤ) ≤ M := by exact_mod_cast hM r
            omega) hkC
        have hr1 : (r : ℤ) < t := by exact_mod_cast r.2
        nlinarith [h, hk, ht1, hr1, show (0 : ℤ) ≤ (r : ℕ) by positivity]
      · have htm : (0 : ℤ) ≤ (t : ℤ) * M := by positivity
        omega

@[simp]
theorem mem_assemble {t : ℕ} {ht : 0 < t} {C : Fin t → Beta} {b : ℤ} :
    b ∈ assemble t ht C ↔ ∃ r : Fin t, ∃ k ∈ C r, b = (t : ℤ) * k + r := Iff.rfl

theorem runner_assemble {t : ℕ} (ht : 0 < t) (C : Fin t → Beta) (r : Fin t) :
    (assemble t ht C).runner t r ht r.2 = C r := by
  ext k
  simp only [mem_runner, mem_assemble]
  constructor
  · rintro ⟨r', k', hk', h⟩
    have hmod : (r' : ℤ) = r := by
      have h1 : ((t : ℤ) * k + r) % t = r := by
        have e : ((t : ℤ) * k + r) % t = (r : ℤ) % t := by
          rw [Int.add_comm, Int.add_mul_emod_self_left]
        rw [e, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
      have h2 : ((t : ℤ) * k' + r') % t = r' := by
        have e : ((t : ℤ) * k' + r') % t = (r' : ℤ) % t := by
          rw [Int.add_comm, Int.add_mul_emod_self_left]
        rw [e, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r'.2)]
      rw [h] at h1
      omega
    have hr' : r' = r := by
      apply Fin.ext
      exact_mod_cast hmod
    subst hr'
    have hk : k' = k := by
      have ht0 : (t : ℤ) ≠ 0 := by positivity
      have : (t : ℤ) * k' = (t : ℤ) * k := by linarith [h]
      exact mul_left_cancel₀ ht0 this
    rwa [hk] at hk'
  · intro hk
    exact ⟨r, k, hk, rfl⟩

theorem assemble_runner (B : Beta) {t : ℕ} (ht : 0 < t) :
    assemble t ht (fun r : Fin t ↦ B.runner t r ht r.2) = B := by
  ext b
  simp only [mem_assemble, mem_runner]
  constructor
  · rintro ⟨r, k, hk, rfl⟩
    exact hk
  · intro hb
    refine ⟨⟨(b % t).toNat, by
      have h1 : b % (t : ℤ) < t := Int.emod_lt_of_pos b (by exact_mod_cast ht)
      have h2 : 0 ≤ b % (t : ℤ) := Int.emod_nonneg b (by positivity)
      omega⟩, b / t, ?_, ?_⟩
    · have h1 : (t : ℤ) * (b / t) + b % t = b := Int.mul_ediv_add_emod b t
      have h2 : ((b % (t : ℤ)).toNat : ℤ) = b % t :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by positivity))
      rw [h2, h1]
      exact hb
    · have h1 : (t : ℤ) * (b / t) + b % t = b := Int.mul_ediv_add_emod b t
      have h2 : ((b % (t : ℤ)).toNat : ℤ) = b % t :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by positivity))
      rw [h2]
      omega


theorem pos_eq_biUnion_runner (B : Beta) {t : ℕ} (ht : 0 < t) :
    B.pos = (Finset.univ : Finset (Fin t)).biUnion
      (fun r : Fin t ↦ (B.runner t r ht r.2).pos.image (fun k ↦ (t : ℤ) * k + r)) := by
  ext b
  simp only [mem_pos, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_runner]
  constructor
  · rintro ⟨hb, hb0⟩
    refine ⟨⟨(b % t).toNat, by
      have h1 : b % (t : ℤ) < t := Int.emod_lt_of_pos b (by exact_mod_cast ht)
      have h2 : 0 ≤ b % (t : ℤ) := Int.emod_nonneg b (by positivity)
      omega⟩, b / t, ⟨?_, ?_⟩, ?_⟩
    · have h1 : (t : ℤ) * (b / t) + b % t = b := Int.mul_ediv_add_emod b t
      have h2 : ((b % (t : ℤ)).toNat : ℤ) = b % t :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by positivity))
      rw [h2, h1]; exact hb
    · exact Int.ediv_nonneg hb0 (by positivity)
    · have h1 : (t : ℤ) * (b / t) + b % t = b := Int.mul_ediv_add_emod b t
      have h2 : ((b % (t : ℤ)).toNat : ℤ) = b % t :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by positivity))
      rw [h2]; omega
  · rintro ⟨r, k, ⟨hk, hk0⟩, rfl⟩
    constructor
    · exact hk
    · have ht1 : (0 : ℤ) ≤ t := by positivity
      nlinarith [hk0, ht1, show (0 : ℤ) ≤ (r : ℕ) by positivity]

theorem gap_eq_biUnion_runner (B : Beta) {t : ℕ} (ht : 0 < t) :
    B.gap = (Finset.univ : Finset (Fin t)).biUnion
      (fun r : Fin t ↦ (B.runner t r ht r.2).gap.image (fun k ↦ (t : ℤ) * k + r)) := by
  ext b
  simp only [mem_gap, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_runner]
  constructor
  · rintro ⟨hb, hb0⟩
    refine ⟨⟨(b % t).toNat, by
      have h1 : b % (t : ℤ) < t := Int.emod_lt_of_pos b (by exact_mod_cast ht)
      have h2 : 0 ≤ b % (t : ℤ) := Int.emod_nonneg b (by positivity)
      omega⟩, b / t, ⟨?_, ?_⟩, ?_⟩
    · have h1 : (t : ℤ) * (b / t) + b % t = b := Int.mul_ediv_add_emod b t
      have h2 : ((b % (t : ℤ)).toNat : ℤ) = b % t :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by positivity))
      rw [h2, h1]; exact hb
    · -- b / t < 0 since b < 0 < t
      by_contra h
      push_neg at h
      have h1 : (t : ℤ) * (b / t) + b % t = b := Int.mul_ediv_add_emod b t
      have h2 : 0 ≤ b % (t : ℤ) := Int.emod_nonneg b (by positivity)
      have h3 : (0 : ℤ) ≤ (t : ℤ) * (b / t) :=
        mul_nonneg (by positivity) h
      omega
    · have h1 : (t : ℤ) * (b / t) + b % t = b := Int.mul_ediv_add_emod b t
      have h2 : ((b % (t : ℤ)).toNat : ℤ) = b % t :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by positivity))
      rw [h2]; omega
  · rintro ⟨r, k, ⟨hk, hk0⟩, rfl⟩
    constructor
    · exact hk
    · have hr1 : (r : ℤ) < t := by exact_mod_cast r.2
      have h1 : (t : ℤ) * k ≤ -(t : ℤ) := by
        have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
          (show (0 : ℤ) ≤ t by positivity)
        simpa using this
      omega

theorem disjoint_runner_images {t : ℕ} (ht : 0 < t) (s : Fin t → Finset ℤ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin t)))
      (fun r : Fin t ↦ (s r).image (fun k ↦ (t : ℤ) * k + r)) := by
  intro r _ r' _ hrr
  rw [Function.onFun, Finset.disjoint_left]
  intro b hb1 hb2
  simp only [Finset.mem_image] at hb1 hb2
  obtain ⟨k, -, rfl⟩ := hb1
  obtain ⟨k', -, h⟩ := hb2
  apply hrr
  have hmod : (r : ℤ) = r' := by
    have h1 : ((t : ℤ) * k + r) % t = r := by
      have e : ((t : ℤ) * k + r) % t = (r : ℤ) % t := by
        rw [Int.add_comm, Int.add_mul_emod_self_left]
      rw [e, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
    have h2 : ((t : ℤ) * k' + r') % t = r' := by
      have e : ((t : ℤ) * k' + r') % t = (r' : ℤ) % t := by
        rw [Int.add_comm, Int.add_mul_emod_self_left]
      rw [e, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r'.2)]
    rw [← h] at h1
    omega
  apply Fin.ext
  exact_mod_cast hmod

/-- Additive functionals decompose over runners. -/
theorem F_runner (φ : ℤ → ℤ) (B : Beta) {t : ℕ} (ht : 0 < t) :
    F φ B = ∑ r : Fin t, F (fun k ↦ φ ((t : ℤ) * k + r)) (B.runner t r ht r.2) := by
  have hinj : ∀ (r : Fin t) (s : Finset ℤ),
      Set.InjOn (fun k ↦ (t : ℤ) * k + r) s := by
    intro r s a _ b _ h
    have ht0 : (t : ℤ) ≠ 0 := by positivity
    have : (t : ℤ) * a = (t : ℤ) * b := by linarith [h]
    exact mul_left_cancel₀ ht0 this
  rw [F, pos_eq_biUnion_runner B ht, gap_eq_biUnion_runner B ht,
    Finset.sum_biUnion (disjoint_runner_images ht _),
    Finset.sum_biUnion (disjoint_runner_images ht _)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_image (hinj r _), Finset.sum_image (hinj r _)]
  rfl

theorem charge_runner_sum (B : Beta) {t : ℕ} (ht : 0 < t) :
    B.charge = ∑ r : Fin t, (B.runner t r ht r.2).charge := by
  have h := F_runner (fun _ ↦ 1) B ht
  rw [F_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro r _
  rw [← F_one]

theorem F_assemble (φ : ℤ → ℤ) {t : ℕ} (ht : 0 < t) (C : Fin t → Beta) :
    F φ (assemble t ht C) =
      ∑ r : Fin t, F (fun k ↦ φ ((t : ℤ) * k + r)) (C r) := by
  rw [F_runner φ (assemble t ht C) ht]
  apply Finset.sum_congr rfl
  intro r _
  rw [runner_assemble ht C r]

theorem charge_assemble {t : ℕ} (ht : 0 < t) (C : Fin t → Beta) :
    (assemble t ht C).charge = ∑ r : Fin t, (C r).charge := by
  rw [charge_runner_sum (assemble t ht C) ht]
  apply Finset.sum_congr rfl
  intro r _
  rw [runner_assemble ht C r]


end Beta

end Opac005
