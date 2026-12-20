module

public import Opac005.Lattice
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

/-!
# Coefficient series

Formal power series in `q` with Laurent-polynomial coefficients in `u`
(the BG-rank variable).  Positivity is coefficientwise in both variables.
The crank variable `z` is handled by finite lattice sums in later modules.
-/

namespace Opac005

open PowerSeries LaurentPolynomial

/-- Series in `q` with Laurent coefficients in `u`. -/
abbrev QSeries := PowerSeries (LaurentPolynomial ℤ)

/-- Coefficient of `q^d u^j`. -/
noncomputable def coeff2 (F : QSeries) (d : ℕ) (j : ℤ) : ℤ :=
  (PowerSeries.coeff d F).coeff j

/-- Coefficientwise nonnegativity in `q` and `u`. -/
def SeriesNonneg (F : QSeries) : Prop :=
  ∀ d j, 0 ≤ coeff2 F d j

theorem coeff2_add (F G : QSeries) (d : ℕ) (j : ℤ) :
    coeff2 (F + G) d j = coeff2 F d j + coeff2 G d j := by
  simp [coeff2]

theorem coeff2_sub (F G : QSeries) (d : ℕ) (j : ℤ) :
    coeff2 (F - G) d j = coeff2 F d j - coeff2 G d j := by
  simp [coeff2]

theorem seriesNonneg_add {F G : QSeries} (hF : SeriesNonneg F)
    (hG : SeriesNonneg G) : SeriesNonneg (F + G) := by
  intro d j
  rw [coeff2_add]
  exact add_nonneg (hF d j) (hG d j)

/-- Laurent coefficient of a product, as a finite sum over the support. -/
theorem laurent_coeff_mul (p q : LaurentPolynomial ℤ) (j : ℤ) :
    (p * q).coeff j
      = ∑ a ∈ p.coeff.support, p.coeff a * q.coeff (j - a) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finsupp.sum]
  rw [Finset.sum_eq_single (j - a)]
  · simp
  · intro b _ hb
    have : ¬ (a + b = j) := by omega
    simp [this]
  · intro h
    simp [Finsupp.mem_support_iff] at h
    simp [h]

theorem seriesNonneg_mul {F G : QSeries} (hF : SeriesNonneg F)
    (hG : SeriesNonneg G) : SeriesNonneg (F * G) := by
  intro d j
  unfold coeff2
  rw [PowerSeries.coeff_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro p _
  rw [laurent_coeff_mul]
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (hF p.1 a) (hG p.2 (j - a))

/-- Shift in `q` by a natural number. -/
noncomputable def shiftQ (t : ℕ) (F : QSeries) : QSeries :=
  PowerSeries.X ^ t * F

theorem coeff2_shiftQ (t : ℕ) (F : QSeries) (d : ℕ) (j : ℤ) :
    coeff2 (shiftQ t F) d j = if t ≤ d then coeff2 F (d - t) j else 0 := by
  unfold coeff2 shiftQ
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

theorem seriesNonneg_shiftQ {t : ℕ} {F : QSeries} (hF : SeriesNonneg F) :
    SeriesNonneg (shiftQ t F) := by
  intro d j
  rw [coeff2_shiftQ]
  split_ifs
  · exact hF _ _
  · exact le_rfl

/-- Shift in `u`. -/
noncomputable def shiftU (a : ℤ) (F : QSeries) : QSeries :=
  PowerSeries.C (LaurentPolynomial.T a) * F

theorem coeff2_shiftU (a : ℤ) (F : QSeries) (d : ℕ) (j : ℤ) :
    coeff2 (shiftU a F) d j = coeff2 F d (j - a) := by
  unfold coeff2 shiftU
  rw [PowerSeries.coeff_C_mul, LaurentPolynomial.T_mul, laurent_coeff_mul]
  simp only [LaurentPolynomial.T_apply]
  rw [Finset.sum_eq_single (j - a)]
  · simp
  · intro b _ hb
    have : j - b ≠ a := by omega
    simp [this]
  · intro h
    simp [Finsupp.mem_support_iff] at h
    simp [h]

theorem seriesNonneg_shiftU {a : ℤ} {F : QSeries} (hF : SeriesNonneg F) :
    SeriesNonneg (shiftU a F) := by
  intro d j
  rw [coeff2_shiftU]
  exact hF d (j - a)

/-- A series depending only on `q`, with prescribed coefficients. -/
noncomputable def qOnly (f : ℕ → ℤ) : QSeries :=
  PowerSeries.mk fun d ↦ LaurentPolynomial.C (f d)

theorem coeff2_qOnly (f : ℕ → ℤ) (d : ℕ) (j : ℤ) :
    coeff2 (qOnly f) d j = if j = 0 then f d else 0 := by
  unfold coeff2 qOnly
  simp only [PowerSeries.coeff_mk]
  exact LaurentPolynomial.C_apply (f d) j

theorem coeff2_one (d : ℕ) (j : ℤ) :
    coeff2 1 d j = if d = 0 ∧ j = 0 then 1 else 0 := by
  unfold coeff2
  rw [PowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    by_cases hj : j = 0 <;> simp [hj]
  · rw [if_neg hd]
    simp [hd]

theorem seriesNonneg_qOnly {f : ℕ → ℤ} (hf : ∀ d, 0 ≤ f d) :
    SeriesNonneg (qOnly f) := by
  intro d j
  rw [coeff2_qOnly]
  split_ifs
  · exact hf d
  · exact le_rfl

/-- Convolution with a `q`-only series, coefficientwise. -/
theorem coeff2_mul_qOnly (F : QSeries) (f : ℕ → ℤ) (d : ℕ) (j : ℤ) :
    coeff2 (F * qOnly f) d j
      = ∑ e ∈ Finset.range (d + 1), coeff2 F e j * f (d - e) := by
  unfold coeff2
  rw [PowerSeries.coeff_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun e e' ↦ ((PowerSeries.coeff e F) *
        (PowerSeries.coeff e' (qOnly f))).coeff j) d]
  apply Finset.sum_congr rfl
  intro e _
  rw [laurent_coeff_mul]
  simp only [qOnly, PowerSeries.coeff_mk, LaurentPolynomial.C_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have : j - b ≠ 0 := by omega
    simp [this]
  · intro h
    simp [Finsupp.mem_support_iff] at h
    simp [h]


/-- Number of partitions of `m`. -/
noncomputable def partitionCount (m : ℕ) : ℤ :=
  Fintype.card (Nat.Partition m)

theorem partitionCount_nonneg (m : ℕ) : 0 ≤ partitionCount m := by
  unfold partitionCount
  positivity

/-- Number of `r`-tuples of partitions of total size `m`
(coloured partitions with `r` colours). -/
noncomputable def partCoeff : ℕ → ℕ → ℤ
  | 0, m => if m = 0 then 1 else 0
  | r + 1, m => ∑ a ∈ Finset.range (m + 1),
      partitionCount a * partCoeff r (m - a)

theorem partCoeff_zero (m : ℕ) :
    partCoeff 0 m = if m = 0 then 1 else 0 := rfl

theorem partCoeff_succ (r m : ℕ) :
    partCoeff (r + 1) m = ∑ a ∈ Finset.range (m + 1),
      partitionCount a * partCoeff r (m - a) := rfl

theorem partCoeff_nonneg : ∀ r m, 0 ≤ partCoeff r m
  | 0, m => by rw [partCoeff_zero]; split_ifs <;> norm_num
  | r + 1, m => by
      rw [partCoeff_succ]
      apply Finset.sum_nonneg
      intro a _
      exact mul_nonneg (partitionCount_nonneg a) (partCoeff_nonneg r (m - a))

theorem coeff2_qOnly_mul_qOnly (f g : ℕ → ℤ) (d : ℕ) :
    coeff2 (qOnly f * qOnly g) d 0
      = ∑ e ∈ Finset.range (d + 1), f e * g (d - e) := by
  rw [coeff2_mul_qOnly]
  apply Finset.sum_congr rfl
  intro e _
  rw [coeff2_qOnly]
  simp

/-- Generating series of coloured partition counts. -/
noncomputable def partSeries (r : ℕ) : QSeries :=
  qOnly (partCoeff r)

theorem partSeries_succ (r : ℕ) :
    partSeries (r + 1) = qOnly partitionCount * partSeries r := by
  apply PowerSeries.ext
  intro d
  apply LaurentPolynomial.ext
  intro j
  by_cases hj : j = 0
  · subst hj
    show coeff2 (partSeries (r + 1)) d 0
      = coeff2 (qOnly partitionCount * partSeries r) d 0
    unfold partSeries
    rw [coeff2_qOnly, coeff2_qOnly_mul_qOnly]
    simp [partCoeff_succ]
  · show coeff2 (partSeries (r + 1)) d j
      = coeff2 (qOnly partitionCount * partSeries r) d j
    unfold partSeries
    rw [coeff2_qOnly, if_neg hj, coeff2_mul_qOnly]
    symm
    apply Finset.sum_eq_zero
    intro e _
    rw [coeff2_qOnly, if_neg hj, zero_mul]

theorem partSeries_add : ∀ r s, partSeries (r + s) = partSeries r * partSeries s
  | 0, s => by
      simp only [zero_add]
      unfold partSeries
      have h1 : qOnly (partCoeff 0) = 1 := by
        apply PowerSeries.ext
        intro d
        apply LaurentPolynomial.ext
        intro j
        show coeff2 (qOnly (partCoeff 0)) d j = coeff2 1 d j
        rw [coeff2_qOnly, coeff2_one]
        by_cases hd : d = 0
        · subst hd
          by_cases hj : j = 0 <;> simp [hj, partCoeff_zero]
        · simp [hd, partCoeff_zero]
      rw [h1, one_mul]
  | r + 1, s => by
      have hr : r + 1 + s = (r + s) + 1 := by omega
      rw [hr, partSeries_succ, partSeries_add r s, partSeries_succ r]
      ring

/-- Convolution formula for coloured partition counts. -/
theorem partCoeff_add (r s m : ℕ) :
    partCoeff (r + s) m
      = ∑ a ∈ Finset.range (m + 1), partCoeff r a * partCoeff s (m - a) := by
  have h := congrArg (fun F : QSeries ↦ coeff2 F m 0) (partSeries_add r s)
  unfold partSeries at h
  rw [coeff2_qOnly, coeff2_qOnly_mul_qOnly] at h
  simpa using h

/-- Coefficients of `D(q)^{-r}`, `D(q)=∏_{d≥1}(1-q^{2d})`. -/
noncomputable def dinvPow (r d : ℕ) : ℤ :=
  if Even d then partCoeff r (d / 2) else 0

theorem dinvPow_nonneg (r d : ℕ) : 0 ≤ dinvPow r d := by
  unfold dinvPow
  split_ifs
  · exact partCoeff_nonneg r _
  · exact le_rfl

/-- The series `D(q)^{-r}`. -/
noncomputable def dinvSeries (r : ℕ) : QSeries :=
  qOnly (dinvPow r)

theorem seriesNonneg_dinvSeries (r : ℕ) : SeriesNonneg (dinvSeries r) :=
  seriesNonneg_qOnly (dinvPow_nonneg r)

theorem coeff2_mul_dinvSeries (F : QSeries) (r d : ℕ) (j : ℤ) :
    coeff2 (F * dinvSeries r) d j
      = ∑ e ∈ Finset.range (d + 1), coeff2 F e j * dinvPow r (d - e) :=
  coeff2_mul_qOnly F (dinvPow r) d j

/-- `D^{-r} D^{-s} = D^{-(r+s)}` coefficientwise. -/
theorem dinvPow_convolution (r s d : ℕ) :
    (∑ e ∈ Finset.range (d + 1), dinvPow r e * dinvPow s (d - e))
      = dinvPow (r + s) d := by
  by_cases hd : Even d
  · obtain ⟨m, rfl⟩ := hd
    have hsum : (∑ e ∈ Finset.range (m + m + 1),
          dinvPow r e * dinvPow s (m + m - e))
        = ∑ a ∈ Finset.range (m + 1),
            partCoeff r a * partCoeff s (m - a) := by
      have himage : (∑ e ∈ (Finset.range (m + 1)).image (fun a ↦ 2 * a),
            dinvPow r e * dinvPow s (m + m - e))
          = ∑ a ∈ Finset.range (m + 1),
              partCoeff r a * partCoeff s (m - a) := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mem_range] at ha
          have h1 : Even (2 * a) := ⟨a, by ring⟩
          have h2 : Even (m + m - 2 * a) := ⟨m - a, by omega⟩
          simp only [dinvPow, if_pos h1, if_pos h2]
          congr 2 <;> omega
        · intro a _ b _ h
          simp only [] at h
          omega
      rw [← himage]
      symm
      apply Finset.sum_subset
      · intro e he
        rw [Finset.mem_image] at he
        obtain ⟨a, ha, rfl⟩ := he
        rw [Finset.mem_range] at ha ⊢
        omega
      · intro e he1 he2
        rw [Finset.mem_range] at he1
        by_cases hev : Even e
        · obtain ⟨a, rfl⟩ := hev
          exfalso
          apply he2
          rw [Finset.mem_image]
          exact ⟨a, by rw [Finset.mem_range]; omega, by ring⟩
        · simp [dinvPow, hev]
    rw [hsum, ← partCoeff_add]
    unfold dinvPow
    have h3 : Even (m + m) := ⟨m, by ring⟩
    rw [if_pos h3]
    congr 1
    omega
  · unfold dinvPow
    rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro e he
    by_cases hev : Even e
    · have hne : ¬ Even (d - e) := by
        intro h
        apply hd
        obtain ⟨a, rfl⟩ := hev
        obtain ⟨b, hb⟩ := h
        rw [Finset.mem_range] at he
        use a + b
        omega
      simp [dinvPow, hev, hne]
    · simp [dinvPow, hev]

end Opac005
