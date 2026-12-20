import FixedPointLimit
import VirtualPositive

/-! The two fractions on the actual conjugacy classes of each partition row.
The suprema below are attained, and the denominators are positive in positive degree. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction SignCharacter

def rawShare (n : ℕ) (e : List ℕ) : ℝ :=
  (negatives n e : ℝ) / Nat.card (Classes n)

def nonzeroShare (n : ℕ) (e : List ℕ) : ℝ :=
  (negatives n e : ℝ) / ((Nat.card (Classes n) - vanishing n e : ℕ) : ℝ)

def rowScores (n : ℕ) (F : List ℕ → ℝ) : Set ℝ :=
  {x | ∃ e, Valid n e ∧ F e = x}

def rawMax (n : ℕ) := sSup (rowScores n (rawShare n))
def nonzeroMax (n : ℕ) := sSup (rowScores n (nonzeroShare n))

theorem counts_le (n : ℕ) (e : List ℕ) :
    negatives n e + vanishing n e ≤ Nat.card (Classes n) := by
  rw [negative_eq,vanish_eq,total_eq,negCount,zeros,← WindowLaw.split]
  exact List.length_filter_le _ _

theorem nonzero_pos {n : ℕ} {e : List ℕ} (hn : 0 < n) (he : Valid n e) :
    0 < Nat.card (Classes n) - vanishing n e := by
  rw [vanish_eq,total_eq,p,zeros]
  apply Nat.sub_pos_of_lt
  refine lt_of_le_of_ne (List.length_filter_le _ _) ?_
  intro h
  have b := List.length_filter_eq_length_iff.mp h
    (profile (1 : Equiv.Perm (Fin n))) ((mem_columns n _).mpr (SignCharacter.valid _))
  exact (Fermion.identity_positive n hn e he).ne' (of_decide_eq_true b)

theorem raw_le_nonzero (n : ℕ) (e : List ℕ) : rawShare n e ≤ nonzeroShare n e := by
  have h := counts_le n e
  unfold rawShare nonzeroShare
  by_cases hn : negatives n e = 0
  · simp [hn]
  have hz : 0 < Nat.card (Classes n) - vanishing n e := by omega
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.sub_le _ _)

theorem nonzero_le_one (n : ℕ) (e : List ℕ) : nonzeroShare n e ≤ 1 := by
  have h := counts_le n e
  unfold nonzeroShare
  by_cases hn : negatives n e = 0
  · simp [hn]
  have hz : 0 < Nat.card (Classes n) - vanishing n e := by omega
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.le_sub_of_add_le h))

theorem scores_nonempty (n : ℕ) (F : List ℕ → ℝ) :
    (rowScores n F).Nonempty := by
  cases n with
  | zero => exact ⟨_,[],by simp [Valid],rfl⟩
  | succ n => exact ⟨_,[n+1],by simp [Valid],rfl⟩

theorem scores_finite (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (rowScores n (fun e => F (negatives n e) (vanishing n e))).Finite := by
  let S := Set.Iic (Nat.card (Classes n))
  have hf : S.Finite := Set.finite_Iic _
  refine ((hf.prod hf).image (fun a => F a.1 a.2)).subset ?_
  rintro _ ⟨e,_,rfl⟩
  have h := counts_le n e
  exact ⟨(negatives n e,vanishing n e),⟨(Nat.le_add_right _ _).trans h,
    (Nat.le_add_left _ _).trans h⟩,rfl⟩

theorem raw_finite (n : ℕ) : (rowScores n (rawShare n)).Finite :=
  scores_finite n (fun k _ => (k : ℝ) / Nat.card (Classes n))

theorem nonzero_finite (n : ℕ) : (rowScores n (nonzeroShare n)).Finite :=
  scores_finite n (fun k j => (k : ℝ) / ((Nat.card (Classes n) - j : ℕ) : ℝ))

theorem raw_attained (n : ℕ) : ∃ e, Valid n e ∧ rawShare n e = rawMax n :=
  (scores_nonempty n _).csSup_mem (raw_finite n)

theorem nonzero_attained (n : ℕ) : ∃ e, Valid n e ∧ nonzeroShare n e = nonzeroMax n :=
  (scores_nonempty n _).csSup_mem (nonzero_finite n)

theorem raw_le_max {n : ℕ} {e : List ℕ} (he : Valid n e) : rawShare n e ≤ rawMax n :=
  le_csSup (raw_finite n).bddAbove ⟨e,he,rfl⟩

theorem nonzero_le_max {n : ℕ} {e : List ℕ} (he : Valid n e) :
    nonzeroShare n e ≤ nonzeroMax n :=
  le_csSup (nonzero_finite n).bddAbove ⟨e,he,rfl⟩

theorem rawMax_le_nonzeroMax (n : ℕ) : rawMax n ≤ nonzeroMax n := by
  obtain ⟨e,he,r⟩ := raw_attained n
  exact r.symm.trans_le ((raw_le_nonzero n e).trans (nonzero_le_max he))

theorem rawMax_nonneg (n : ℕ) : 0 ≤ rawMax n := by
  obtain ⟨e,_,r⟩ := raw_attained n
  rw [← r,rawShare]
  positivity

theorem nonzeroMax_le_one (n : ℕ) : nonzeroMax n ≤ 1 := by
  obtain ⟨e,_,r⟩ := nonzero_attained n
  exact (r.symm.trans_le (nonzero_le_one n e))

#print axioms nonzero_pos
#print axioms raw_attained
#print axioms nonzero_attained
#print axioms rawMax_le_nonzeroMax
end OPAC038.Limit
