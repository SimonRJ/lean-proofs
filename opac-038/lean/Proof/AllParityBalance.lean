import QuantRateCount

/-! The exact parity identity for an arbitrary real class function.
The counts here are unweighted conjugacy-class cardinalities. -/
noncomputable section
namespace OPAC038.Parity
open Equiv SignCharacter
variable {n : ℕ}

theorem classes_finite (n : ℕ) : Finite (Classes n) :=
  Finite.of_surjective _ ConjClasses.mk_surjective

def q (n : ℕ) : ℕ :=
  Nat.card {C : Classes n // SignRow.DistinctOdd (profile (representative C))}

def oddClass (C : Classes n) : Prop := (Perm.sign (representative C) : ℤ) < 0
def evenClass (C : Classes n) : Prop := 0 < (Perm.sign (representative C) : ℤ)

theorem even_iff (C : Classes n) : evenClass C ↔ ¬ oddClass C := by
  unfold evenClass oddClass
  rcases Int.units_eq_one_or (Perm.sign (representative C)) with h|h <;> rw [h] <;> norm_num

theorem count_odd (n : ℕ) :
    2 * Nat.card {C : Classes n // oddClass C} + q n = Nat.card (Classes n) := by
  have d : (fun C : Classes n => SignRow.DistinctOdd (profile (representative C))) =
      (fun C : Classes n => SignRow.distinctOdd n (profile (representative C)) = true) :=
    funext fun C => propext (SignRow.distinctOdd_iff (valid (representative C))).symm
  unfold q oddClass
  rw [d,count_classes n (SignRow.distinctOdd n),signCount_eq,class_total]
  exact SignRow.sign_count_columns n

private theorem split {α : Type} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x} = Nat.card {x // Q x ∧ P x} + Nat.card {x // ¬ Q x ∧ P x} := by
  classical
  letI := Fintype.ofFinite α
  have d : Disjoint (fun x => Q x ∧ P x) (fun x => ¬ Q x ∧ P x) := by
    rw [disjoint_iff]
    funext x
    apply propext
    change ((Q x ∧ P x) ∧ (¬ Q x ∧ P x)) ↔ False
    tauto
  have h := Fintype.card_subtype_or_disjoint _ _ d
  have e : (fun x => (Q x ∧ P x) ∨ (¬ Q x ∧ P x)) = P :=
    funext fun x => propext (by tauto)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simpa only [e] using h

def evenNeg (χ : Classes n → ℝ) := Nat.card {C // evenClass C ∧ χ C < 0}
def oddNeg (χ : Classes n → ℝ) := Nat.card {C // oddClass C ∧ χ C < 0}
def oddPos (χ : Classes n → ℝ) := Nat.card {C // oddClass C ∧ 0 < χ C}
def oddZero (χ : Classes n → ℝ) := Nat.card {C // oddClass C ∧ χ C = 0}

theorem negative_split (χ : Classes n → ℝ) :
    Nat.card {C // χ C < 0} = evenNeg χ + oddNeg χ := by
  haveI := classes_finite n
  have t := split (fun C => χ C < 0) oddClass
  unfold evenNeg oddNeg
  simp only [even_iff]
  exact t.trans (Nat.add_comm _ _)

theorem odd_split (χ : Classes n → ℝ) :
    Nat.card {C : Classes n // oddClass C} = oddNeg χ + (oddPos χ + oddZero χ) := by
  haveI := classes_finite n
  have h := split (@oddClass n) (fun C => χ C < 0)
  have g := split (fun C => ¬ χ C < 0 ∧ oddClass C) (fun C => 0 < χ C)
  have a : (fun C => χ C < 0 ∧ oddClass C) = (fun C => oddClass C ∧ χ C < 0) := by
    funext C; exact propext and_comm
  have b : (fun C => 0 < χ C ∧ ¬ χ C < 0 ∧ oddClass C) =
      (fun C => oddClass C ∧ 0 < χ C) := by
    funext C; exact propext ⟨fun t => ⟨t.2.2,t.1⟩, fun t => ⟨t.2,not_lt.mpr t.2.le,t.1⟩⟩
  have c : (fun C => ¬ 0 < χ C ∧ ¬ χ C < 0 ∧ oddClass C) =
      (fun C => oddClass C ∧ χ C = 0) := by
    funext C
    exact propext ⟨fun t => ⟨t.2.2,le_antisymm (le_of_not_gt t.1) (le_of_not_gt t.2.1)⟩,
      fun t => by simp [t.2,t.1]⟩
  rw [h,g,a,b,c]
  rfl

theorem identity (χ : Classes n → ℝ) :
    (Nat.card {C // χ C < 0} : ℤ) - Nat.card {C : Classes n // oddClass C} =
      (evenNeg χ : ℤ) - (oddPos χ + (oddZero χ : ℤ)) := by
  rw [negative_split,odd_split χ]
  omega

/-- A denominator-free version of E⁻ − (O⁺ + O⁰) ≥ 17 p/500 + q/2. -/
theorem quantitative (χ : Classes n → ℝ)
    (h : 534 * Nat.card (Classes n) ≤ 1000 * Nat.card {C // χ C < 0}) :
    oddPos χ + oddZero χ < evenNeg χ ∧
    500 * (oddPos χ + oddZero χ) + 17 * Nat.card (Classes n) + 250 * q n ≤
      500 * evenNeg χ := by
  haveI := classes_finite n
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk (1 : Perm (Fin n))⟩
  have p : 0 < Nat.card (Classes n) := Nat.card_pos
  have e := count_odd n
  rw [odd_split χ] at e
  rw [negative_split] at h
  omega

#print axioms count_odd
#print axioms identity
#print axioms quantitative
end OPAC038.Parity
