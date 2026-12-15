import Schur

/-!
A second description of the determinant coefficients. Generate all choices
of four distinct columns, calculate the signs by counting inversions, and
compare the signed sum to the explicit expansion in Schur.lean.
-/

namespace Stanley22

/-- The columns selected for rows 1 to 4, using zero-based indices. -/
abbrev Columns := Fin 4 × Fin 4 × Fin 4 × Fin 4

def permutations4 : List Columns :=
  let all := List.finRange 4
  all.flatMap fun a => all.flatMap fun b => all.flatMap fun c =>
    (all.filter fun d => decide [a,b,c,d].Nodup).map fun d => (a,b,c,d)

theorem permutations4_complete (a b c d : Fin 4) :
    (a,b,c,d) ∈ permutations4 ↔
    [a,b,c,d].Nodup ∧ ∀ j : Fin 4, j ∈ [a,b,c,d] := by
  exact (by decide +kernel : ∀ i j k l : Fin 4,
    (i,j,k,l) ∈ permutations4 ↔
      [i,j,k,l].Nodup ∧ ∀ x : Fin 4, x ∈ [i,j,k,l]) a b c d

theorem permutations4_once :
    permutations4.Nodup ∧ permutations4.length = 24 := by decide +kernel

def inversions4 (p : Columns) : Nat :=
  let (a,b,c,d) := p
  let inv (i j : Fin 4) := if i > j then 1 else 0
  inv a b + inv a c + inv a d + inv b c + inv b d + inv c d

def determinantTerm (shape target : Exp4) (p : Columns) : Int :=
  let (a,b,c,d) := shape
  let power (i : Fin 4) := ([a,b,c,d].get i) + (3 - i.val)
  let exponents := (power p.1, power p.2.1, power p.2.2.1, power p.2.2.2)
  let coeff : Int := if target = exponents then 1 else 0
  if inversions4 p % 2 = 0 then coeff else -coeff

/-- Check all 24 signs and all four exponents for arbitrary shape and target. -/
theorem detCoeff_eq_leibniz (shape target : Exp4) :
    detCoeff shape target =
      (permutations4.map (determinantTerm shape target)).sum := by
  obtain ⟨a,b,c,d⟩ := shape
  rw [← Int.add_zero (detCoeff (a,b,c,d) target)]
  simp only [detCoeff, Int.sub_eq_add_neg, Int.add_assoc]
  rfl

end Stanley22
