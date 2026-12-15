import Second
import Permutations

/-!
Schur nonnegativity for the chromatic symmetric function. We use the
bialternant definition on *all* finite alphabets. One common expansion
in partitions must give the chromatic symmetric polynomials at every
alphabet size. Four variables suffice to rule out such an expansion.
-/
namespace Stanley22

/-- A partition is a weakly decreasing finite list of positive parts.
Missing parts have value zero. -/
def part (s : List Nat) (i : Nat) : Nat := s[i]?.getD 0

def Partition (s : List Nat) : Prop :=
  (∀ x ∈ s, 0 < x) ∧ ∀ i, part s i ≥ part s (i+1)

/-- Column words of the indicated length on the alphabet 0,...,n−1. -/
def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range n).flatMap fun x => (words n k).map (x :: ·)

def permutations (n : Nat) : List (List Nat) :=
  (words n n).filter fun p => decide p.Nodup

def inversions : List Nat → Nat
  | [] => 0
  | a :: xs => (xs.filter (· < a)).length + inversions xs

/-- The Leibniz coefficient of det(xᵢ^(sⱼ+n−1−j)) in zero-based notation. -/
def leibniz (n : Nat) (s t : List Nat) : Int :=
  ((permutations n).map fun p =>
    let powers := p.map fun j => part s j + (n - 1 - j)
    let coeff : Int := if t = powers then 1 else 0
    if inversions p % 2 = 0 then coeff else -coeff).sum

/-- Coefficient in the product of the Vandermonde and a Schur polynomial.
A partition with too many rows vanishes on this alphabet. -/
def schur (n : Nat) (s t : List Nat) : Int :=
  if s.length ≤ n then leibniz n s t else 0

abbrev Paint (n : Nat) := List (Vertex × Fin n)

def Enumerates (A : Adj) (vs : List Vertex) (n : Nat) (cs : List (Paint n)) : Prop :=
  cs.Nodup ∧ ∀ f, f ∈ cs ↔ f.map Prod.fst = vs ∧ f.Pairwise
    (fun a b => A a.1 b.1 = true → a.2 ≠ b.2)

def mults {n : Nat} (f : Paint n) : List Nat :=
  (List.finRange n).map fun k => (f.map Prod.snd).count k

def monomial (n : Nat) (m t : List Nat) : Int :=
  if (m.zip t).all (fun p => decide (p.1 ≤ p.2)) then
    leibniz n [] (List.zipWith Nat.sub t m)
  else 0

/-- A finite nonnegative integral Schur expansion, independent of the
number of variables. Both sides are multiplied by the Vandermonde and
compared at every monomial. A colouring is represented by the list of its
vertex-colour pairs in the given order. -/
def SchurPositive (A : Adj) (vs : List Vertex) : Prop :=
  ∃ terms : List (List Nat × Nat), (∀ p ∈ terms, Partition p.1) ∧
    ∀ (n : Nat) (cs : List (Paint n)), Enumerates A vs n cs →
    ∀ t : List Nat, t.length = n →
      (cs.map fun f => monomial n (mults f) t).sum =
        (terms.map fun p => (p.2 : Int) * schur n p.1 t).sum

def vector (t : Exp4) := [t.1, t.2.1, t.2.2.1, t.2.2.2]
def truncate4 (s : List Nat) : Exp4 := (part s 0, part s 1, part s 2, part s 3)

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def flattenColumns (p : Columns) : List Nat :=
  [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val]

theorem perms_four : permutations 4 = permutations4.map flattenColumns := by
  decide +kernel

theorem inversions_four (p : Columns) :
    inversions (flattenColumns p) = inversions4 p := by
  obtain ⟨a,b,c,d⟩ := p
  exact (by decide +kernel : ∀ a b c d : Fin 4,
    inversions (flattenColumns (a,b,c,d)) = inversions4 (a,b,c,d)) a b c d

theorem column_four (s : List Nat) (i : Fin 4) :
    (vector (truncate4 s)).get i = part s i.val := by
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  rcases cases4 with rfl | rfl | rfl | rfl <;> rfl

theorem leibniz_four (s : List Nat) (t : Exp4) :
    leibniz 4 s (vector t) = detCoeff (truncate4 s) t := by
  obtain ⟨a,b,c,d⟩ := t
  rw [detCoeff_eq_leibniz, leibniz, perms_four, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => permutations4.map f)
  funext p
  simp only [Function.comp_apply, inversions_four]
  unfold determinantTerm
  obtain ⟨i,j,k,l⟩ := p
  have P := column_four s
  simp only [vector, truncate4] at P
  simp only [flattenColumns, List.map_cons, List.map_nil, vector, truncate4, P,
     List.cons.injEq, Prod.mk.injEq, and_true]

theorem monomial_four (m t : Exp4) :
    monomial 4 (vector m) (vector t) = shifted m t := by
  obtain ⟨a,b,c,d⟩ := m
  obtain ⟨x,y,z,w⟩ := t
  change monomial 4 (vector (a,b,c,d)) (vector (x,y,z,w)) =
    if a ≤ x ∧ b ≤ y ∧ c ≤ z ∧ d ≤ w then
      detCoeff (0,0,0,0) (x-a,y-b,z-c,w-d) else 0
  simp [monomial, vector, List.zip, List.zipWith, and_assoc]
  split
  · exact leibniz_four [] (x-a, y-b, z-c, w-d)
  · rfl

theorem mults_four (f : Assignment) : mults (n:=4) f = vector (exponents f) := by
  have pal : List.finRange 4 = palette := by decide
  induction f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨v,k⟩ := p
    simp [mults, pal, palette, vector] at ih
    have cases4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
      (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) k
    rcases cases4 with rfl | rfl | rfl | rfl <;>
      simp [mults, pal, palette, vector, exponents, List.count_cons, ih,
        ih.1, ih.2.1, ih.2.2.1, ih.2.2.2] <;> rfl


def restrictTerm (p : List Nat × Nat) : Exp4 × Nat :=
  (truncate4 p.1, if p.1.length ≤ 4 then p.2 else 0)

theorem term_four (p : List Nat × Nat) (t : Exp4) :
    (p.2 : Int) * schur 4 p.1 (vector t) =
    ((restrictTerm p).2 : Int) * detCoeff (restrictTerm p).1 t := by
  by_cases h : p.1.length ≤ 4 <;> simp [schur, restrictTerm, h, leibniz_four]

theorem full_implies_four {A : Adj} {vs : List Vertex} (h : SchurPositive A vs) :
    Positive (alternated A vs) := by
  obtain ⟨terms,valid,eq⟩ := h
  refine ⟨terms.map restrictTerm, ?_, ?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have g := (valid p hp).2
    exact ⟨g 0, g 1, g 2⟩
  · intro t
    have E : Enumerates A vs 4 (colourings A vs) :=
      ⟨colourings_nodup A vs, mem_colourings A vs⟩
    have h4 := eq 4 (colourings A vs) E (vector t) rfl
    simp only [mults_four, monomial_four, term_four] at h4
    rw [List.map_map]
    exact h4

theorem first_failure : ¬ SchurPositive line vertices := by
  intro h
  have nonneg := obstruction _ (full_implies_four h)
  rw [negative_coefficient] at nonneg
  exact (by decide : ¬ (0 : Int) ≤ -64) nonneg

theorem second_failure : ¬ SchurPositive line other := by
  intro h
  exact second_counterexample.2.2.2.2 (full_implies_four h)

/-- Negative answer to Stanley's Problem 22, in the stable bialternant
formulation. The witnesses are vertex lists for simple, claw-free graphs. -/
theorem stanley_22 :
    ∃ (vs : List Vertex) (A : Adj), vs.length = 12 ∧ vs.Nodup ∧
    Simple A ∧ ClawFree A vs ∧ ¬ SchurPositive A vs :=
  ⟨vertices,line,rfl,vertices_distinct,line_simple,line_claw_free vertices,first_failure⟩

theorem disproof :
    ¬ ∀ (vs : List Vertex) (A : Adj), vs.Nodup →
        Simple A → ClawFree A vs → SchurPositive A vs := by
  rintro h
  obtain ⟨vs,A,_,nd,s,cf,neg⟩ := stanley_22
  exact neg (h vs A nd s cf)

#print axioms full_implies_four
#print axioms first_failure
#print axioms second_failure
#print axioms stanley_22
#print axioms disproof
end Stanley22
