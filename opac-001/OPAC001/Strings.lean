/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Single-cell Stanton strings

Stanton modified Dyson's rank on the two partitions `(n)` and `(1ⁿ)` and conjectured that,
for `n = 5k + 4`, the modified-rank polynomial is `1 + z + z² + z³ + z⁴` times a polynomial
with non-negative coefficients. Bringmann, Man and Rolen proved this analytically. In
partition language it says the partitions can be grouped into *strings* of five with
consecutive modified ranks `r, r + 1, …, r + 4`, and similarly with seven for `7k + 5`.

Computer experiments in this project suggest something stronger and more combinatorial:

**String conjecture (computational, open).** For `n = 5k + 4`, the partitions of `n` can
be grouped into strings `λ₀, …, λ₄` with consecutive modified ranks in which each `λᵢ₊₁`
comes from `λᵢ` by moving a *single cell*. The strings can be chosen to be closed under
conjugation. The same holds with seven for `n = 7k + 5`.

Cycling each string (`λᵢ ↦ λᵢ₊₁`, `λ₄ ↦ λ₀`) gives a modified-rank cycle. Swapping `(n)`
with `(1ⁿ)` turns it into a rank cycle in the sense of OPAC-001. Closure under conjugation
makes the action dihedral, as in Garvan–Kim–Stanton's construction for the 5-core crank.

This file defines the checkable certificate `IsStringCert`. `OPAC001.Certificates`
verifies explicit certificates with the Lean kernel for small `n`. **It does not prove the
conjecture for all `n`, and it does not give a natural rule.**
-/
import OPAC001.Enumerate

namespace OPAC001

/-- Stanton's modified rank on a list of parts: `(n)` gets `n - 2` and `(1ⁿ)` gets `2 - n`
(for `n ≥ 2`); every other partition keeps Dyson's rank. -/
def lmrank (n : ℕ) (l : List ℕ) : ℤ :=
  if 2 ≤ n ∧ l = [n] then (n : ℤ) - 2
  else if 2 ≤ n ∧ l = List.replicate n 1 then 2 - (n : ℤ)
  else lrank l

/-- The `ℓ¹` distance between two weakly decreasing lists, padding with zeros. Moving a
single cell of a Young diagram changes the parts by a total of exactly `2`. -/
def l1 : List ℕ → List ℕ → ℕ
  | [], t => t.sum
  | s, [] => s.sum
  | a :: s, b :: t => (if a ≤ b then b - a else a - b) + l1 s t

/-- The conjugate partition, as a list. -/
def lconj (l : List ℕ) : List ℕ :=
  (List.range (l.headD 0)).map fun i => (l.filter fun x => decide (i < x)).length

/-- `S` is a decomposition of the partitions of `n` into strings of length `m` with
consecutive modified ranks, each step moving exactly one cell, closed under conjugation
(the conjugate of a string, read backwards, is again a string). -/
def IsStringCert (m n : ℕ) (S : List (List (List ℕ))) : Prop :=
  S.flatten.Perm (gen n n n) ∧
  (∀ s ∈ S, s.length = m ∧
    s.Chain' (fun a b => lmrank n b = lmrank n a + 1 ∧ l1 a b = 2)) ∧
  (∀ s ∈ S, (s.map lconj).reverse ∈ S)

/-- Boolean check of the chain condition. -/
def chainOK (n : ℕ) : List (List ℕ) → Bool
  | a :: b :: t => (lmrank n b == lmrank n a + 1) && (l1 a b == 2) && chainOK n (b :: t)
  | _ => true

theorem chainOK_iff (n : ℕ) : ∀ s : List (List ℕ),
    chainOK n s = true ↔ s.Chain' (fun a b => lmrank n b = lmrank n a + 1 ∧ l1 a b = 2)
  | [] => by simp [chainOK]
  | [_] => by simp [chainOK]
  | a :: b :: t => by
    rw [List.chain'_cons, ← chainOK_iff n (b :: t)]
    simp [chainOK, and_assoc]

/-- Boolean check that a list is weakly decreasing. -/
def decB : List ℕ → Bool
  | a :: b :: t => decide (b ≤ a) && decB (b :: t)
  | _ => true

theorem decB_iff : ∀ l : List ℕ, decB l = true ↔ l.Chain' (· ≥ ·)
  | [] => by simp [decB]
  | [_] => by simp [decB]
  | a :: b :: t => by
    rw [List.chain'_cons, ← decB_iff (b :: t)]
    simp [decB]

/-- Boolean check that a list is a partition of `n` written in decreasing order. -/
def validB (n : ℕ) (l : List ℕ) : Bool :=
  decB l && l.all (fun x => decide (0 < x)) && (l.sum == n)

/-- Boolean duplicate check. -/
def nodupB : List (List ℕ) → Bool
  | [] => true
  | a :: t => !(t.contains a) && nodupB t

theorem nodup_of_nodupB : ∀ l : List (List ℕ), nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun ha => ?_, nodup_of_nodupB t h.2⟩
    have : t.contains a = true := List.contains_iff_mem.2 ha
    rw [this] at h
    exact Bool.false_ne_true h.1.symm

theorem mem_gen_of_validB {n : ℕ} {l : List ℕ} (h : validB n l = true) : l ∈ gen n n n := by
  simp only [validB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hd, hpos⟩, hsum⟩ := h
  have hs : l.Sorted (· ≥ ·) :=
    (List.chain'_iff_pairwise (R := (· ≥ ·))).1 ((decB_iff l).1 hd)
  refine mem_gen_of_valid n n n l ⟨hs, fun x hx => ⟨hpos x hx, ?_⟩, hsum⟩ le_rfl
  rw [← hsum]
  exact List.le_sum_of_mem hx

/-- Boolean check: the strings consist of exactly `p(n)` distinct partitions of `n`, so they
cover every partition exactly once. -/
def checkCover (n : ℕ) (S : List (List (List ℕ))) : Bool :=
  (S.flatten.length == (gen n n n).length) && S.flatten.all (validB n) && nodupB S.flatten

/-- Boolean check: every string has length `m`, rising modified rank and single-cell steps. -/
def checkChains (m n : ℕ) (S : List (List (List ℕ))) : Bool :=
  S.all (fun s => s.length == m && chainOK n s)

/-- Boolean check: the set of strings is closed under conjugation. -/
def checkConj (S : List (List (List ℕ))) : Bool :=
  S.all (fun s => S.contains (s.map lconj).reverse)

/-- **Soundness of the checkers.** The kernel evaluates the three Boolean checks separately,
which keeps memory use low. -/
theorem isStringCert_of_checks {m n : ℕ} {S : List (List (List ℕ))}
    (h1 : checkCover n S = true) (h2 : checkChains m n S = true) (h3 : checkConj S = true) :
    IsStringCert m n S := by
  simp only [checkCover, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
  simp only [checkChains, checkConj, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem] at h2 h3
  obtain ⟨⟨hlen, hval⟩, hnd⟩ := h1
  refine ⟨?_, ?_, ?_⟩
  · have hsub : S.flatten ⊆ gen n n n := fun l hl => mem_gen_of_validB (hval l hl)
    exact (List.subperm_of_subset (nodup_of_nodupB _ hnd) hsub).perm_of_length_le hlen.symm.le
  · intro s hs
    obtain ⟨ha, hb⟩ := h2 s hs
    exact ⟨ha, (chainOK_iff n s).1 hb⟩
  · intro s hs
    exact h3 s hs

end OPAC001
