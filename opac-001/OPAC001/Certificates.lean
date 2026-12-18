/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked single-cell string certificates

Each `stringCert_m_n` below states that an explicit list of strings is a decomposition of
all partitions of `n` into strings of length `m`. The strings have consecutive modified
ranks, every step moves exactly one cell, and the set of strings is closed under
conjugation. The Boolean checkers are evaluated by the Lean kernel (`decide +kernel`) and
turned into the proposition `IsStringCert` by the soundness theorem
`isStringCert_of_checks`.

The certificates were found by a constraint solver (`research/dihedral_strings.py`). The
larger cases (`n = 19, 24, 29` modulo 5 and `n = 19, 26` modulo 7) were checked only by the
independent Python verifier, because the kernel check needs more memory than is available
here.
-/
import OPAC001.Strings

namespace OPAC001

set_option maxRecDepth 100000

/-- Dihedral single-cell string certificate, modulus 5, n = 4. -/
def cert_5_4 : List (List (List ℕ)) :=
  [[[1,1,1,1], [2,1,1], [2,2], [3,1], [4]]]

theorem cover_5_4 : checkCover 4 cert_5_4 = true := by decide +kernel
theorem chains_5_4 : checkChains 5 4 cert_5_4 = true := by decide +kernel
theorem conj_5_4 : checkConj cert_5_4 = true := by decide +kernel

theorem stringCert_5_4 : IsStringCert 5 4 cert_5_4 :=
  isStringCert_of_checks cover_5_4 chains_5_4 conj_5_4


/-- Dihedral single-cell string certificate, modulus 5, n = 9. -/
def cert_5_9 : List (List (List ℕ)) :=
  [[[5,4], [6,3], [7,2], [8,1], [9]],
  [[4,3,1,1], [4,4,1], [5,3,1], [6,2,1], [7,1,1]],
  [[4,1,1,1,1,1], [4,2,1,1,1], [5,1,1,1,1], [5,2,1,1], [6,1,1,1]],
  [[3,3,1,1,1], [3,3,2,1], [3,3,3], [4,3,2], [5,2,2]],
  [[3,1,1,1,1,1,1], [3,2,1,1,1,1], [3,2,2,1,1], [3,2,2,2], [4,2,2,1]],
  [[1,1,1,1,1,1,1,1,1], [2,1,1,1,1,1,1,1], [2,2,1,1,1,1,1], [2,2,2,1,1,1], [2,2,2,2,1]]]

theorem cover_5_9 : checkCover 9 cert_5_9 = true := by decide +kernel
theorem chains_5_9 : checkChains 5 9 cert_5_9 = true := by decide +kernel
theorem conj_5_9 : checkConj cert_5_9 = true := by decide +kernel

theorem stringCert_5_9 : IsStringCert 5 9 cert_5_9 :=
  isStringCert_of_checks cover_5_9 chains_5_9 conj_5_9


/-- Dihedral single-cell string certificate, modulus 5, n = 14. -/
def cert_5_14 : List (List (List ℕ)) :=
  [[[11,2,1], [12,1,1], [12,2], [13,1], [14]],
  [[9,1,1,1,1,1], [9,2,1,1,1], [10,1,1,1,1], [10,2,1,1], [11,1,1,1]],
  [[8,3,1,1,1], [8,4,1,1], [9,3,1,1], [9,4,1], [10,3,1]],
  [[8,2,2,1,1], [8,3,2,1], [8,3,3], [9,3,2], [10,2,2]],
  [[7,7], [8,6], [9,5], [10,4], [11,3]],
  [[6,5,1,1,1], [6,6,1,1], [7,5,1,1], [7,6,1], [8,5,1]],
  [[6,3,1,1,1,1,1], [6,4,1,1,1,1], [7,3,1,1,1,1], [7,3,2,1,1], [7,3,3,1]],
  [[6,2,1,1,1,1,1,1], [7,1,1,1,1,1,1,1], [7,2,1,1,1,1,1], [8,1,1,1,1,1,1], [8,2,1,1,1,1]],
  [[5,5,1,1,1,1], [5,5,2,1,1], [5,5,2,2], [6,4,2,2], [7,4,2,1]],
  [[5,4,4,1], [5,5,4], [6,4,4], [7,4,3], [8,4,2]],
  [[5,4,1,1,1,1,1], [5,4,2,1,1,1], [5,4,2,2,1], [6,3,2,2,1], [7,2,2,2,1]],
  [[5,3,3,3], [6,3,3,2], [7,3,2,2], [8,2,2,2], [9,2,2,1]],
  [[5,3,3,1,1,1], [5,4,3,1,1], [5,5,3,1], [6,5,2,1], [6,6,2]],
  [[5,2,2,2,1,1,1], [5,3,2,2,1,1], [6,3,2,1,1,1], [6,4,2,1,1], [7,4,1,1,1]],
  [[4,4,4,2], [5,4,3,2], [6,4,3,1], [6,5,3], [7,5,2]],
  [[4,3,3,1,1,1,1], [5,3,2,1,1,1,1], [6,2,2,1,1,1,1], [6,2,2,2,1,1], [7,2,2,1,1,1]],
  [[4,3,2,2,1,1,1], [4,4,2,2,1,1], [4,4,2,2,2], [5,3,2,2,2], [6,2,2,2,2]],
  [[4,3,1,1,1,1,1,1,1], [4,4,1,1,1,1,1,1], [4,4,2,1,1,1,1], [4,4,3,1,1,1], [4,4,4,1,1]],
  [[4,1,1,1,1,1,1,1,1,1,1], [4,2,1,1,1,1,1,1,1,1], [5,1,1,1,1,1,1,1,1,1], [5,2,1,1,1,1,1,1,1], [6,1,1,1,1,1,1,1,1]],
  [[3,3,2,2,2,2], [4,3,2,2,2,1], [4,3,3,2,2], [5,3,3,2,1], [6,3,3,1,1]],
  [[3,3,2,2,2,1,1], [3,3,3,2,2,1], [4,3,3,2,1,1], [4,4,3,2,1], [4,4,3,3]],
  [[3,3,2,2,1,1,1,1], [3,3,3,2,1,1,1], [3,3,3,3,1,1], [3,3,3,3,2], [4,3,3,3,1]],
  [[3,3,1,1,1,1,1,1,1,1], [3,3,2,1,1,1,1,1,1], [3,3,3,1,1,1,1,1], [4,3,2,1,1,1,1,1], [5,3,1,1,1,1,1,1]],
  [[3,2,2,2,2,1,1,1], [3,2,2,2,2,2,1], [4,2,2,2,2,1,1], [4,2,2,2,2,2], [5,2,2,2,2,1]],
  [[3,2,2,1,1,1,1,1,1,1], [3,2,2,2,1,1,1,1,1], [4,2,2,1,1,1,1,1,1], [4,2,2,2,1,1,1,1], [5,2,2,1,1,1,1,1]],
  [[2,2,2,1,1,1,1,1,1,1,1], [2,2,2,2,1,1,1,1,1,1], [2,2,2,2,2,1,1,1,1], [2,2,2,2,2,2,1,1], [2,2,2,2,2,2,2]],
  [[1,1,1,1,1,1,1,1,1,1,1,1,1,1], [2,1,1,1,1,1,1,1,1,1,1,1,1], [2,2,1,1,1,1,1,1,1,1,1,1], [3,1,1,1,1,1,1,1,1,1,1,1], [3,2,1,1,1,1,1,1,1,1,1]]]

theorem cover_5_14 : checkCover 14 cert_5_14 = true := by decide +kernel
theorem chains_5_14 : checkChains 5 14 cert_5_14 = true := by decide +kernel
theorem conj_5_14 : checkConj cert_5_14 = true := by decide +kernel

theorem stringCert_5_14 : IsStringCert 5 14 cert_5_14 :=
  isStringCert_of_checks cover_5_14 chains_5_14 conj_5_14


/-- Dihedral single-cell string certificate, modulus 7, n = 5. -/
def cert_7_5 : List (List (List ℕ)) :=
  [[[1,1,1,1,1], [2,1,1,1], [2,2,1], [3,1,1], [3,2], [4,1], [5]]]

theorem cover_7_5 : checkCover 5 cert_7_5 = true := by decide +kernel
theorem chains_7_5 : checkChains 7 5 cert_7_5 = true := by decide +kernel
theorem conj_7_5 : checkConj cert_7_5 = true := by decide +kernel

theorem stringCert_7_5 : IsStringCert 7 5 cert_7_5 :=
  isStringCert_of_checks cover_7_5 chains_7_5 conj_7_5


/-- Dihedral single-cell string certificate, modulus 7, n = 12. -/
def cert_7_12 : List (List (List ℕ)) :=
  [[[7,4,1], [8,3,1], [8,4], [9,3], [10,2], [11,1], [12]],
  [[6,3,1,1,1], [6,4,1,1], [7,3,1,1], [8,2,1,1], [9,1,1,1], [9,2,1], [10,1,1]],
  [[5,3,1,1,1,1], [5,4,1,1,1], [5,5,1,1], [5,5,2], [6,5,1], [6,6], [7,5]],
  [[5,1,1,1,1,1,1,1], [5,2,1,1,1,1,1], [6,1,1,1,1,1,1], [6,2,1,1,1,1], [7,1,1,1,1,1], [7,2,1,1,1], [8,1,1,1,1]],
  [[3,3,3,3], [4,3,3,2], [5,3,2,2], [6,2,2,2], [7,2,2,1], [7,3,2], [8,2,2]],
  [[3,3,3,1,1,1], [3,3,3,2,1], [4,3,2,2,1], [4,4,2,2], [5,4,2,1], [5,4,3], [6,3,3]],
  [[3,3,2,2,1,1], [4,3,2,1,1,1], [4,3,3,1,1], [5,3,2,1,1], [5,3,3,1], [6,3,2,1], [6,4,2]],
  [[3,3,1,1,1,1,1,1], [3,3,2,1,1,1,1], [4,3,1,1,1,1,1], [4,4,1,1,1,1], [4,4,2,1,1], [4,4,3,1], [4,4,4]],
  [[3,1,1,1,1,1,1,1,1,1], [3,2,1,1,1,1,1,1,1], [4,1,1,1,1,1,1,1,1], [4,2,1,1,1,1,1,1], [4,2,2,1,1,1,1], [4,2,2,2,1,1], [5,2,2,1,1,1]],
  [[2,2,2,2,2,1,1], [2,2,2,2,2,2], [3,2,2,2,2,1], [3,3,2,2,2], [4,2,2,2,2], [5,2,2,2,1], [6,2,2,1,1]],
  [[1,1,1,1,1,1,1,1,1,1,1,1], [2,1,1,1,1,1,1,1,1,1,1], [2,2,1,1,1,1,1,1,1,1], [2,2,2,1,1,1,1,1,1], [2,2,2,2,1,1,1,1], [3,2,2,1,1,1,1,1], [3,2,2,2,1,1,1]]]

theorem cover_7_12 : checkCover 12 cert_7_12 = true := by decide +kernel
theorem chains_7_12 : checkChains 7 12 cert_7_12 = true := by decide +kernel
theorem conj_7_12 : checkConj cert_7_12 = true := by decide +kernel

theorem stringCert_7_12 : IsStringCert 7 12 cert_7_12 :=
  isStringCert_of_checks cover_7_12 chains_7_12 conj_7_12


end OPAC001
