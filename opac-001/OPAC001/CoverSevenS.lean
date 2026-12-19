/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The extended `m = 7` rule is complete for `n = 7k + 5 ≤ 47`

See `CoverSevenSA` for the method. Finitely many `n` only; OPAC-001 remains open.
-/
import OPAC001.CoverSevenS40_0
import OPAC001.CoverSevenS40_1
import OPAC001.CoverSevenS40_2
import OPAC001.CoverSevenS40_3
import OPAC001.CoverSevenS40_4
import OPAC001.CoverSevenS40_5
import OPAC001.CoverSevenS40_6
import OPAC001.CoverSevenS40_7
import OPAC001.CoverSevenS40_8
import OPAC001.CoverSevenS40_9
import OPAC001.CoverSevenS40_10
import OPAC001.CoverSevenS40_11
import OPAC001.CoverSevenS40_12
import OPAC001.CoverSevenS40_13
import OPAC001.CoverSevenS47_0
import OPAC001.CoverSevenS47_1
import OPAC001.CoverSevenS47_2
import OPAC001.CoverSevenS47_3
import OPAC001.CoverSevenS47_4
import OPAC001.CoverSevenS47_5
import OPAC001.CoverSevenS47_6
import OPAC001.CoverSevenS47_7
import OPAC001.CoverSevenS47_8
import OPAC001.CoverSevenS47_9
import OPAC001.CoverSevenS47_10
import OPAC001.CoverSevenS47_11
import OPAC001.CoverSevenS47_12
import OPAC001.CoverSevenS47_13
import OPAC001.CoverSevenS47_14
import OPAC001.CoverSevenS47_15
import OPAC001.CoverSevenS47_16
import OPAC001.CoverSevenS47_17
import OPAC001.CoverSevenS47_18
import OPAC001.CoverSevenS47_19
import OPAC001.CoverSevenS47_20
import OPAC001.CoverSevenS47_21
import OPAC001.CoverSevenS47_22
import OPAC001.CoverSevenS47_23
import OPAC001.CoverSevenS47_24
import OPAC001.CoverSevenS47_25
import OPAC001.CoverSevenS47_26
import OPAC001.CoverSevenS47_27
import OPAC001.CoverSevenS47_28
import OPAC001.CoverSevenS47_29
import OPAC001.CoverSevenS47_30
import OPAC001.CoverSevenS47_31
import OPAC001.CoverSevenS47_32
import OPAC001.CoverSevenS47_33
import OPAC001.CoverSevenS47_34
import OPAC001.CoverSevenS47_35
import OPAC001.CoverSevenS47_36
import OPAC001.CoverSevenS47_37
import OPAC001.CoverSevenS47_38
import OPAC001.CoverSevenS47_39
import OPAC001.CoverSevenS47_40
import OPAC001.CoverSevenS47_41
import OPAC001.CoverSevenS47_42
import OPAC001.CoverSevenS47_43
import OPAC001.CoverSeven

namespace OPAC001
namespace InertSeven

theorem d40_4_4 : ∀ t ∈ gen 38 4 32, CovLS 5 (4 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 5 (4 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_4_4_1 t ht, d40_4_4_2 t ht, d40_4_4_3 t ht, d40_4_4_4 t ht]

theorem d40_4 : ∀ t ∈ gen 39 4 36, CovLS 5 (4 :: t) :=
  gen_split (P := fun t => CovLS 5 (4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_4_1 t ht, d40_4_2 t ht, d40_4_3 t ht, d40_4_4 t ht]

theorem d40_5_5_5 : ∀ t ∈ gen 37 5 25, CovLS 5 (5 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 5 (5 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_5_5_5_1 t ht, d40_5_5_5_2 t ht, d40_5_5_5_3 t ht, d40_5_5_5_4 t ht, d40_5_5_5_5 t ht]

theorem d40_5_5 : ∀ t ∈ gen 38 5 30, CovLS 5 (5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 5 (5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_5_5_1 t ht, d40_5_5_2 t ht, d40_5_5_3 t ht, d40_5_5_4 t ht, d40_5_5_5 t ht]

theorem d40_5 : ∀ t ∈ gen 39 5 35, CovLS 5 (5 :: t) :=
  gen_split (P := fun t => CovLS 5 (5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_5_1 t ht, d40_5_2 t ht, d40_5_3 t ht, d40_5_4 t ht, d40_5_5 t ht]

theorem d40_6_5 : ∀ t ∈ gen 38 5 29, CovLS 5 (6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 5 (6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_6_5_1 t ht, d40_6_5_2 t ht, d40_6_5_3 t ht, d40_6_5_4 t ht, d40_6_5_5 t ht]

theorem d40_6_6_6 : ∀ t ∈ gen 37 6 22, CovLS 5 (6 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (6 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_6_6_6_1 t ht, d40_6_6_6_2 t ht, d40_6_6_6_3 t ht, d40_6_6_6_4 t ht, d40_6_6_6_5 t ht, d40_6_6_6_6 t ht]

theorem d40_6_6 : ∀ t ∈ gen 38 6 28, CovLS 5 (6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_6_6_1 t ht, d40_6_6_2 t ht, d40_6_6_3 t ht, d40_6_6_4 t ht, d40_6_6_5 t ht, d40_6_6_6 t ht]

theorem d40_6 : ∀ t ∈ gen 39 6 34, CovLS 5 (6 :: t) :=
  gen_split (P := fun t => CovLS 5 (6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_6_1 t ht, d40_6_2 t ht, d40_6_3 t ht, d40_6_4 t ht, d40_6_5 t ht, d40_6_6 t ht]

theorem d40_7_5 : ∀ t ∈ gen 38 5 28, CovLS 5 (7 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 5 (7 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_7_5_1 t ht, d40_7_5_2 t ht, d40_7_5_3 t ht, d40_7_5_4 t ht, d40_7_5_5 t ht]

theorem d40_7_6 : ∀ t ∈ gen 38 6 27, CovLS 5 (7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_7_6_1 t ht, d40_7_6_2 t ht, d40_7_6_3 t ht, d40_7_6_4 t ht, d40_7_6_5 t ht, d40_7_6_6 t ht]

theorem d40_7_7 : ∀ t ∈ gen 38 7 26, CovLS 5 (7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 5 (7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_7_7_1 t ht, d40_7_7_2 t ht, d40_7_7_3 t ht, d40_7_7_4 t ht, d40_7_7_5 t ht, d40_7_7_6 t ht, d40_7_7_7 t ht]

theorem d40_7 : ∀ t ∈ gen 39 7 33, CovLS 5 (7 :: t) :=
  gen_split (P := fun t => CovLS 5 (7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_7_1 t ht, d40_7_2 t ht, d40_7_3 t ht, d40_7_4 t ht, d40_7_5 t ht, d40_7_6 t ht, d40_7_7 t ht]

theorem d40_8_5 : ∀ t ∈ gen 38 5 27, CovLS 5 (8 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 5 (8 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_8_5_1 t ht, d40_8_5_2 t ht, d40_8_5_3 t ht, d40_8_5_4 t ht, d40_8_5_5 t ht]

theorem d40_8_6 : ∀ t ∈ gen 38 6 26, CovLS 5 (8 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (8 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_8_6_1 t ht, d40_8_6_2 t ht, d40_8_6_3 t ht, d40_8_6_4 t ht, d40_8_6_5 t ht, d40_8_6_6 t ht]

theorem d40_8_7 : ∀ t ∈ gen 38 7 25, CovLS 5 (8 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 5 (8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_8_7_1 t ht, d40_8_7_2 t ht, d40_8_7_3 t ht, d40_8_7_4 t ht, d40_8_7_5 t ht, d40_8_7_6 t ht, d40_8_7_7 t ht]

theorem d40_8_8 : ∀ t ∈ gen 38 8 24, CovLS 5 (8 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 5 (8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_8_8_1 t ht, d40_8_8_2 t ht, d40_8_8_3 t ht, d40_8_8_4 t ht, d40_8_8_5 t ht, d40_8_8_6 t ht, d40_8_8_7 t ht, d40_8_8_8 t ht]

theorem d40_8 : ∀ t ∈ gen 39 8 32, CovLS 5 (8 :: t) :=
  gen_split (P := fun t => CovLS 5 (8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_8_1 t ht, d40_8_2 t ht, d40_8_3 t ht, d40_8_4 t ht, d40_8_5 t ht, d40_8_6 t ht, d40_8_7 t ht, d40_8_8 t ht]

theorem d40_9_5 : ∀ t ∈ gen 38 5 26, CovLS 5 (9 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 5 (9 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_9_5_1 t ht, d40_9_5_2 t ht, d40_9_5_3 t ht, d40_9_5_4 t ht, d40_9_5_5 t ht]

theorem d40_9_6 : ∀ t ∈ gen 38 6 25, CovLS 5 (9 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (9 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_9_6_1 t ht, d40_9_6_2 t ht, d40_9_6_3 t ht, d40_9_6_4 t ht, d40_9_6_5 t ht, d40_9_6_6 t ht]

theorem d40_9_7 : ∀ t ∈ gen 38 7 24, CovLS 5 (9 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 5 (9 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_9_7_1 t ht, d40_9_7_2 t ht, d40_9_7_3 t ht, d40_9_7_4 t ht, d40_9_7_5 t ht, d40_9_7_6 t ht, d40_9_7_7 t ht]

theorem d40_9_8 : ∀ t ∈ gen 38 8 23, CovLS 5 (9 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 5 (9 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_9_8_1 t ht, d40_9_8_2 t ht, d40_9_8_3 t ht, d40_9_8_4 t ht, d40_9_8_5 t ht, d40_9_8_6 t ht, d40_9_8_7 t ht, d40_9_8_8 t ht]

theorem d40_9_9 : ∀ t ∈ gen 38 9 22, CovLS 5 (9 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 5 (9 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_9_9_1 t ht, d40_9_9_2 t ht, d40_9_9_3 t ht, d40_9_9_4 t ht, d40_9_9_5 t ht, d40_9_9_6 t ht, d40_9_9_7 t ht, d40_9_9_8 t ht, d40_9_9_9 t ht]

theorem d40_9 : ∀ t ∈ gen 39 9 31, CovLS 5 (9 :: t) :=
  gen_split (P := fun t => CovLS 5 (9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_9_1 t ht, d40_9_2 t ht, d40_9_3 t ht, d40_9_4 t ht, d40_9_5 t ht, d40_9_6 t ht, d40_9_7 t ht, d40_9_8 t ht, d40_9_9 t ht]

theorem d40_10_5 : ∀ t ∈ gen 38 5 25, CovLS 5 (10 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 5 (10 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_10_5_1 t ht, d40_10_5_2 t ht, d40_10_5_3 t ht, d40_10_5_4 t ht, d40_10_5_5 t ht]

theorem d40_10_6 : ∀ t ∈ gen 38 6 24, CovLS 5 (10 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (10 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_10_6_1 t ht, d40_10_6_2 t ht, d40_10_6_3 t ht, d40_10_6_4 t ht, d40_10_6_5 t ht, d40_10_6_6 t ht]

theorem d40_10_7 : ∀ t ∈ gen 38 7 23, CovLS 5 (10 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 5 (10 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_10_7_1 t ht, d40_10_7_2 t ht, d40_10_7_3 t ht, d40_10_7_4 t ht, d40_10_7_5 t ht, d40_10_7_6 t ht, d40_10_7_7 t ht]

theorem d40_10_8 : ∀ t ∈ gen 38 8 22, CovLS 5 (10 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 5 (10 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_10_8_1 t ht, d40_10_8_2 t ht, d40_10_8_3 t ht, d40_10_8_4 t ht, d40_10_8_5 t ht, d40_10_8_6 t ht, d40_10_8_7 t ht, d40_10_8_8 t ht]

theorem d40_10_9 : ∀ t ∈ gen 38 9 21, CovLS 5 (10 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 5 (10 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_10_9_1 t ht, d40_10_9_2 t ht, d40_10_9_3 t ht, d40_10_9_4 t ht, d40_10_9_5 t ht, d40_10_9_6 t ht, d40_10_9_7 t ht, d40_10_9_8 t ht, d40_10_9_9 t ht]

theorem d40_10_10 : ∀ t ∈ gen 38 10 20, CovLS 5 (10 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 5 (10 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_10_10_1 t ht, d40_10_10_2 t ht, d40_10_10_3 t ht, d40_10_10_4 t ht, d40_10_10_5 t ht, d40_10_10_6 t ht, d40_10_10_7 t ht, d40_10_10_8 t ht, d40_10_10_9 t ht, d40_10_10_10 t ht]

theorem d40_10 : ∀ t ∈ gen 39 10 30, CovLS 5 (10 :: t) :=
  gen_split (P := fun t => CovLS 5 (10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_10_1 t ht, d40_10_2 t ht, d40_10_3 t ht, d40_10_4 t ht, d40_10_5 t ht, d40_10_6 t ht, d40_10_7 t ht, d40_10_8 t ht, d40_10_9 t ht, d40_10_10 t ht]

theorem d40_11_6 : ∀ t ∈ gen 38 6 23, CovLS 5 (11 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (11 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_11_6_1 t ht, d40_11_6_2 t ht, d40_11_6_3 t ht, d40_11_6_4 t ht, d40_11_6_5 t ht, d40_11_6_6 t ht]

theorem d40_11_7 : ∀ t ∈ gen 38 7 22, CovLS 5 (11 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 5 (11 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_11_7_1 t ht, d40_11_7_2 t ht, d40_11_7_3 t ht, d40_11_7_4 t ht, d40_11_7_5 t ht, d40_11_7_6 t ht, d40_11_7_7 t ht]

theorem d40_11_8 : ∀ t ∈ gen 38 8 21, CovLS 5 (11 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 5 (11 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_11_8_1 t ht, d40_11_8_2 t ht, d40_11_8_3 t ht, d40_11_8_4 t ht, d40_11_8_5 t ht, d40_11_8_6 t ht, d40_11_8_7 t ht, d40_11_8_8 t ht]

theorem d40_11_9 : ∀ t ∈ gen 38 9 20, CovLS 5 (11 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 5 (11 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_11_9_1 t ht, d40_11_9_2 t ht, d40_11_9_3 t ht, d40_11_9_4 t ht, d40_11_9_5 t ht, d40_11_9_6 t ht, d40_11_9_7 t ht, d40_11_9_8 t ht, d40_11_9_9 t ht]

theorem d40_11_10 : ∀ t ∈ gen 38 10 19, CovLS 5 (11 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 5 (11 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_11_10_1 t ht, d40_11_10_2 t ht, d40_11_10_3 t ht, d40_11_10_4 t ht, d40_11_10_5 t ht, d40_11_10_6 t ht, d40_11_10_7 t ht, d40_11_10_8 t ht, d40_11_10_9 t ht, d40_11_10_10 t ht]

theorem d40_11_11 : ∀ t ∈ gen 38 11 18, CovLS 5 (11 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 5 (11 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_11_11_1 t ht, d40_11_11_2 t ht, d40_11_11_3 t ht, d40_11_11_4 t ht, d40_11_11_5 t ht, d40_11_11_6 t ht, d40_11_11_7 t ht, d40_11_11_8 t ht, d40_11_11_9 t ht, d40_11_11_10 t ht, d40_11_11_11 t ht]

theorem d40_11 : ∀ t ∈ gen 39 11 29, CovLS 5 (11 :: t) :=
  gen_split (P := fun t => CovLS 5 (11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_11_1 t ht, d40_11_2 t ht, d40_11_3 t ht, d40_11_4 t ht, d40_11_5 t ht, d40_11_6 t ht, d40_11_7 t ht, d40_11_8 t ht, d40_11_9 t ht, d40_11_10 t ht, d40_11_11 t ht]

theorem d40_12_6 : ∀ t ∈ gen 38 6 22, CovLS 5 (12 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 5 (12 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_12_6_1 t ht, d40_12_6_2 t ht, d40_12_6_3 t ht, d40_12_6_4 t ht, d40_12_6_5 t ht, d40_12_6_6 t ht]

theorem d40_12_7 : ∀ t ∈ gen 38 7 21, CovLS 5 (12 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 5 (12 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_12_7_1 t ht, d40_12_7_2 t ht, d40_12_7_3 t ht, d40_12_7_4 t ht, d40_12_7_5 t ht, d40_12_7_6 t ht, d40_12_7_7 t ht]

theorem d40_12_8 : ∀ t ∈ gen 38 8 20, CovLS 5 (12 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 5 (12 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_12_8_1 t ht, d40_12_8_2 t ht, d40_12_8_3 t ht, d40_12_8_4 t ht, d40_12_8_5 t ht, d40_12_8_6 t ht, d40_12_8_7 t ht, d40_12_8_8 t ht]

theorem d40_12_9 : ∀ t ∈ gen 38 9 19, CovLS 5 (12 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 5 (12 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_12_9_1 t ht, d40_12_9_2 t ht, d40_12_9_3 t ht, d40_12_9_4 t ht, d40_12_9_5 t ht, d40_12_9_6 t ht, d40_12_9_7 t ht, d40_12_9_8 t ht, d40_12_9_9 t ht]

theorem d40_12 : ∀ t ∈ gen 39 12 28, CovLS 5 (12 :: t) :=
  gen_split (P := fun t => CovLS 5 (12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_12_1 t ht, d40_12_2 t ht, d40_12_3 t ht, d40_12_4 t ht, d40_12_5 t ht, d40_12_6 t ht, d40_12_7 t ht, d40_12_8 t ht, d40_12_9 t ht, d40_12_10 t ht, d40_12_11 t ht, d40_12_12 t ht]

theorem d40_13_7 : ∀ t ∈ gen 38 7 20, CovLS 5 (13 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 5 (13 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_13_7_1 t ht, d40_13_7_2 t ht, d40_13_7_3 t ht, d40_13_7_4 t ht, d40_13_7_5 t ht, d40_13_7_6 t ht, d40_13_7_7 t ht]

theorem d40_13_8 : ∀ t ∈ gen 38 8 19, CovLS 5 (13 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 5 (13 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_13_8_1 t ht, d40_13_8_2 t ht, d40_13_8_3 t ht, d40_13_8_4 t ht, d40_13_8_5 t ht, d40_13_8_6 t ht, d40_13_8_7 t ht, d40_13_8_8 t ht]

theorem d40_13 : ∀ t ∈ gen 39 13 27, CovLS 5 (13 :: t) :=
  gen_split (P := fun t => CovLS 5 (13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_13_1 t ht, d40_13_2 t ht, d40_13_3 t ht, d40_13_4 t ht, d40_13_5 t ht, d40_13_6 t ht, d40_13_7 t ht, d40_13_8 t ht, d40_13_9 t ht, d40_13_10 t ht, d40_13_11 t ht, d40_13_12 t ht, d40_13_13 t ht]

theorem d40_14 : ∀ t ∈ gen 39 14 26, CovLS 5 (14 :: t) :=
  gen_split (P := fun t => CovLS 5 (14 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 14 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_14_1 t ht, d40_14_2 t ht, d40_14_3 t ht, d40_14_4 t ht, d40_14_5 t ht, d40_14_6 t ht, d40_14_7 t ht, d40_14_8 t ht, d40_14_9 t ht, d40_14_10 t ht, d40_14_11 t ht, d40_14_12 t ht, d40_14_13 t ht, d40_14_14 t ht]

theorem d40_15 : ∀ t ∈ gen 39 15 25, CovLS 5 (15 :: t) :=
  gen_split (P := fun t => CovLS 5 (15 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 15 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_15_1 t ht, d40_15_2 t ht, d40_15_3 t ht, d40_15_4 t ht, d40_15_5 t ht, d40_15_6 t ht, d40_15_7 t ht, d40_15_8 t ht, d40_15_9 t ht, d40_15_10 t ht, d40_15_11 t ht, d40_15_12 t ht, d40_15_13 t ht, d40_15_14 t ht, d40_15_15 t ht]

theorem d40_16 : ∀ t ∈ gen 39 16 24, CovLS 5 (16 :: t) :=
  gen_split (P := fun t => CovLS 5 (16 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 16 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_16_1 t ht, d40_16_2 t ht, d40_16_3 t ht, d40_16_4 t ht, d40_16_5 t ht, d40_16_6 t ht, d40_16_7 t ht, d40_16_8 t ht, d40_16_9 t ht, d40_16_10 t ht, d40_16_11 t ht, d40_16_12 t ht, d40_16_13 t ht, d40_16_14 t ht, d40_16_15 t ht, d40_16_16 t ht]

theorem d40_17 : ∀ t ∈ gen 39 17 23, CovLS 5 (17 :: t) :=
  gen_split (P := fun t => CovLS 5 (17 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 17 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_17_1 t ht, d40_17_2 t ht, d40_17_3 t ht, d40_17_4 t ht, d40_17_5 t ht, d40_17_6 t ht, d40_17_7 t ht, d40_17_8 t ht, d40_17_9 t ht, d40_17_10 t ht, d40_17_11 t ht, d40_17_12 t ht, d40_17_13 t ht, d40_17_14 t ht, d40_17_15 t ht, d40_17_16 t ht, d40_17_17 t ht]

theorem d40_18 : ∀ t ∈ gen 39 18 22, CovLS 5 (18 :: t) :=
  gen_split (P := fun t => CovLS 5 (18 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 18 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_18_1 t ht, d40_18_2 t ht, d40_18_3 t ht, d40_18_4 t ht, d40_18_5 t ht, d40_18_6 t ht, d40_18_7 t ht, d40_18_8 t ht, d40_18_9 t ht, d40_18_10 t ht, d40_18_11 t ht, d40_18_12 t ht, d40_18_13 t ht, d40_18_14 t ht, d40_18_15 t ht, d40_18_16 t ht, d40_18_17 t ht, d40_18_18 t ht]

theorem d40_19 : ∀ t ∈ gen 39 19 21, CovLS 5 (19 :: t) :=
  gen_split (P := fun t => CovLS 5 (19 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 19 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_19_1 t ht, d40_19_2 t ht, d40_19_3 t ht, d40_19_4 t ht, d40_19_5 t ht, d40_19_6 t ht, d40_19_7 t ht, d40_19_8 t ht, d40_19_9 t ht, d40_19_10 t ht, d40_19_11 t ht, d40_19_12 t ht, d40_19_13 t ht, d40_19_14 t ht, d40_19_15 t ht, d40_19_16 t ht, d40_19_17 t ht, d40_19_18 t ht, d40_19_19 t ht]

theorem d40_20 : ∀ t ∈ gen 39 20 20, CovLS 5 (20 :: t) :=
  gen_split (P := fun t => CovLS 5 (20 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 20 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_20_1 t ht, d40_20_2 t ht, d40_20_3 t ht, d40_20_4 t ht, d40_20_5 t ht, d40_20_6 t ht, d40_20_7 t ht, d40_20_8 t ht, d40_20_9 t ht, d40_20_10 t ht, d40_20_11 t ht, d40_20_12 t ht, d40_20_13 t ht, d40_20_14 t ht, d40_20_15 t ht, d40_20_16 t ht, d40_20_17 t ht, d40_20_18 t ht, d40_20_19 t ht, d40_20_20 t ht]

theorem d40_21 : ∀ t ∈ gen 39 21 19, CovLS 5 (21 :: t) :=
  gen_split (P := fun t => CovLS 5 (21 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 19 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_21_1 t ht, d40_21_2 t ht, d40_21_3 t ht, d40_21_4 t ht, d40_21_5 t ht, d40_21_6 t ht, d40_21_7 t ht, d40_21_8 t ht, d40_21_9 t ht, d40_21_10 t ht, d40_21_11 t ht, d40_21_12 t ht, d40_21_13 t ht, d40_21_14 t ht, d40_21_15 t ht, d40_21_16 t ht, d40_21_17 t ht, d40_21_18 t ht, d40_21_19 t ht]

theorem d40_22 : ∀ t ∈ gen 39 22 18, CovLS 5 (22 :: t) :=
  gen_split (P := fun t => CovLS 5 (22 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 18 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_22_1 t ht, d40_22_2 t ht, d40_22_3 t ht, d40_22_4 t ht, d40_22_5 t ht, d40_22_6 t ht, d40_22_7 t ht, d40_22_8 t ht, d40_22_9 t ht, d40_22_10 t ht, d40_22_11 t ht, d40_22_12 t ht, d40_22_13 t ht, d40_22_14 t ht, d40_22_15 t ht, d40_22_16 t ht, d40_22_17 t ht, d40_22_18 t ht]

theorem covS40 : ∀ t ∈ gen 40 40 40, CovLS 5 t :=
  gen_split (P := fun t => CovLS 5 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 40 := by norm_num at hj2; omega
    interval_cases j
    exacts [d40_1 t ht, d40_2 t ht, d40_3 t ht, d40_4 t ht, d40_5 t ht, d40_6 t ht, d40_7 t ht, d40_8 t ht, d40_9 t ht, d40_10 t ht, d40_11 t ht, d40_12 t ht, d40_13 t ht, d40_14 t ht, d40_15 t ht, d40_16 t ht, d40_17 t ht, d40_18 t ht, d40_19 t ht, d40_20 t ht, d40_21 t ht, d40_22 t ht, d40_23 t ht, d40_24 t ht, d40_25 t ht, d40_26 t ht, d40_27 t ht, d40_28 t ht, d40_29 t ht, d40_30 t ht, d40_31 t ht, d40_32 t ht, d40_33 t ht, d40_34 t ht, d40_35 t ht, d40_36 t ht, d40_37 t ht, d40_38 t ht, d40_39 t ht, d40_40 t ht]

theorem d47_4_4_4 : ∀ t ∈ gen 44 4 35, CovLS 6 (4 :: 4 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (4 :: 4 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_4_4_4_1 t ht, d47_4_4_4_2 t ht, d47_4_4_4_3 t ht, d47_4_4_4_4 t ht]

theorem d47_4_4 : ∀ t ∈ gen 45 4 39, CovLS 6 (4 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (4 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_4_4_1 t ht, d47_4_4_2 t ht, d47_4_4_3 t ht, d47_4_4_4 t ht]

theorem d47_4 : ∀ t ∈ gen 46 4 43, CovLS 6 (4 :: t) :=
  gen_split (P := fun t => CovLS 6 (4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_4_1 t ht, d47_4_2 t ht, d47_4_3 t ht, d47_4_4 t ht]

theorem d47_5_4_4 : ∀ t ∈ gen 44 4 34, CovLS 6 (5 :: 4 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (5 :: 4 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_5_4_4_1 t ht, d47_5_4_4_2 t ht, d47_5_4_4_3 t ht, d47_5_4_4_4 t ht]

theorem d47_5_4 : ∀ t ∈ gen 45 4 38, CovLS 6 (5 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (5 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_5_4_1 t ht, d47_5_4_2 t ht, d47_5_4_3 t ht, d47_5_4_4 t ht]

theorem d47_5_5_4 : ∀ t ∈ gen 44 4 33, CovLS 6 (5 :: 5 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (5 :: 5 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_5_5_4_1 t ht, d47_5_5_4_2 t ht, d47_5_5_4_3 t ht, d47_5_5_4_4 t ht]

theorem d47_5_5_5_5 : ∀ t ∈ gen 43 5 27, CovLS 6 (5 :: 5 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (5 :: 5 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_5_5_5_5_1 t ht, d47_5_5_5_5_2 t ht, d47_5_5_5_5_3 t ht, d47_5_5_5_5_4 t ht, d47_5_5_5_5_5 t ht]

theorem d47_5_5_5 : ∀ t ∈ gen 44 5 32, CovLS 6 (5 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (5 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_5_5_5_1 t ht, d47_5_5_5_2 t ht, d47_5_5_5_3 t ht, d47_5_5_5_4 t ht, d47_5_5_5_5 t ht]

theorem d47_5_5 : ∀ t ∈ gen 45 5 37, CovLS 6 (5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_5_5_1 t ht, d47_5_5_2 t ht, d47_5_5_3 t ht, d47_5_5_4 t ht, d47_5_5_5 t ht]

theorem d47_5 : ∀ t ∈ gen 46 5 42, CovLS 6 (5 :: t) :=
  gen_split (P := fun t => CovLS 6 (5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_5_1 t ht, d47_5_2 t ht, d47_5_3 t ht, d47_5_4 t ht, d47_5_5 t ht]

theorem d47_6_4_4 : ∀ t ∈ gen 44 4 33, CovLS 6 (6 :: 4 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 4 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_4_4_1 t ht, d47_6_4_4_2 t ht, d47_6_4_4_3 t ht, d47_6_4_4_4 t ht]

theorem d47_6_4 : ∀ t ∈ gen 45 4 37, CovLS 6 (6 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_4_1 t ht, d47_6_4_2 t ht, d47_6_4_3 t ht, d47_6_4_4 t ht]

theorem d47_6_5_4 : ∀ t ∈ gen 44 4 32, CovLS 6 (6 :: 5 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 5 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_5_4_1 t ht, d47_6_5_4_2 t ht, d47_6_5_4_3 t ht, d47_6_5_4_4 t ht]

theorem d47_6_5_5_5 : ∀ t ∈ gen 43 5 26, CovLS 6 (6 :: 5 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 5 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_5_5_5_1 t ht, d47_6_5_5_5_2 t ht, d47_6_5_5_5_3 t ht, d47_6_5_5_5_4 t ht, d47_6_5_5_5_5 t ht]

theorem d47_6_5_5 : ∀ t ∈ gen 44 5 31, CovLS 6 (6 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_5_5_1 t ht, d47_6_5_5_2 t ht, d47_6_5_5_3 t ht, d47_6_5_5_4 t ht, d47_6_5_5_5 t ht]

theorem d47_6_5 : ∀ t ∈ gen 45 5 36, CovLS 6 (6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_5_1 t ht, d47_6_5_2 t ht, d47_6_5_3 t ht, d47_6_5_4 t ht, d47_6_5_5 t ht]

theorem d47_6_6_5_5 : ∀ t ∈ gen 43 5 25, CovLS 6 (6 :: 6 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 6 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_6_5_5_1 t ht, d47_6_6_5_5_2 t ht, d47_6_6_5_5_3 t ht, d47_6_6_5_5_4 t ht, d47_6_6_5_5_5 t ht]

theorem d47_6_6_5 : ∀ t ∈ gen 44 5 30, CovLS 6 (6 :: 6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_6_5_1 t ht, d47_6_6_5_2 t ht, d47_6_6_5_3 t ht, d47_6_6_5_4 t ht, d47_6_6_5_5 t ht]

theorem d47_6_6_6_6 : ∀ t ∈ gen 43 6 23, CovLS 6 (6 :: 6 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 6 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_6_6_6_1 t ht, d47_6_6_6_6_2 t ht, d47_6_6_6_6_3 t ht, d47_6_6_6_6_4 t ht, d47_6_6_6_6_5 t ht, d47_6_6_6_6_6 t ht]

theorem d47_6_6_6 : ∀ t ∈ gen 44 6 29, CovLS 6 (6 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_6_6_1 t ht, d47_6_6_6_2 t ht, d47_6_6_6_3 t ht, d47_6_6_6_4 t ht, d47_6_6_6_5 t ht, d47_6_6_6_6 t ht]

theorem d47_6_6 : ∀ t ∈ gen 45 6 35, CovLS 6 (6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_6_1 t ht, d47_6_6_2 t ht, d47_6_6_3 t ht, d47_6_6_4 t ht, d47_6_6_5 t ht, d47_6_6_6 t ht]

theorem d47_6 : ∀ t ∈ gen 46 6 41, CovLS 6 (6 :: t) :=
  gen_split (P := fun t => CovLS 6 (6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_6_1 t ht, d47_6_2 t ht, d47_6_3 t ht, d47_6_4 t ht, d47_6_5 t ht, d47_6_6 t ht]

theorem d47_7_4_4 : ∀ t ∈ gen 44 4 32, CovLS 6 (7 :: 4 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 4 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_4_4_1 t ht, d47_7_4_4_2 t ht, d47_7_4_4_3 t ht, d47_7_4_4_4 t ht]

theorem d47_7_4 : ∀ t ∈ gen 45 4 36, CovLS 6 (7 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_4_1 t ht, d47_7_4_2 t ht, d47_7_4_3 t ht, d47_7_4_4 t ht]

theorem d47_7_5_5_5 : ∀ t ∈ gen 43 5 25, CovLS 6 (7 :: 5 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 5 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_5_5_5_1 t ht, d47_7_5_5_5_2 t ht, d47_7_5_5_5_3 t ht, d47_7_5_5_5_4 t ht, d47_7_5_5_5_5 t ht]

theorem d47_7_5_5 : ∀ t ∈ gen 44 5 30, CovLS 6 (7 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_5_5_1 t ht, d47_7_5_5_2 t ht, d47_7_5_5_3 t ht, d47_7_5_5_4 t ht, d47_7_5_5_5 t ht]

theorem d47_7_5 : ∀ t ∈ gen 45 5 35, CovLS 6 (7 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_5_1 t ht, d47_7_5_2 t ht, d47_7_5_3 t ht, d47_7_5_4 t ht, d47_7_5_5 t ht]

theorem d47_7_6_5 : ∀ t ∈ gen 44 5 29, CovLS 6 (7 :: 6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_6_5_1 t ht, d47_7_6_5_2 t ht, d47_7_6_5_3 t ht, d47_7_6_5_4 t ht, d47_7_6_5_5 t ht]

theorem d47_7_6_6_6 : ∀ t ∈ gen 43 6 22, CovLS 6 (7 :: 6 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 6 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_6_6_6_1 t ht, d47_7_6_6_6_2 t ht, d47_7_6_6_6_3 t ht, d47_7_6_6_6_4 t ht, d47_7_6_6_6_5 t ht, d47_7_6_6_6_6 t ht]

theorem d47_7_6_6 : ∀ t ∈ gen 44 6 28, CovLS 6 (7 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_6_6_1 t ht, d47_7_6_6_2 t ht, d47_7_6_6_3 t ht, d47_7_6_6_4 t ht, d47_7_6_6_5 t ht, d47_7_6_6_6 t ht]

theorem d47_7_6 : ∀ t ∈ gen 45 6 34, CovLS 6 (7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_6_1 t ht, d47_7_6_2 t ht, d47_7_6_3 t ht, d47_7_6_4 t ht, d47_7_6_5 t ht, d47_7_6_6 t ht]

theorem d47_7_7_5 : ∀ t ∈ gen 44 5 28, CovLS 6 (7 :: 7 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 7 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_7_5_1 t ht, d47_7_7_5_2 t ht, d47_7_7_5_3 t ht, d47_7_7_5_4 t ht, d47_7_7_5_5 t ht]

theorem d47_7_7_6 : ∀ t ∈ gen 44 6 27, CovLS 6 (7 :: 7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_7_6_1 t ht, d47_7_7_6_2 t ht, d47_7_7_6_3 t ht, d47_7_7_6_4 t ht, d47_7_7_6_5 t ht, d47_7_7_6_6 t ht]

theorem d47_7_7_7 : ∀ t ∈ gen 44 7 26, CovLS 6 (7 :: 7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_7_7_1 t ht, d47_7_7_7_2 t ht, d47_7_7_7_3 t ht, d47_7_7_7_4 t ht, d47_7_7_7_5 t ht, d47_7_7_7_6 t ht, d47_7_7_7_7 t ht]

theorem d47_7_7 : ∀ t ∈ gen 45 7 33, CovLS 6 (7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_7_1 t ht, d47_7_7_2 t ht, d47_7_7_3 t ht, d47_7_7_4 t ht, d47_7_7_5 t ht, d47_7_7_6 t ht, d47_7_7_7 t ht]

theorem d47_7 : ∀ t ∈ gen 46 7 40, CovLS 6 (7 :: t) :=
  gen_split (P := fun t => CovLS 6 (7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_7_1 t ht, d47_7_2 t ht, d47_7_3 t ht, d47_7_4 t ht, d47_7_5 t ht, d47_7_6 t ht, d47_7_7 t ht]

theorem d47_8_4 : ∀ t ∈ gen 45 4 35, CovLS 6 (8 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_4_1 t ht, d47_8_4_2 t ht, d47_8_4_3 t ht, d47_8_4_4 t ht]

theorem d47_8_5_5 : ∀ t ∈ gen 44 5 29, CovLS 6 (8 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_5_5_1 t ht, d47_8_5_5_2 t ht, d47_8_5_5_3 t ht, d47_8_5_5_4 t ht, d47_8_5_5_5 t ht]

theorem d47_8_5 : ∀ t ∈ gen 45 5 34, CovLS 6 (8 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_5_1 t ht, d47_8_5_2 t ht, d47_8_5_3 t ht, d47_8_5_4 t ht, d47_8_5_5 t ht]

theorem d47_8_6_5 : ∀ t ∈ gen 44 5 28, CovLS 6 (8 :: 6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_6_5_1 t ht, d47_8_6_5_2 t ht, d47_8_6_5_3 t ht, d47_8_6_5_4 t ht, d47_8_6_5_5 t ht]

theorem d47_8_6_6 : ∀ t ∈ gen 44 6 27, CovLS 6 (8 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_6_6_1 t ht, d47_8_6_6_2 t ht, d47_8_6_6_3 t ht, d47_8_6_6_4 t ht, d47_8_6_6_5 t ht, d47_8_6_6_6 t ht]

theorem d47_8_6 : ∀ t ∈ gen 45 6 33, CovLS 6 (8 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_6_1 t ht, d47_8_6_2 t ht, d47_8_6_3 t ht, d47_8_6_4 t ht, d47_8_6_5 t ht, d47_8_6_6 t ht]

theorem d47_8_7_5 : ∀ t ∈ gen 44 5 27, CovLS 6 (8 :: 7 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 7 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_7_5_1 t ht, d47_8_7_5_2 t ht, d47_8_7_5_3 t ht, d47_8_7_5_4 t ht, d47_8_7_5_5 t ht]

theorem d47_8_7_6 : ∀ t ∈ gen 44 6 26, CovLS 6 (8 :: 7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_7_6_1 t ht, d47_8_7_6_2 t ht, d47_8_7_6_3 t ht, d47_8_7_6_4 t ht, d47_8_7_6_5 t ht, d47_8_7_6_6 t ht]

theorem d47_8_7_7 : ∀ t ∈ gen 44 7 25, CovLS 6 (8 :: 7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_7_7_1 t ht, d47_8_7_7_2 t ht, d47_8_7_7_3 t ht, d47_8_7_7_4 t ht, d47_8_7_7_5 t ht, d47_8_7_7_6 t ht, d47_8_7_7_7 t ht]

theorem d47_8_7 : ∀ t ∈ gen 45 7 32, CovLS 6 (8 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_7_1 t ht, d47_8_7_2 t ht, d47_8_7_3 t ht, d47_8_7_4 t ht, d47_8_7_5 t ht, d47_8_7_6 t ht, d47_8_7_7 t ht]

theorem d47_8_8_5 : ∀ t ∈ gen 44 5 26, CovLS 6 (8 :: 8 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 8 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_8_5_1 t ht, d47_8_8_5_2 t ht, d47_8_8_5_3 t ht, d47_8_8_5_4 t ht, d47_8_8_5_5 t ht]

theorem d47_8_8_6 : ∀ t ∈ gen 44 6 25, CovLS 6 (8 :: 8 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 8 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_8_6_1 t ht, d47_8_8_6_2 t ht, d47_8_8_6_3 t ht, d47_8_8_6_4 t ht, d47_8_8_6_5 t ht, d47_8_8_6_6 t ht]

theorem d47_8_8_7 : ∀ t ∈ gen 44 7 24, CovLS 6 (8 :: 8 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_8_7_1 t ht, d47_8_8_7_2 t ht, d47_8_8_7_3 t ht, d47_8_8_7_4 t ht, d47_8_8_7_5 t ht, d47_8_8_7_6 t ht, d47_8_8_7_7 t ht]

theorem d47_8_8_8 : ∀ t ∈ gen 44 8 23, CovLS 6 (8 :: 8 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_8_8_1 t ht, d47_8_8_8_2 t ht, d47_8_8_8_3 t ht, d47_8_8_8_4 t ht, d47_8_8_8_5 t ht, d47_8_8_8_6 t ht, d47_8_8_8_7 t ht, d47_8_8_8_8 t ht]

theorem d47_8_8 : ∀ t ∈ gen 45 8 31, CovLS 6 (8 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_8_1 t ht, d47_8_8_2 t ht, d47_8_8_3 t ht, d47_8_8_4 t ht, d47_8_8_5 t ht, d47_8_8_6 t ht, d47_8_8_7 t ht, d47_8_8_8 t ht]

theorem d47_8 : ∀ t ∈ gen 46 8 39, CovLS 6 (8 :: t) :=
  gen_split (P := fun t => CovLS 6 (8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_8_1 t ht, d47_8_2 t ht, d47_8_3 t ht, d47_8_4 t ht, d47_8_5 t ht, d47_8_6 t ht, d47_8_7 t ht, d47_8_8 t ht]

theorem d47_9_4 : ∀ t ∈ gen 45 4 34, CovLS 6 (9 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_4_1 t ht, d47_9_4_2 t ht, d47_9_4_3 t ht, d47_9_4_4 t ht]

theorem d47_9_5_5 : ∀ t ∈ gen 44 5 28, CovLS 6 (9 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_5_5_1 t ht, d47_9_5_5_2 t ht, d47_9_5_5_3 t ht, d47_9_5_5_4 t ht, d47_9_5_5_5 t ht]

theorem d47_9_5 : ∀ t ∈ gen 45 5 33, CovLS 6 (9 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_5_1 t ht, d47_9_5_2 t ht, d47_9_5_3 t ht, d47_9_5_4 t ht, d47_9_5_5 t ht]

theorem d47_9_6_5 : ∀ t ∈ gen 44 5 27, CovLS 6 (9 :: 6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_6_5_1 t ht, d47_9_6_5_2 t ht, d47_9_6_5_3 t ht, d47_9_6_5_4 t ht, d47_9_6_5_5 t ht]

theorem d47_9_6_6 : ∀ t ∈ gen 44 6 26, CovLS 6 (9 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_6_6_1 t ht, d47_9_6_6_2 t ht, d47_9_6_6_3 t ht, d47_9_6_6_4 t ht, d47_9_6_6_5 t ht, d47_9_6_6_6 t ht]

theorem d47_9_6 : ∀ t ∈ gen 45 6 32, CovLS 6 (9 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_6_1 t ht, d47_9_6_2 t ht, d47_9_6_3 t ht, d47_9_6_4 t ht, d47_9_6_5 t ht, d47_9_6_6 t ht]

theorem d47_9_7_5 : ∀ t ∈ gen 44 5 26, CovLS 6 (9 :: 7 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 7 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_7_5_1 t ht, d47_9_7_5_2 t ht, d47_9_7_5_3 t ht, d47_9_7_5_4 t ht, d47_9_7_5_5 t ht]

theorem d47_9_7_6 : ∀ t ∈ gen 44 6 25, CovLS 6 (9 :: 7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_7_6_1 t ht, d47_9_7_6_2 t ht, d47_9_7_6_3 t ht, d47_9_7_6_4 t ht, d47_9_7_6_5 t ht, d47_9_7_6_6 t ht]

theorem d47_9_7_7 : ∀ t ∈ gen 44 7 24, CovLS 6 (9 :: 7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_7_7_1 t ht, d47_9_7_7_2 t ht, d47_9_7_7_3 t ht, d47_9_7_7_4 t ht, d47_9_7_7_5 t ht, d47_9_7_7_6 t ht, d47_9_7_7_7 t ht]

theorem d47_9_7 : ∀ t ∈ gen 45 7 31, CovLS 6 (9 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_7_1 t ht, d47_9_7_2 t ht, d47_9_7_3 t ht, d47_9_7_4 t ht, d47_9_7_5 t ht, d47_9_7_6 t ht, d47_9_7_7 t ht]

theorem d47_9_8_5 : ∀ t ∈ gen 44 5 25, CovLS 6 (9 :: 8 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 8 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_8_5_1 t ht, d47_9_8_5_2 t ht, d47_9_8_5_3 t ht, d47_9_8_5_4 t ht, d47_9_8_5_5 t ht]

theorem d47_9_8_6 : ∀ t ∈ gen 44 6 24, CovLS 6 (9 :: 8 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 8 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_8_6_1 t ht, d47_9_8_6_2 t ht, d47_9_8_6_3 t ht, d47_9_8_6_4 t ht, d47_9_8_6_5 t ht, d47_9_8_6_6 t ht]

theorem d47_9_8_7 : ∀ t ∈ gen 44 7 23, CovLS 6 (9 :: 8 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_8_7_1 t ht, d47_9_8_7_2 t ht, d47_9_8_7_3 t ht, d47_9_8_7_4 t ht, d47_9_8_7_5 t ht, d47_9_8_7_6 t ht, d47_9_8_7_7 t ht]

theorem d47_9_8_8 : ∀ t ∈ gen 44 8 22, CovLS 6 (9 :: 8 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_8_8_1 t ht, d47_9_8_8_2 t ht, d47_9_8_8_3 t ht, d47_9_8_8_4 t ht, d47_9_8_8_5 t ht, d47_9_8_8_6 t ht, d47_9_8_8_7 t ht, d47_9_8_8_8 t ht]

theorem d47_9_8 : ∀ t ∈ gen 45 8 30, CovLS 6 (9 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_8_1 t ht, d47_9_8_2 t ht, d47_9_8_3 t ht, d47_9_8_4 t ht, d47_9_8_5 t ht, d47_9_8_6 t ht, d47_9_8_7 t ht, d47_9_8_8 t ht]

theorem d47_9_9_6 : ∀ t ∈ gen 44 6 23, CovLS 6 (9 :: 9 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 9 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_9_6_1 t ht, d47_9_9_6_2 t ht, d47_9_9_6_3 t ht, d47_9_9_6_4 t ht, d47_9_9_6_5 t ht, d47_9_9_6_6 t ht]

theorem d47_9_9_7 : ∀ t ∈ gen 44 7 22, CovLS 6 (9 :: 9 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 9 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_9_7_1 t ht, d47_9_9_7_2 t ht, d47_9_9_7_3 t ht, d47_9_9_7_4 t ht, d47_9_9_7_5 t ht, d47_9_9_7_6 t ht, d47_9_9_7_7 t ht]

theorem d47_9_9_8 : ∀ t ∈ gen 44 8 21, CovLS 6 (9 :: 9 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 9 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_9_8_1 t ht, d47_9_9_8_2 t ht, d47_9_9_8_3 t ht, d47_9_9_8_4 t ht, d47_9_9_8_5 t ht, d47_9_9_8_6 t ht, d47_9_9_8_7 t ht, d47_9_9_8_8 t ht]

theorem d47_9_9_9 : ∀ t ∈ gen 44 9 20, CovLS 6 (9 :: 9 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 9 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_9_9_1 t ht, d47_9_9_9_2 t ht, d47_9_9_9_3 t ht, d47_9_9_9_4 t ht, d47_9_9_9_5 t ht, d47_9_9_9_6 t ht, d47_9_9_9_7 t ht, d47_9_9_9_8 t ht, d47_9_9_9_9 t ht]

theorem d47_9_9 : ∀ t ∈ gen 45 9 29, CovLS 6 (9 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_9_1 t ht, d47_9_9_2 t ht, d47_9_9_3 t ht, d47_9_9_4 t ht, d47_9_9_5 t ht, d47_9_9_6 t ht, d47_9_9_7 t ht, d47_9_9_8 t ht, d47_9_9_9 t ht]

theorem d47_9 : ∀ t ∈ gen 46 9 38, CovLS 6 (9 :: t) :=
  gen_split (P := fun t => CovLS 6 (9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_9_1 t ht, d47_9_2 t ht, d47_9_3 t ht, d47_9_4 t ht, d47_9_5 t ht, d47_9_6 t ht, d47_9_7 t ht, d47_9_8 t ht, d47_9_9 t ht]

theorem d47_10_4 : ∀ t ∈ gen 45 4 33, CovLS 6 (10 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_4_1 t ht, d47_10_4_2 t ht, d47_10_4_3 t ht, d47_10_4_4 t ht]

theorem d47_10_5_5 : ∀ t ∈ gen 44 5 27, CovLS 6 (10 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_5_5_1 t ht, d47_10_5_5_2 t ht, d47_10_5_5_3 t ht, d47_10_5_5_4 t ht, d47_10_5_5_5 t ht]

theorem d47_10_5 : ∀ t ∈ gen 45 5 32, CovLS 6 (10 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_5_1 t ht, d47_10_5_2 t ht, d47_10_5_3 t ht, d47_10_5_4 t ht, d47_10_5_5 t ht]

theorem d47_10_6_5 : ∀ t ∈ gen 44 5 26, CovLS 6 (10 :: 6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_6_5_1 t ht, d47_10_6_5_2 t ht, d47_10_6_5_3 t ht, d47_10_6_5_4 t ht, d47_10_6_5_5 t ht]

theorem d47_10_6_6 : ∀ t ∈ gen 44 6 25, CovLS 6 (10 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_6_6_1 t ht, d47_10_6_6_2 t ht, d47_10_6_6_3 t ht, d47_10_6_6_4 t ht, d47_10_6_6_5 t ht, d47_10_6_6_6 t ht]

theorem d47_10_6 : ∀ t ∈ gen 45 6 31, CovLS 6 (10 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_6_1 t ht, d47_10_6_2 t ht, d47_10_6_3 t ht, d47_10_6_4 t ht, d47_10_6_5 t ht, d47_10_6_6 t ht]

theorem d47_10_7_5 : ∀ t ∈ gen 44 5 25, CovLS 6 (10 :: 7 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 7 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_7_5_1 t ht, d47_10_7_5_2 t ht, d47_10_7_5_3 t ht, d47_10_7_5_4 t ht, d47_10_7_5_5 t ht]

theorem d47_10_7_6 : ∀ t ∈ gen 44 6 24, CovLS 6 (10 :: 7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_7_6_1 t ht, d47_10_7_6_2 t ht, d47_10_7_6_3 t ht, d47_10_7_6_4 t ht, d47_10_7_6_5 t ht, d47_10_7_6_6 t ht]

theorem d47_10_7_7 : ∀ t ∈ gen 44 7 23, CovLS 6 (10 :: 7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_7_7_1 t ht, d47_10_7_7_2 t ht, d47_10_7_7_3 t ht, d47_10_7_7_4 t ht, d47_10_7_7_5 t ht, d47_10_7_7_6 t ht, d47_10_7_7_7 t ht]

theorem d47_10_7 : ∀ t ∈ gen 45 7 30, CovLS 6 (10 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_7_1 t ht, d47_10_7_2 t ht, d47_10_7_3 t ht, d47_10_7_4 t ht, d47_10_7_5 t ht, d47_10_7_6 t ht, d47_10_7_7 t ht]

theorem d47_10_8_6 : ∀ t ∈ gen 44 6 23, CovLS 6 (10 :: 8 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 8 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_8_6_1 t ht, d47_10_8_6_2 t ht, d47_10_8_6_3 t ht, d47_10_8_6_4 t ht, d47_10_8_6_5 t ht, d47_10_8_6_6 t ht]

theorem d47_10_8_7 : ∀ t ∈ gen 44 7 22, CovLS 6 (10 :: 8 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_8_7_1 t ht, d47_10_8_7_2 t ht, d47_10_8_7_3 t ht, d47_10_8_7_4 t ht, d47_10_8_7_5 t ht, d47_10_8_7_6 t ht, d47_10_8_7_7 t ht]

theorem d47_10_8_8 : ∀ t ∈ gen 44 8 21, CovLS 6 (10 :: 8 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_8_8_1 t ht, d47_10_8_8_2 t ht, d47_10_8_8_3 t ht, d47_10_8_8_4 t ht, d47_10_8_8_5 t ht, d47_10_8_8_6 t ht, d47_10_8_8_7 t ht, d47_10_8_8_8 t ht]

theorem d47_10_8 : ∀ t ∈ gen 45 8 29, CovLS 6 (10 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_8_1 t ht, d47_10_8_2 t ht, d47_10_8_3 t ht, d47_10_8_4 t ht, d47_10_8_5 t ht, d47_10_8_6 t ht, d47_10_8_7 t ht, d47_10_8_8 t ht]

theorem d47_10_9_6 : ∀ t ∈ gen 44 6 22, CovLS 6 (10 :: 9 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 9 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_9_6_1 t ht, d47_10_9_6_2 t ht, d47_10_9_6_3 t ht, d47_10_9_6_4 t ht, d47_10_9_6_5 t ht, d47_10_9_6_6 t ht]

theorem d47_10_9_7 : ∀ t ∈ gen 44 7 21, CovLS 6 (10 :: 9 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 9 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_9_7_1 t ht, d47_10_9_7_2 t ht, d47_10_9_7_3 t ht, d47_10_9_7_4 t ht, d47_10_9_7_5 t ht, d47_10_9_7_6 t ht, d47_10_9_7_7 t ht]

theorem d47_10_9_8 : ∀ t ∈ gen 44 8 20, CovLS 6 (10 :: 9 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 9 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_9_8_1 t ht, d47_10_9_8_2 t ht, d47_10_9_8_3 t ht, d47_10_9_8_4 t ht, d47_10_9_8_5 t ht, d47_10_9_8_6 t ht, d47_10_9_8_7 t ht, d47_10_9_8_8 t ht]

theorem d47_10_9_9 : ∀ t ∈ gen 44 9 19, CovLS 6 (10 :: 9 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 9 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_9_9_1 t ht, d47_10_9_9_2 t ht, d47_10_9_9_3 t ht, d47_10_9_9_4 t ht, d47_10_9_9_5 t ht, d47_10_9_9_6 t ht, d47_10_9_9_7 t ht, d47_10_9_9_8 t ht, d47_10_9_9_9 t ht]

theorem d47_10_9 : ∀ t ∈ gen 45 9 28, CovLS 6 (10 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_9_1 t ht, d47_10_9_2 t ht, d47_10_9_3 t ht, d47_10_9_4 t ht, d47_10_9_5 t ht, d47_10_9_6 t ht, d47_10_9_7 t ht, d47_10_9_8 t ht, d47_10_9_9 t ht]

theorem d47_10_10_7 : ∀ t ∈ gen 44 7 20, CovLS 6 (10 :: 10 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 10 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_10_7_1 t ht, d47_10_10_7_2 t ht, d47_10_10_7_3 t ht, d47_10_10_7_4 t ht, d47_10_10_7_5 t ht, d47_10_10_7_6 t ht, d47_10_10_7_7 t ht]

theorem d47_10_10_8 : ∀ t ∈ gen 44 8 19, CovLS 6 (10 :: 10 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 10 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_10_8_1 t ht, d47_10_10_8_2 t ht, d47_10_10_8_3 t ht, d47_10_10_8_4 t ht, d47_10_10_8_5 t ht, d47_10_10_8_6 t ht, d47_10_10_8_7 t ht, d47_10_10_8_8 t ht]

theorem d47_10_10 : ∀ t ∈ gen 45 10 27, CovLS 6 (10 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_10_1 t ht, d47_10_10_2 t ht, d47_10_10_3 t ht, d47_10_10_4 t ht, d47_10_10_5 t ht, d47_10_10_6 t ht, d47_10_10_7 t ht, d47_10_10_8 t ht, d47_10_10_9 t ht, d47_10_10_10 t ht]

theorem d47_10 : ∀ t ∈ gen 46 10 37, CovLS 6 (10 :: t) :=
  gen_split (P := fun t => CovLS 6 (10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_10_1 t ht, d47_10_2 t ht, d47_10_3 t ht, d47_10_4 t ht, d47_10_5 t ht, d47_10_6 t ht, d47_10_7 t ht, d47_10_8 t ht, d47_10_9 t ht, d47_10_10 t ht]

theorem d47_11_4 : ∀ t ∈ gen 45 4 32, CovLS 6 (11 :: 4 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_4_1 t ht, d47_11_4_2 t ht, d47_11_4_3 t ht, d47_11_4_4 t ht]

theorem d47_11_5_5 : ∀ t ∈ gen 44 5 26, CovLS 6 (11 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_5_5_1 t ht, d47_11_5_5_2 t ht, d47_11_5_5_3 t ht, d47_11_5_5_4 t ht, d47_11_5_5_5 t ht]

theorem d47_11_5 : ∀ t ∈ gen 45 5 31, CovLS 6 (11 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_5_1 t ht, d47_11_5_2 t ht, d47_11_5_3 t ht, d47_11_5_4 t ht, d47_11_5_5 t ht]

theorem d47_11_6_5 : ∀ t ∈ gen 44 5 25, CovLS 6 (11 :: 6 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_6_5_1 t ht, d47_11_6_5_2 t ht, d47_11_6_5_3 t ht, d47_11_6_5_4 t ht, d47_11_6_5_5 t ht]

theorem d47_11_6_6 : ∀ t ∈ gen 44 6 24, CovLS 6 (11 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_6_6_1 t ht, d47_11_6_6_2 t ht, d47_11_6_6_3 t ht, d47_11_6_6_4 t ht, d47_11_6_6_5 t ht, d47_11_6_6_6 t ht]

theorem d47_11_6 : ∀ t ∈ gen 45 6 30, CovLS 6 (11 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_6_1 t ht, d47_11_6_2 t ht, d47_11_6_3 t ht, d47_11_6_4 t ht, d47_11_6_5 t ht, d47_11_6_6 t ht]

theorem d47_11_7_6 : ∀ t ∈ gen 44 6 23, CovLS 6 (11 :: 7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_7_6_1 t ht, d47_11_7_6_2 t ht, d47_11_7_6_3 t ht, d47_11_7_6_4 t ht, d47_11_7_6_5 t ht, d47_11_7_6_6 t ht]

theorem d47_11_7_7 : ∀ t ∈ gen 44 7 22, CovLS 6 (11 :: 7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_7_7_1 t ht, d47_11_7_7_2 t ht, d47_11_7_7_3 t ht, d47_11_7_7_4 t ht, d47_11_7_7_5 t ht, d47_11_7_7_6 t ht, d47_11_7_7_7 t ht]

theorem d47_11_7 : ∀ t ∈ gen 45 7 29, CovLS 6 (11 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_7_1 t ht, d47_11_7_2 t ht, d47_11_7_3 t ht, d47_11_7_4 t ht, d47_11_7_5 t ht, d47_11_7_6 t ht, d47_11_7_7 t ht]

theorem d47_11_8_6 : ∀ t ∈ gen 44 6 22, CovLS 6 (11 :: 8 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 8 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_8_6_1 t ht, d47_11_8_6_2 t ht, d47_11_8_6_3 t ht, d47_11_8_6_4 t ht, d47_11_8_6_5 t ht, d47_11_8_6_6 t ht]

theorem d47_11_8_7 : ∀ t ∈ gen 44 7 21, CovLS 6 (11 :: 8 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_8_7_1 t ht, d47_11_8_7_2 t ht, d47_11_8_7_3 t ht, d47_11_8_7_4 t ht, d47_11_8_7_5 t ht, d47_11_8_7_6 t ht, d47_11_8_7_7 t ht]

theorem d47_11_8_8 : ∀ t ∈ gen 44 8 20, CovLS 6 (11 :: 8 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_8_8_1 t ht, d47_11_8_8_2 t ht, d47_11_8_8_3 t ht, d47_11_8_8_4 t ht, d47_11_8_8_5 t ht, d47_11_8_8_6 t ht, d47_11_8_8_7 t ht, d47_11_8_8_8 t ht]

theorem d47_11_8 : ∀ t ∈ gen 45 8 28, CovLS 6 (11 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_8_1 t ht, d47_11_8_2 t ht, d47_11_8_3 t ht, d47_11_8_4 t ht, d47_11_8_5 t ht, d47_11_8_6 t ht, d47_11_8_7 t ht, d47_11_8_8 t ht]

theorem d47_11_9_7 : ∀ t ∈ gen 44 7 20, CovLS 6 (11 :: 9 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 9 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_9_7_1 t ht, d47_11_9_7_2 t ht, d47_11_9_7_3 t ht, d47_11_9_7_4 t ht, d47_11_9_7_5 t ht, d47_11_9_7_6 t ht, d47_11_9_7_7 t ht]

theorem d47_11_9_8 : ∀ t ∈ gen 44 8 19, CovLS 6 (11 :: 9 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 9 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_9_8_1 t ht, d47_11_9_8_2 t ht, d47_11_9_8_3 t ht, d47_11_9_8_4 t ht, d47_11_9_8_5 t ht, d47_11_9_8_6 t ht, d47_11_9_8_7 t ht, d47_11_9_8_8 t ht]

theorem d47_11_9 : ∀ t ∈ gen 45 9 27, CovLS 6 (11 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_9_1 t ht, d47_11_9_2 t ht, d47_11_9_3 t ht, d47_11_9_4 t ht, d47_11_9_5 t ht, d47_11_9_6 t ht, d47_11_9_7 t ht, d47_11_9_8 t ht, d47_11_9_9 t ht]

theorem d47_11_10 : ∀ t ∈ gen 45 10 26, CovLS 6 (11 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_10_1 t ht, d47_11_10_2 t ht, d47_11_10_3 t ht, d47_11_10_4 t ht, d47_11_10_5 t ht, d47_11_10_6 t ht, d47_11_10_7 t ht, d47_11_10_8 t ht, d47_11_10_9 t ht, d47_11_10_10 t ht]

theorem d47_11_11 : ∀ t ∈ gen 45 11 25, CovLS 6 (11 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_11_1 t ht, d47_11_11_2 t ht, d47_11_11_3 t ht, d47_11_11_4 t ht, d47_11_11_5 t ht, d47_11_11_6 t ht, d47_11_11_7 t ht, d47_11_11_8 t ht, d47_11_11_9 t ht, d47_11_11_10 t ht, d47_11_11_11 t ht]

theorem d47_11 : ∀ t ∈ gen 46 11 36, CovLS 6 (11 :: t) :=
  gen_split (P := fun t => CovLS 6 (11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_11_1 t ht, d47_11_2 t ht, d47_11_3 t ht, d47_11_4 t ht, d47_11_5 t ht, d47_11_6 t ht, d47_11_7 t ht, d47_11_8 t ht, d47_11_9 t ht, d47_11_10 t ht, d47_11_11 t ht]

theorem d47_12_5_5 : ∀ t ∈ gen 44 5 25, CovLS 6 (12 :: 5 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_5_5_1 t ht, d47_12_5_5_2 t ht, d47_12_5_5_3 t ht, d47_12_5_5_4 t ht, d47_12_5_5_5 t ht]

theorem d47_12_5 : ∀ t ∈ gen 45 5 30, CovLS 6 (12 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_5_1 t ht, d47_12_5_2 t ht, d47_12_5_3 t ht, d47_12_5_4 t ht, d47_12_5_5 t ht]

theorem d47_12_6_6 : ∀ t ∈ gen 44 6 23, CovLS 6 (12 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_6_6_1 t ht, d47_12_6_6_2 t ht, d47_12_6_6_3 t ht, d47_12_6_6_4 t ht, d47_12_6_6_5 t ht, d47_12_6_6_6 t ht]

theorem d47_12_6 : ∀ t ∈ gen 45 6 29, CovLS 6 (12 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_6_1 t ht, d47_12_6_2 t ht, d47_12_6_3 t ht, d47_12_6_4 t ht, d47_12_6_5 t ht, d47_12_6_6 t ht]

theorem d47_12_7_6 : ∀ t ∈ gen 44 6 22, CovLS 6 (12 :: 7 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_7_6_1 t ht, d47_12_7_6_2 t ht, d47_12_7_6_3 t ht, d47_12_7_6_4 t ht, d47_12_7_6_5 t ht, d47_12_7_6_6 t ht]

theorem d47_12_7_7 : ∀ t ∈ gen 44 7 21, CovLS 6 (12 :: 7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_7_7_1 t ht, d47_12_7_7_2 t ht, d47_12_7_7_3 t ht, d47_12_7_7_4 t ht, d47_12_7_7_5 t ht, d47_12_7_7_6 t ht, d47_12_7_7_7 t ht]

theorem d47_12_7 : ∀ t ∈ gen 45 7 28, CovLS 6 (12 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_7_1 t ht, d47_12_7_2 t ht, d47_12_7_3 t ht, d47_12_7_4 t ht, d47_12_7_5 t ht, d47_12_7_6 t ht, d47_12_7_7 t ht]

theorem d47_12_8_7 : ∀ t ∈ gen 44 7 20, CovLS 6 (12 :: 8 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_8_7_1 t ht, d47_12_8_7_2 t ht, d47_12_8_7_3 t ht, d47_12_8_7_4 t ht, d47_12_8_7_5 t ht, d47_12_8_7_6 t ht, d47_12_8_7_7 t ht]

theorem d47_12_8_8 : ∀ t ∈ gen 44 8 19, CovLS 6 (12 :: 8 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_8_8_1 t ht, d47_12_8_8_2 t ht, d47_12_8_8_3 t ht, d47_12_8_8_4 t ht, d47_12_8_8_5 t ht, d47_12_8_8_6 t ht, d47_12_8_8_7 t ht, d47_12_8_8_8 t ht]

theorem d47_12_8 : ∀ t ∈ gen 45 8 27, CovLS 6 (12 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_8_1 t ht, d47_12_8_2 t ht, d47_12_8_3 t ht, d47_12_8_4 t ht, d47_12_8_5 t ht, d47_12_8_6 t ht, d47_12_8_7 t ht, d47_12_8_8 t ht]

theorem d47_12_9 : ∀ t ∈ gen 45 9 26, CovLS 6 (12 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_9_1 t ht, d47_12_9_2 t ht, d47_12_9_3 t ht, d47_12_9_4 t ht, d47_12_9_5 t ht, d47_12_9_6 t ht, d47_12_9_7 t ht, d47_12_9_8 t ht, d47_12_9_9 t ht]

theorem d47_12_10 : ∀ t ∈ gen 45 10 25, CovLS 6 (12 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_10_1 t ht, d47_12_10_2 t ht, d47_12_10_3 t ht, d47_12_10_4 t ht, d47_12_10_5 t ht, d47_12_10_6 t ht, d47_12_10_7 t ht, d47_12_10_8 t ht, d47_12_10_9 t ht, d47_12_10_10 t ht]

theorem d47_12_11 : ∀ t ∈ gen 45 11 24, CovLS 6 (12 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_11_1 t ht, d47_12_11_2 t ht, d47_12_11_3 t ht, d47_12_11_4 t ht, d47_12_11_5 t ht, d47_12_11_6 t ht, d47_12_11_7 t ht, d47_12_11_8 t ht, d47_12_11_9 t ht, d47_12_11_10 t ht, d47_12_11_11 t ht]

theorem d47_12_12 : ∀ t ∈ gen 45 12 23, CovLS 6 (12 :: 12 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: 12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_12_1 t ht, d47_12_12_2 t ht, d47_12_12_3 t ht, d47_12_12_4 t ht, d47_12_12_5 t ht, d47_12_12_6 t ht, d47_12_12_7 t ht, d47_12_12_8 t ht, d47_12_12_9 t ht, d47_12_12_10 t ht, d47_12_12_11 t ht, d47_12_12_12 t ht]

theorem d47_12 : ∀ t ∈ gen 46 12 35, CovLS 6 (12 :: t) :=
  gen_split (P := fun t => CovLS 6 (12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_12_1 t ht, d47_12_2 t ht, d47_12_3 t ht, d47_12_4 t ht, d47_12_5 t ht, d47_12_6 t ht, d47_12_7 t ht, d47_12_8 t ht, d47_12_9 t ht, d47_12_10 t ht, d47_12_11 t ht, d47_12_12 t ht]

theorem d47_13_5 : ∀ t ∈ gen 45 5 29, CovLS 6 (13 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_5_1 t ht, d47_13_5_2 t ht, d47_13_5_3 t ht, d47_13_5_4 t ht, d47_13_5_5 t ht]

theorem d47_13_6_6 : ∀ t ∈ gen 44 6 22, CovLS 6 (13 :: 6 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_6_6_1 t ht, d47_13_6_6_2 t ht, d47_13_6_6_3 t ht, d47_13_6_6_4 t ht, d47_13_6_6_5 t ht, d47_13_6_6_6 t ht]

theorem d47_13_6 : ∀ t ∈ gen 45 6 28, CovLS 6 (13 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_6_1 t ht, d47_13_6_2 t ht, d47_13_6_3 t ht, d47_13_6_4 t ht, d47_13_6_5 t ht, d47_13_6_6 t ht]

theorem d47_13_7_7 : ∀ t ∈ gen 44 7 20, CovLS 6 (13 :: 7 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_7_7_1 t ht, d47_13_7_7_2 t ht, d47_13_7_7_3 t ht, d47_13_7_7_4 t ht, d47_13_7_7_5 t ht, d47_13_7_7_6 t ht, d47_13_7_7_7 t ht]

theorem d47_13_7 : ∀ t ∈ gen 45 7 27, CovLS 6 (13 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_7_1 t ht, d47_13_7_2 t ht, d47_13_7_3 t ht, d47_13_7_4 t ht, d47_13_7_5 t ht, d47_13_7_6 t ht, d47_13_7_7 t ht]

theorem d47_13_8 : ∀ t ∈ gen 45 8 26, CovLS 6 (13 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_8_1 t ht, d47_13_8_2 t ht, d47_13_8_3 t ht, d47_13_8_4 t ht, d47_13_8_5 t ht, d47_13_8_6 t ht, d47_13_8_7 t ht, d47_13_8_8 t ht]

theorem d47_13_9 : ∀ t ∈ gen 45 9 25, CovLS 6 (13 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_9_1 t ht, d47_13_9_2 t ht, d47_13_9_3 t ht, d47_13_9_4 t ht, d47_13_9_5 t ht, d47_13_9_6 t ht, d47_13_9_7 t ht, d47_13_9_8 t ht, d47_13_9_9 t ht]

theorem d47_13_10 : ∀ t ∈ gen 45 10 24, CovLS 6 (13 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_10_1 t ht, d47_13_10_2 t ht, d47_13_10_3 t ht, d47_13_10_4 t ht, d47_13_10_5 t ht, d47_13_10_6 t ht, d47_13_10_7 t ht, d47_13_10_8 t ht, d47_13_10_9 t ht, d47_13_10_10 t ht]

theorem d47_13_11 : ∀ t ∈ gen 45 11 23, CovLS 6 (13 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_11_1 t ht, d47_13_11_2 t ht, d47_13_11_3 t ht, d47_13_11_4 t ht, d47_13_11_5 t ht, d47_13_11_6 t ht, d47_13_11_7 t ht, d47_13_11_8 t ht, d47_13_11_9 t ht, d47_13_11_10 t ht, d47_13_11_11 t ht]

theorem d47_13_12 : ∀ t ∈ gen 45 12 22, CovLS 6 (13 :: 12 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_12_1 t ht, d47_13_12_2 t ht, d47_13_12_3 t ht, d47_13_12_4 t ht, d47_13_12_5 t ht, d47_13_12_6 t ht, d47_13_12_7 t ht, d47_13_12_8 t ht, d47_13_12_9 t ht, d47_13_12_10 t ht, d47_13_12_11 t ht, d47_13_12_12 t ht]

theorem d47_13_13 : ∀ t ∈ gen 45 13 21, CovLS 6 (13 :: 13 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: 13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_13_1 t ht, d47_13_13_2 t ht, d47_13_13_3 t ht, d47_13_13_4 t ht, d47_13_13_5 t ht, d47_13_13_6 t ht, d47_13_13_7 t ht, d47_13_13_8 t ht, d47_13_13_9 t ht, d47_13_13_10 t ht, d47_13_13_11 t ht, d47_13_13_12 t ht, d47_13_13_13 t ht]

theorem d47_13 : ∀ t ∈ gen 46 13 34, CovLS 6 (13 :: t) :=
  gen_split (P := fun t => CovLS 6 (13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_13_1 t ht, d47_13_2 t ht, d47_13_3 t ht, d47_13_4 t ht, d47_13_5 t ht, d47_13_6 t ht, d47_13_7 t ht, d47_13_8 t ht, d47_13_9 t ht, d47_13_10 t ht, d47_13_11 t ht, d47_13_12 t ht, d47_13_13 t ht]

theorem d47_14_5 : ∀ t ∈ gen 45 5 28, CovLS 6 (14 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_5_1 t ht, d47_14_5_2 t ht, d47_14_5_3 t ht, d47_14_5_4 t ht, d47_14_5_5 t ht]

theorem d47_14_6 : ∀ t ∈ gen 45 6 27, CovLS 6 (14 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_6_1 t ht, d47_14_6_2 t ht, d47_14_6_3 t ht, d47_14_6_4 t ht, d47_14_6_5 t ht, d47_14_6_6 t ht]

theorem d47_14_7 : ∀ t ∈ gen 45 7 26, CovLS 6 (14 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_7_1 t ht, d47_14_7_2 t ht, d47_14_7_3 t ht, d47_14_7_4 t ht, d47_14_7_5 t ht, d47_14_7_6 t ht, d47_14_7_7 t ht]

theorem d47_14_8 : ∀ t ∈ gen 45 8 25, CovLS 6 (14 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_8_1 t ht, d47_14_8_2 t ht, d47_14_8_3 t ht, d47_14_8_4 t ht, d47_14_8_5 t ht, d47_14_8_6 t ht, d47_14_8_7 t ht, d47_14_8_8 t ht]

theorem d47_14_9 : ∀ t ∈ gen 45 9 24, CovLS 6 (14 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_9_1 t ht, d47_14_9_2 t ht, d47_14_9_3 t ht, d47_14_9_4 t ht, d47_14_9_5 t ht, d47_14_9_6 t ht, d47_14_9_7 t ht, d47_14_9_8 t ht, d47_14_9_9 t ht]

theorem d47_14_10 : ∀ t ∈ gen 45 10 23, CovLS 6 (14 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_10_1 t ht, d47_14_10_2 t ht, d47_14_10_3 t ht, d47_14_10_4 t ht, d47_14_10_5 t ht, d47_14_10_6 t ht, d47_14_10_7 t ht, d47_14_10_8 t ht, d47_14_10_9 t ht, d47_14_10_10 t ht]

theorem d47_14_11 : ∀ t ∈ gen 45 11 22, CovLS 6 (14 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_11_1 t ht, d47_14_11_2 t ht, d47_14_11_3 t ht, d47_14_11_4 t ht, d47_14_11_5 t ht, d47_14_11_6 t ht, d47_14_11_7 t ht, d47_14_11_8 t ht, d47_14_11_9 t ht, d47_14_11_10 t ht, d47_14_11_11 t ht]

theorem d47_14_12 : ∀ t ∈ gen 45 12 21, CovLS 6 (14 :: 12 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_12_1 t ht, d47_14_12_2 t ht, d47_14_12_3 t ht, d47_14_12_4 t ht, d47_14_12_5 t ht, d47_14_12_6 t ht, d47_14_12_7 t ht, d47_14_12_8 t ht, d47_14_12_9 t ht, d47_14_12_10 t ht, d47_14_12_11 t ht, d47_14_12_12 t ht]

theorem d47_14_13 : ∀ t ∈ gen 45 13 20, CovLS 6 (14 :: 13 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_13_1 t ht, d47_14_13_2 t ht, d47_14_13_3 t ht, d47_14_13_4 t ht, d47_14_13_5 t ht, d47_14_13_6 t ht, d47_14_13_7 t ht, d47_14_13_8 t ht, d47_14_13_9 t ht, d47_14_13_10 t ht, d47_14_13_11 t ht, d47_14_13_12 t ht, d47_14_13_13 t ht]

theorem d47_14_14 : ∀ t ∈ gen 45 14 19, CovLS 6 (14 :: 14 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: 14 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 14 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_14_1 t ht, d47_14_14_2 t ht, d47_14_14_3 t ht, d47_14_14_4 t ht, d47_14_14_5 t ht, d47_14_14_6 t ht, d47_14_14_7 t ht, d47_14_14_8 t ht, d47_14_14_9 t ht, d47_14_14_10 t ht, d47_14_14_11 t ht, d47_14_14_12 t ht, d47_14_14_13 t ht, d47_14_14_14 t ht]

theorem d47_14 : ∀ t ∈ gen 46 14 33, CovLS 6 (14 :: t) :=
  gen_split (P := fun t => CovLS 6 (14 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 14 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_14_1 t ht, d47_14_2 t ht, d47_14_3 t ht, d47_14_4 t ht, d47_14_5 t ht, d47_14_6 t ht, d47_14_7 t ht, d47_14_8 t ht, d47_14_9 t ht, d47_14_10 t ht, d47_14_11 t ht, d47_14_12 t ht, d47_14_13 t ht, d47_14_14 t ht]

theorem d47_15_5 : ∀ t ∈ gen 45 5 27, CovLS 6 (15 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_5_1 t ht, d47_15_5_2 t ht, d47_15_5_3 t ht, d47_15_5_4 t ht, d47_15_5_5 t ht]

theorem d47_15_6 : ∀ t ∈ gen 45 6 26, CovLS 6 (15 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_6_1 t ht, d47_15_6_2 t ht, d47_15_6_3 t ht, d47_15_6_4 t ht, d47_15_6_5 t ht, d47_15_6_6 t ht]

theorem d47_15_7 : ∀ t ∈ gen 45 7 25, CovLS 6 (15 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_7_1 t ht, d47_15_7_2 t ht, d47_15_7_3 t ht, d47_15_7_4 t ht, d47_15_7_5 t ht, d47_15_7_6 t ht, d47_15_7_7 t ht]

theorem d47_15_8 : ∀ t ∈ gen 45 8 24, CovLS 6 (15 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_8_1 t ht, d47_15_8_2 t ht, d47_15_8_3 t ht, d47_15_8_4 t ht, d47_15_8_5 t ht, d47_15_8_6 t ht, d47_15_8_7 t ht, d47_15_8_8 t ht]

theorem d47_15_9 : ∀ t ∈ gen 45 9 23, CovLS 6 (15 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_9_1 t ht, d47_15_9_2 t ht, d47_15_9_3 t ht, d47_15_9_4 t ht, d47_15_9_5 t ht, d47_15_9_6 t ht, d47_15_9_7 t ht, d47_15_9_8 t ht, d47_15_9_9 t ht]

theorem d47_15_10 : ∀ t ∈ gen 45 10 22, CovLS 6 (15 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_10_1 t ht, d47_15_10_2 t ht, d47_15_10_3 t ht, d47_15_10_4 t ht, d47_15_10_5 t ht, d47_15_10_6 t ht, d47_15_10_7 t ht, d47_15_10_8 t ht, d47_15_10_9 t ht, d47_15_10_10 t ht]

theorem d47_15_11 : ∀ t ∈ gen 45 11 21, CovLS 6 (15 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_11_1 t ht, d47_15_11_2 t ht, d47_15_11_3 t ht, d47_15_11_4 t ht, d47_15_11_5 t ht, d47_15_11_6 t ht, d47_15_11_7 t ht, d47_15_11_8 t ht, d47_15_11_9 t ht, d47_15_11_10 t ht, d47_15_11_11 t ht]

theorem d47_15_12 : ∀ t ∈ gen 45 12 20, CovLS 6 (15 :: 12 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_12_1 t ht, d47_15_12_2 t ht, d47_15_12_3 t ht, d47_15_12_4 t ht, d47_15_12_5 t ht, d47_15_12_6 t ht, d47_15_12_7 t ht, d47_15_12_8 t ht, d47_15_12_9 t ht, d47_15_12_10 t ht, d47_15_12_11 t ht, d47_15_12_12 t ht]

theorem d47_15_13 : ∀ t ∈ gen 45 13 19, CovLS 6 (15 :: 13 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_13_1 t ht, d47_15_13_2 t ht, d47_15_13_3 t ht, d47_15_13_4 t ht, d47_15_13_5 t ht, d47_15_13_6 t ht, d47_15_13_7 t ht, d47_15_13_8 t ht, d47_15_13_9 t ht, d47_15_13_10 t ht, d47_15_13_11 t ht, d47_15_13_12 t ht, d47_15_13_13 t ht]

theorem d47_15_14 : ∀ t ∈ gen 45 14 18, CovLS 6 (15 :: 14 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: 14 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 14 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_14_1 t ht, d47_15_14_2 t ht, d47_15_14_3 t ht, d47_15_14_4 t ht, d47_15_14_5 t ht, d47_15_14_6 t ht, d47_15_14_7 t ht, d47_15_14_8 t ht, d47_15_14_9 t ht, d47_15_14_10 t ht, d47_15_14_11 t ht, d47_15_14_12 t ht, d47_15_14_13 t ht, d47_15_14_14 t ht]

theorem d47_15 : ∀ t ∈ gen 46 15 32, CovLS 6 (15 :: t) :=
  gen_split (P := fun t => CovLS 6 (15 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 15 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_15_1 t ht, d47_15_2 t ht, d47_15_3 t ht, d47_15_4 t ht, d47_15_5 t ht, d47_15_6 t ht, d47_15_7 t ht, d47_15_8 t ht, d47_15_9 t ht, d47_15_10 t ht, d47_15_11 t ht, d47_15_12 t ht, d47_15_13 t ht, d47_15_14 t ht, d47_15_15 t ht]

theorem d47_16_5 : ∀ t ∈ gen 45 5 26, CovLS 6 (16 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_5_1 t ht, d47_16_5_2 t ht, d47_16_5_3 t ht, d47_16_5_4 t ht, d47_16_5_5 t ht]

theorem d47_16_6 : ∀ t ∈ gen 45 6 25, CovLS 6 (16 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_6_1 t ht, d47_16_6_2 t ht, d47_16_6_3 t ht, d47_16_6_4 t ht, d47_16_6_5 t ht, d47_16_6_6 t ht]

theorem d47_16_7 : ∀ t ∈ gen 45 7 24, CovLS 6 (16 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_7_1 t ht, d47_16_7_2 t ht, d47_16_7_3 t ht, d47_16_7_4 t ht, d47_16_7_5 t ht, d47_16_7_6 t ht, d47_16_7_7 t ht]

theorem d47_16_8 : ∀ t ∈ gen 45 8 23, CovLS 6 (16 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_8_1 t ht, d47_16_8_2 t ht, d47_16_8_3 t ht, d47_16_8_4 t ht, d47_16_8_5 t ht, d47_16_8_6 t ht, d47_16_8_7 t ht, d47_16_8_8 t ht]

theorem d47_16_9 : ∀ t ∈ gen 45 9 22, CovLS 6 (16 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_9_1 t ht, d47_16_9_2 t ht, d47_16_9_3 t ht, d47_16_9_4 t ht, d47_16_9_5 t ht, d47_16_9_6 t ht, d47_16_9_7 t ht, d47_16_9_8 t ht, d47_16_9_9 t ht]

theorem d47_16_10 : ∀ t ∈ gen 45 10 21, CovLS 6 (16 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_10_1 t ht, d47_16_10_2 t ht, d47_16_10_3 t ht, d47_16_10_4 t ht, d47_16_10_5 t ht, d47_16_10_6 t ht, d47_16_10_7 t ht, d47_16_10_8 t ht, d47_16_10_9 t ht, d47_16_10_10 t ht]

theorem d47_16_11 : ∀ t ∈ gen 45 11 20, CovLS 6 (16 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_11_1 t ht, d47_16_11_2 t ht, d47_16_11_3 t ht, d47_16_11_4 t ht, d47_16_11_5 t ht, d47_16_11_6 t ht, d47_16_11_7 t ht, d47_16_11_8 t ht, d47_16_11_9 t ht, d47_16_11_10 t ht, d47_16_11_11 t ht]

theorem d47_16_12 : ∀ t ∈ gen 45 12 19, CovLS 6 (16 :: 12 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_12_1 t ht, d47_16_12_2 t ht, d47_16_12_3 t ht, d47_16_12_4 t ht, d47_16_12_5 t ht, d47_16_12_6 t ht, d47_16_12_7 t ht, d47_16_12_8 t ht, d47_16_12_9 t ht, d47_16_12_10 t ht, d47_16_12_11 t ht, d47_16_12_12 t ht]

theorem d47_16_13 : ∀ t ∈ gen 45 13 18, CovLS 6 (16 :: 13 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: 13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_13_1 t ht, d47_16_13_2 t ht, d47_16_13_3 t ht, d47_16_13_4 t ht, d47_16_13_5 t ht, d47_16_13_6 t ht, d47_16_13_7 t ht, d47_16_13_8 t ht, d47_16_13_9 t ht, d47_16_13_10 t ht, d47_16_13_11 t ht, d47_16_13_12 t ht, d47_16_13_13 t ht]

theorem d47_16 : ∀ t ∈ gen 46 16 31, CovLS 6 (16 :: t) :=
  gen_split (P := fun t => CovLS 6 (16 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 16 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_16_1 t ht, d47_16_2 t ht, d47_16_3 t ht, d47_16_4 t ht, d47_16_5 t ht, d47_16_6 t ht, d47_16_7 t ht, d47_16_8 t ht, d47_16_9 t ht, d47_16_10 t ht, d47_16_11 t ht, d47_16_12 t ht, d47_16_13 t ht, d47_16_14 t ht, d47_16_15 t ht, d47_16_16 t ht]

theorem d47_17_5 : ∀ t ∈ gen 45 5 25, CovLS 6 (17 :: 5 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_5_1 t ht, d47_17_5_2 t ht, d47_17_5_3 t ht, d47_17_5_4 t ht, d47_17_5_5 t ht]

theorem d47_17_6 : ∀ t ∈ gen 45 6 24, CovLS 6 (17 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_6_1 t ht, d47_17_6_2 t ht, d47_17_6_3 t ht, d47_17_6_4 t ht, d47_17_6_5 t ht, d47_17_6_6 t ht]

theorem d47_17_7 : ∀ t ∈ gen 45 7 23, CovLS 6 (17 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_7_1 t ht, d47_17_7_2 t ht, d47_17_7_3 t ht, d47_17_7_4 t ht, d47_17_7_5 t ht, d47_17_7_6 t ht, d47_17_7_7 t ht]

theorem d47_17_8 : ∀ t ∈ gen 45 8 22, CovLS 6 (17 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_8_1 t ht, d47_17_8_2 t ht, d47_17_8_3 t ht, d47_17_8_4 t ht, d47_17_8_5 t ht, d47_17_8_6 t ht, d47_17_8_7 t ht, d47_17_8_8 t ht]

theorem d47_17_9 : ∀ t ∈ gen 45 9 21, CovLS 6 (17 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_9_1 t ht, d47_17_9_2 t ht, d47_17_9_3 t ht, d47_17_9_4 t ht, d47_17_9_5 t ht, d47_17_9_6 t ht, d47_17_9_7 t ht, d47_17_9_8 t ht, d47_17_9_9 t ht]

theorem d47_17_10 : ∀ t ∈ gen 45 10 20, CovLS 6 (17 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_10_1 t ht, d47_17_10_2 t ht, d47_17_10_3 t ht, d47_17_10_4 t ht, d47_17_10_5 t ht, d47_17_10_6 t ht, d47_17_10_7 t ht, d47_17_10_8 t ht, d47_17_10_9 t ht, d47_17_10_10 t ht]

theorem d47_17_11 : ∀ t ∈ gen 45 11 19, CovLS 6 (17 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_11_1 t ht, d47_17_11_2 t ht, d47_17_11_3 t ht, d47_17_11_4 t ht, d47_17_11_5 t ht, d47_17_11_6 t ht, d47_17_11_7 t ht, d47_17_11_8 t ht, d47_17_11_9 t ht, d47_17_11_10 t ht, d47_17_11_11 t ht]

theorem d47_17_12 : ∀ t ∈ gen 45 12 18, CovLS 6 (17 :: 12 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: 12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_12_1 t ht, d47_17_12_2 t ht, d47_17_12_3 t ht, d47_17_12_4 t ht, d47_17_12_5 t ht, d47_17_12_6 t ht, d47_17_12_7 t ht, d47_17_12_8 t ht, d47_17_12_9 t ht, d47_17_12_10 t ht, d47_17_12_11 t ht, d47_17_12_12 t ht]

theorem d47_17 : ∀ t ∈ gen 46 17 30, CovLS 6 (17 :: t) :=
  gen_split (P := fun t => CovLS 6 (17 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 17 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_17_1 t ht, d47_17_2 t ht, d47_17_3 t ht, d47_17_4 t ht, d47_17_5 t ht, d47_17_6 t ht, d47_17_7 t ht, d47_17_8 t ht, d47_17_9 t ht, d47_17_10 t ht, d47_17_11 t ht, d47_17_12 t ht, d47_17_13 t ht, d47_17_14 t ht, d47_17_15 t ht, d47_17_16 t ht, d47_17_17 t ht]

theorem d47_18_6 : ∀ t ∈ gen 45 6 23, CovLS 6 (18 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (18 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_18_6_1 t ht, d47_18_6_2 t ht, d47_18_6_3 t ht, d47_18_6_4 t ht, d47_18_6_5 t ht, d47_18_6_6 t ht]

theorem d47_18_7 : ∀ t ∈ gen 45 7 22, CovLS 6 (18 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (18 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_18_7_1 t ht, d47_18_7_2 t ht, d47_18_7_3 t ht, d47_18_7_4 t ht, d47_18_7_5 t ht, d47_18_7_6 t ht, d47_18_7_7 t ht]

theorem d47_18_8 : ∀ t ∈ gen 45 8 21, CovLS 6 (18 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (18 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_18_8_1 t ht, d47_18_8_2 t ht, d47_18_8_3 t ht, d47_18_8_4 t ht, d47_18_8_5 t ht, d47_18_8_6 t ht, d47_18_8_7 t ht, d47_18_8_8 t ht]

theorem d47_18_9 : ∀ t ∈ gen 45 9 20, CovLS 6 (18 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (18 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_18_9_1 t ht, d47_18_9_2 t ht, d47_18_9_3 t ht, d47_18_9_4 t ht, d47_18_9_5 t ht, d47_18_9_6 t ht, d47_18_9_7 t ht, d47_18_9_8 t ht, d47_18_9_9 t ht]

theorem d47_18_10 : ∀ t ∈ gen 45 10 19, CovLS 6 (18 :: 10 :: t) :=
  gen_split (P := fun t => CovLS 6 (18 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_18_10_1 t ht, d47_18_10_2 t ht, d47_18_10_3 t ht, d47_18_10_4 t ht, d47_18_10_5 t ht, d47_18_10_6 t ht, d47_18_10_7 t ht, d47_18_10_8 t ht, d47_18_10_9 t ht, d47_18_10_10 t ht]

theorem d47_18_11 : ∀ t ∈ gen 45 11 18, CovLS 6 (18 :: 11 :: t) :=
  gen_split (P := fun t => CovLS 6 (18 :: 11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_18_11_1 t ht, d47_18_11_2 t ht, d47_18_11_3 t ht, d47_18_11_4 t ht, d47_18_11_5 t ht, d47_18_11_6 t ht, d47_18_11_7 t ht, d47_18_11_8 t ht, d47_18_11_9 t ht, d47_18_11_10 t ht, d47_18_11_11 t ht]

theorem d47_18 : ∀ t ∈ gen 46 18 29, CovLS 6 (18 :: t) :=
  gen_split (P := fun t => CovLS 6 (18 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 18 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_18_1 t ht, d47_18_2 t ht, d47_18_3 t ht, d47_18_4 t ht, d47_18_5 t ht, d47_18_6 t ht, d47_18_7 t ht, d47_18_8 t ht, d47_18_9 t ht, d47_18_10 t ht, d47_18_11 t ht, d47_18_12 t ht, d47_18_13 t ht, d47_18_14 t ht, d47_18_15 t ht, d47_18_16 t ht, d47_18_17 t ht, d47_18_18 t ht]

theorem d47_19_6 : ∀ t ∈ gen 45 6 22, CovLS 6 (19 :: 6 :: t) :=
  gen_split (P := fun t => CovLS 6 (19 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_19_6_1 t ht, d47_19_6_2 t ht, d47_19_6_3 t ht, d47_19_6_4 t ht, d47_19_6_5 t ht, d47_19_6_6 t ht]

theorem d47_19_7 : ∀ t ∈ gen 45 7 21, CovLS 6 (19 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (19 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_19_7_1 t ht, d47_19_7_2 t ht, d47_19_7_3 t ht, d47_19_7_4 t ht, d47_19_7_5 t ht, d47_19_7_6 t ht, d47_19_7_7 t ht]

theorem d47_19_8 : ∀ t ∈ gen 45 8 20, CovLS 6 (19 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (19 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_19_8_1 t ht, d47_19_8_2 t ht, d47_19_8_3 t ht, d47_19_8_4 t ht, d47_19_8_5 t ht, d47_19_8_6 t ht, d47_19_8_7 t ht, d47_19_8_8 t ht]

theorem d47_19_9 : ∀ t ∈ gen 45 9 19, CovLS 6 (19 :: 9 :: t) :=
  gen_split (P := fun t => CovLS 6 (19 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_19_9_1 t ht, d47_19_9_2 t ht, d47_19_9_3 t ht, d47_19_9_4 t ht, d47_19_9_5 t ht, d47_19_9_6 t ht, d47_19_9_7 t ht, d47_19_9_8 t ht, d47_19_9_9 t ht]

theorem d47_19 : ∀ t ∈ gen 46 19 28, CovLS 6 (19 :: t) :=
  gen_split (P := fun t => CovLS 6 (19 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 19 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_19_1 t ht, d47_19_2 t ht, d47_19_3 t ht, d47_19_4 t ht, d47_19_5 t ht, d47_19_6 t ht, d47_19_7 t ht, d47_19_8 t ht, d47_19_9 t ht, d47_19_10 t ht, d47_19_11 t ht, d47_19_12 t ht, d47_19_13 t ht, d47_19_14 t ht, d47_19_15 t ht, d47_19_16 t ht, d47_19_17 t ht, d47_19_18 t ht, d47_19_19 t ht]

theorem d47_20_7 : ∀ t ∈ gen 45 7 20, CovLS 6 (20 :: 7 :: t) :=
  gen_split (P := fun t => CovLS 6 (20 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_20_7_1 t ht, d47_20_7_2 t ht, d47_20_7_3 t ht, d47_20_7_4 t ht, d47_20_7_5 t ht, d47_20_7_6 t ht, d47_20_7_7 t ht]

theorem d47_20_8 : ∀ t ∈ gen 45 8 19, CovLS 6 (20 :: 8 :: t) :=
  gen_split (P := fun t => CovLS 6 (20 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_20_8_1 t ht, d47_20_8_2 t ht, d47_20_8_3 t ht, d47_20_8_4 t ht, d47_20_8_5 t ht, d47_20_8_6 t ht, d47_20_8_7 t ht, d47_20_8_8 t ht]

theorem d47_20 : ∀ t ∈ gen 46 20 27, CovLS 6 (20 :: t) :=
  gen_split (P := fun t => CovLS 6 (20 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 20 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_20_1 t ht, d47_20_2 t ht, d47_20_3 t ht, d47_20_4 t ht, d47_20_5 t ht, d47_20_6 t ht, d47_20_7 t ht, d47_20_8 t ht, d47_20_9 t ht, d47_20_10 t ht, d47_20_11 t ht, d47_20_12 t ht, d47_20_13 t ht, d47_20_14 t ht, d47_20_15 t ht, d47_20_16 t ht, d47_20_17 t ht, d47_20_18 t ht, d47_20_19 t ht, d47_20_20 t ht]

theorem d47_21 : ∀ t ∈ gen 46 21 26, CovLS 6 (21 :: t) :=
  gen_split (P := fun t => CovLS 6 (21 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 21 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_21_1 t ht, d47_21_2 t ht, d47_21_3 t ht, d47_21_4 t ht, d47_21_5 t ht, d47_21_6 t ht, d47_21_7 t ht, d47_21_8 t ht, d47_21_9 t ht, d47_21_10 t ht, d47_21_11 t ht, d47_21_12 t ht, d47_21_13 t ht, d47_21_14 t ht, d47_21_15 t ht, d47_21_16 t ht, d47_21_17 t ht, d47_21_18 t ht, d47_21_19 t ht, d47_21_20 t ht, d47_21_21 t ht]

theorem d47_22 : ∀ t ∈ gen 46 22 25, CovLS 6 (22 :: t) :=
  gen_split (P := fun t => CovLS 6 (22 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 22 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_22_1 t ht, d47_22_2 t ht, d47_22_3 t ht, d47_22_4 t ht, d47_22_5 t ht, d47_22_6 t ht, d47_22_7 t ht, d47_22_8 t ht, d47_22_9 t ht, d47_22_10 t ht, d47_22_11 t ht, d47_22_12 t ht, d47_22_13 t ht, d47_22_14 t ht, d47_22_15 t ht, d47_22_16 t ht, d47_22_17 t ht, d47_22_18 t ht, d47_22_19 t ht, d47_22_20 t ht, d47_22_21 t ht, d47_22_22 t ht]

theorem d47_23 : ∀ t ∈ gen 46 23 24, CovLS 6 (23 :: t) :=
  gen_split (P := fun t => CovLS 6 (23 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 23 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_23_1 t ht, d47_23_2 t ht, d47_23_3 t ht, d47_23_4 t ht, d47_23_5 t ht, d47_23_6 t ht, d47_23_7 t ht, d47_23_8 t ht, d47_23_9 t ht, d47_23_10 t ht, d47_23_11 t ht, d47_23_12 t ht, d47_23_13 t ht, d47_23_14 t ht, d47_23_15 t ht, d47_23_16 t ht, d47_23_17 t ht, d47_23_18 t ht, d47_23_19 t ht, d47_23_20 t ht, d47_23_21 t ht, d47_23_22 t ht, d47_23_23 t ht]

theorem d47_24 : ∀ t ∈ gen 46 24 23, CovLS 6 (24 :: t) :=
  gen_split (P := fun t => CovLS 6 (24 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 23 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_24_1 t ht, d47_24_2 t ht, d47_24_3 t ht, d47_24_4 t ht, d47_24_5 t ht, d47_24_6 t ht, d47_24_7 t ht, d47_24_8 t ht, d47_24_9 t ht, d47_24_10 t ht, d47_24_11 t ht, d47_24_12 t ht, d47_24_13 t ht, d47_24_14 t ht, d47_24_15 t ht, d47_24_16 t ht, d47_24_17 t ht, d47_24_18 t ht, d47_24_19 t ht, d47_24_20 t ht, d47_24_21 t ht, d47_24_22 t ht, d47_24_23 t ht]

theorem d47_25 : ∀ t ∈ gen 46 25 22, CovLS 6 (25 :: t) :=
  gen_split (P := fun t => CovLS 6 (25 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 22 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_25_1 t ht, d47_25_2 t ht, d47_25_3 t ht, d47_25_4 t ht, d47_25_5 t ht, d47_25_6 t ht, d47_25_7 t ht, d47_25_8 t ht, d47_25_9 t ht, d47_25_10 t ht, d47_25_11 t ht, d47_25_12 t ht, d47_25_13 t ht, d47_25_14 t ht, d47_25_15 t ht, d47_25_16 t ht, d47_25_17 t ht, d47_25_18 t ht, d47_25_19 t ht, d47_25_20 t ht, d47_25_21 t ht, d47_25_22 t ht]

theorem d47_26 : ∀ t ∈ gen 46 26 21, CovLS 6 (26 :: t) :=
  gen_split (P := fun t => CovLS 6 (26 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 21 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_26_1 t ht, d47_26_2 t ht, d47_26_3 t ht, d47_26_4 t ht, d47_26_5 t ht, d47_26_6 t ht, d47_26_7 t ht, d47_26_8 t ht, d47_26_9 t ht, d47_26_10 t ht, d47_26_11 t ht, d47_26_12 t ht, d47_26_13 t ht, d47_26_14 t ht, d47_26_15 t ht, d47_26_16 t ht, d47_26_17 t ht, d47_26_18 t ht, d47_26_19 t ht, d47_26_20 t ht, d47_26_21 t ht]

theorem d47_27 : ∀ t ∈ gen 46 27 20, CovLS 6 (27 :: t) :=
  gen_split (P := fun t => CovLS 6 (27 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 20 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_27_1 t ht, d47_27_2 t ht, d47_27_3 t ht, d47_27_4 t ht, d47_27_5 t ht, d47_27_6 t ht, d47_27_7 t ht, d47_27_8 t ht, d47_27_9 t ht, d47_27_10 t ht, d47_27_11 t ht, d47_27_12 t ht, d47_27_13 t ht, d47_27_14 t ht, d47_27_15 t ht, d47_27_16 t ht, d47_27_17 t ht, d47_27_18 t ht, d47_27_19 t ht, d47_27_20 t ht]

theorem d47_28 : ∀ t ∈ gen 46 28 19, CovLS 6 (28 :: t) :=
  gen_split (P := fun t => CovLS 6 (28 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 19 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_28_1 t ht, d47_28_2 t ht, d47_28_3 t ht, d47_28_4 t ht, d47_28_5 t ht, d47_28_6 t ht, d47_28_7 t ht, d47_28_8 t ht, d47_28_9 t ht, d47_28_10 t ht, d47_28_11 t ht, d47_28_12 t ht, d47_28_13 t ht, d47_28_14 t ht, d47_28_15 t ht, d47_28_16 t ht, d47_28_17 t ht, d47_28_18 t ht, d47_28_19 t ht]

theorem d47_29 : ∀ t ∈ gen 46 29 18, CovLS 6 (29 :: t) :=
  gen_split (P := fun t => CovLS 6 (29 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 18 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_29_1 t ht, d47_29_2 t ht, d47_29_3 t ht, d47_29_4 t ht, d47_29_5 t ht, d47_29_6 t ht, d47_29_7 t ht, d47_29_8 t ht, d47_29_9 t ht, d47_29_10 t ht, d47_29_11 t ht, d47_29_12 t ht, d47_29_13 t ht, d47_29_14 t ht, d47_29_15 t ht, d47_29_16 t ht, d47_29_17 t ht, d47_29_18 t ht]

theorem covS47 : ∀ t ∈ gen 47 47 47, CovLS 6 t :=
  gen_split (P := fun t => CovLS 6 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 47 := by norm_num at hj2; omega
    interval_cases j
    exacts [d47_1 t ht, d47_2 t ht, d47_3 t ht, d47_4 t ht, d47_5 t ht, d47_6 t ht, d47_7 t ht, d47_8 t ht, d47_9 t ht, d47_10 t ht, d47_11 t ht, d47_12 t ht, d47_13 t ht, d47_14 t ht, d47_15 t ht, d47_16 t ht, d47_17 t ht, d47_18 t ht, d47_19 t ht, d47_20 t ht, d47_21 t ht, d47_22 t ht, d47_23 t ht, d47_24 t ht, d47_25 t ht, d47_26 t ht, d47_27 t ht, d47_28 t ht, d47_29 t ht, d47_30 t ht, d47_31 t ht, d47_32 t ht, d47_33 t ht, d47_34 t ht, d47_35 t ht, d47_36 t ht, d47_37 t ht, d47_38 t ht, d47_39 t ht, d47_40 t ht, d47_41 t ht, d47_42 t ht, d47_43 t ht, d47_44 t ht, d47_45 t ht, d47_46 t ht, d47_47 t ht]

/-- **Complete for `n = 7k + 5 ≤ 47`.** The extended rule `casc7S` moves every partition of `n`. -/
theorem casc7S_total (k : ℕ) (hk : k ≤ 6) (p : Nat.Partition (7 * k + 5)) : (casc7S k).dom p := by
  rcases Nat.lt_or_ge k 5 with h5 | h5
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (casc7_total k (by omega) p))))))))))
  · apply dom_of_covLS
    have hm := sortedParts_mem_gen p
    interval_cases k
    · exact covS40 _ hm
    · exact covS47 _ hm

end InertSeven

end OPAC001
