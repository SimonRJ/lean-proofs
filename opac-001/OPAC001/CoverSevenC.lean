/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Coverage for `n = 33`: the chunks put together
-/
import OPAC001.CoverSevenC0
import OPAC001.CoverSevenC1
import OPAC001.CoverSevenC2

namespace OPAC001
namespace InertSeven

theorem c33_5 : ∀ t ∈ gen 32 5 28, CovL 4 (5 :: t) :=
  gen_split (P := fun t => CovL 4 (5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_5_1 t ht, c33_5_2 t ht, c33_5_3 t ht, c33_5_4 t ht, c33_5_5 t ht]

theorem c33_6 : ∀ t ∈ gen 32 6 27, CovL 4 (6 :: t) :=
  gen_split (P := fun t => CovL 4 (6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_6_1 t ht, c33_6_2 t ht, c33_6_3 t ht, c33_6_4 t ht, c33_6_5 t ht, c33_6_6 t ht]

theorem c33_7 : ∀ t ∈ gen 32 7 26, CovL 4 (7 :: t) :=
  gen_split (P := fun t => CovL 4 (7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_7_1 t ht, c33_7_2 t ht, c33_7_3 t ht, c33_7_4 t ht, c33_7_5 t ht, c33_7_6 t ht, c33_7_7 t ht]

theorem c33_8 : ∀ t ∈ gen 32 8 25, CovL 4 (8 :: t) :=
  gen_split (P := fun t => CovL 4 (8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_8_1 t ht, c33_8_2 t ht, c33_8_3 t ht, c33_8_4 t ht, c33_8_5 t ht, c33_8_6 t ht, c33_8_7 t ht, c33_8_8 t ht]

theorem c33_9 : ∀ t ∈ gen 32 9 24, CovL 4 (9 :: t) :=
  gen_split (P := fun t => CovL 4 (9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_9_1 t ht, c33_9_2 t ht, c33_9_3 t ht, c33_9_4 t ht, c33_9_5 t ht, c33_9_6 t ht, c33_9_7 t ht, c33_9_8 t ht, c33_9_9 t ht]

theorem c33_10 : ∀ t ∈ gen 32 10 23, CovL 4 (10 :: t) :=
  gen_split (P := fun t => CovL 4 (10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_10_1 t ht, c33_10_2 t ht, c33_10_3 t ht, c33_10_4 t ht, c33_10_5 t ht, c33_10_6 t ht, c33_10_7 t ht, c33_10_8 t ht, c33_10_9 t ht, c33_10_10 t ht]

theorem c33_11 : ∀ t ∈ gen 32 11 22, CovL 4 (11 :: t) :=
  gen_split (P := fun t => CovL 4 (11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_11_1 t ht, c33_11_2 t ht, c33_11_3 t ht, c33_11_4 t ht, c33_11_5 t ht, c33_11_6 t ht, c33_11_7 t ht, c33_11_8 t ht, c33_11_9 t ht, c33_11_10 t ht, c33_11_11 t ht]

theorem c33_12 : ∀ t ∈ gen 32 12 21, CovL 4 (12 :: t) :=
  gen_split (P := fun t => CovL 4 (12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_12_1 t ht, c33_12_2 t ht, c33_12_3 t ht, c33_12_4 t ht, c33_12_5 t ht, c33_12_6 t ht, c33_12_7 t ht, c33_12_8 t ht, c33_12_9 t ht, c33_12_10 t ht, c33_12_11 t ht, c33_12_12 t ht]

theorem c33_13 : ∀ t ∈ gen 32 13 20, CovL 4 (13 :: t) :=
  gen_split (P := fun t => CovL 4 (13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_13_1 t ht, c33_13_2 t ht, c33_13_3 t ht, c33_13_4 t ht, c33_13_5 t ht, c33_13_6 t ht, c33_13_7 t ht, c33_13_8 t ht, c33_13_9 t ht, c33_13_10 t ht, c33_13_11 t ht, c33_13_12 t ht, c33_13_13 t ht]

theorem c33_14 : ∀ t ∈ gen 32 14 19, CovL 4 (14 :: t) :=
  gen_split (P := fun t => CovL 4 (14 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 14 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_14_1 t ht, c33_14_2 t ht, c33_14_3 t ht, c33_14_4 t ht, c33_14_5 t ht, c33_14_6 t ht, c33_14_7 t ht, c33_14_8 t ht, c33_14_9 t ht, c33_14_10 t ht, c33_14_11 t ht, c33_14_12 t ht, c33_14_13 t ht, c33_14_14 t ht]

theorem c33_15 : ∀ t ∈ gen 32 15 18, CovL 4 (15 :: t) :=
  gen_split (P := fun t => CovL 4 (15 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 15 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_15_1 t ht, c33_15_2 t ht, c33_15_3 t ht, c33_15_4 t ht, c33_15_5 t ht, c33_15_6 t ht, c33_15_7 t ht, c33_15_8 t ht, c33_15_9 t ht, c33_15_10 t ht, c33_15_11 t ht, c33_15_12 t ht, c33_15_13 t ht, c33_15_14 t ht, c33_15_15 t ht]

theorem cov33 : ∀ t ∈ gen 33 33 33, CovL 4 t :=
  gen_split (P := fun t => CovL 4 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 33 := by norm_num at hj2; omega
    interval_cases j
    exacts [c33_1 t ht, c33_2 t ht, c33_3 t ht, c33_4 t ht, c33_5 t ht, c33_6 t ht, c33_7 t ht, c33_8 t ht, c33_9 t ht, c33_10 t ht, c33_11 t ht, c33_12 t ht, c33_13 t ht, c33_14 t ht, c33_15 t ht, c33_16 t ht, c33_17 t ht, c33_18 t ht, c33_19 t ht, c33_20 t ht, c33_21 t ht, c33_22 t ht, c33_23 t ht, c33_24 t ht, c33_25 t ht, c33_26 t ht, c33_27 t ht, c33_28 t ht, c33_29 t ht, c33_30 t ht, c33_31 t ht, c33_32 t ht, c33_33 t ht]

end InertSeven

end OPAC001
