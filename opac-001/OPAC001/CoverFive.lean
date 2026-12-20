/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The `m = 5` rule is complete for `n = 5k + 4 ≤ 39`

See `CoverFiveA` for the method. Finitely many `n` only; OPAC-001 remains open.
-/
import OPAC001.CoverFiveB0
import OPAC001.CoverFiveB1
import OPAC001.CoverFiveB2
import OPAC001.CoverFiveB3
import OPAC001.CoverFiveB4
import OPAC001.CoverFiveB5
import OPAC001.CoverFiveB6
import OPAC001.CoverFiveB7
import OPAC001.CoverFiveB8
import OPAC001.CoverFiveB9
import OPAC001.CoverFiveB10
import OPAC001.CoverFiveB11
import OPAC001.CoverFiveB12
import OPAC001.CoverFiveB13
import OPAC001.CoverFiveB14
import OPAC001.CoverFiveB15
import OPAC001.CoverFiveB16

namespace OPAC001
namespace InertFive

theorem cov19 : ∀ t ∈ gen 19 19 19, CovL5 t :=
  gen_split (P := fun t => CovL5 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 19 := by norm_num at hj2; omega
    interval_cases j
    exacts [c19_1 t ht, c19_2 t ht, c19_3 t ht, c19_4 t ht, c19_5 t ht, c19_6 t ht, c19_7 t ht, c19_8 t ht, c19_9 t ht, c19_10 t ht, c19_11 t ht, c19_12 t ht, c19_13 t ht, c19_14 t ht, c19_15 t ht, c19_16 t ht, c19_17 t ht, c19_18 t ht, c19_19 t ht]

theorem cov24 : ∀ t ∈ gen 24 24 24, CovL5 t :=
  gen_split (P := fun t => CovL5 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 24 := by norm_num at hj2; omega
    interval_cases j
    exacts [c24_1 t ht, c24_2 t ht, c24_3 t ht, c24_4 t ht, c24_5 t ht, c24_6 t ht, c24_7 t ht, c24_8 t ht, c24_9 t ht, c24_10 t ht, c24_11 t ht, c24_12 t ht, c24_13 t ht, c24_14 t ht, c24_15 t ht, c24_16 t ht, c24_17 t ht, c24_18 t ht, c24_19 t ht, c24_20 t ht, c24_21 t ht, c24_22 t ht, c24_23 t ht, c24_24 t ht]

theorem c29_6 : ∀ t ∈ gen 28 6 23, CovL5 (6 :: t) :=
  gen_split (P := fun t => CovL5 (6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c29_6_1 t ht, c29_6_2 t ht, c29_6_3 t ht, c29_6_4 t ht, c29_6_5 t ht, c29_6_6 t ht]

theorem c29_7 : ∀ t ∈ gen 28 7 22, CovL5 (7 :: t) :=
  gen_split (P := fun t => CovL5 (7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c29_7_1 t ht, c29_7_2 t ht, c29_7_3 t ht, c29_7_4 t ht, c29_7_5 t ht, c29_7_6 t ht, c29_7_7 t ht]

theorem c29_8 : ∀ t ∈ gen 28 8 21, CovL5 (8 :: t) :=
  gen_split (P := fun t => CovL5 (8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c29_8_1 t ht, c29_8_2 t ht, c29_8_3 t ht, c29_8_4 t ht, c29_8_5 t ht, c29_8_6 t ht, c29_8_7 t ht, c29_8_8 t ht]

theorem c29_9 : ∀ t ∈ gen 28 9 20, CovL5 (9 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [c29_9_1 t ht, c29_9_2 t ht, c29_9_3 t ht, c29_9_4 t ht, c29_9_5 t ht, c29_9_6 t ht, c29_9_7 t ht, c29_9_8 t ht, c29_9_9 t ht]

theorem c29_10 : ∀ t ∈ gen 28 10 19, CovL5 (10 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [c29_10_1 t ht, c29_10_2 t ht, c29_10_3 t ht, c29_10_4 t ht, c29_10_5 t ht, c29_10_6 t ht, c29_10_7 t ht, c29_10_8 t ht, c29_10_9 t ht, c29_10_10 t ht]

theorem c29_11 : ∀ t ∈ gen 28 11 18, CovL5 (11 :: t) :=
  gen_split (P := fun t => CovL5 (11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [c29_11_1 t ht, c29_11_2 t ht, c29_11_3 t ht, c29_11_4 t ht, c29_11_5 t ht, c29_11_6 t ht, c29_11_7 t ht, c29_11_8 t ht, c29_11_9 t ht, c29_11_10 t ht, c29_11_11 t ht]

theorem cov29 : ∀ t ∈ gen 29 29 29, CovL5 t :=
  gen_split (P := fun t => CovL5 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 29 := by norm_num at hj2; omega
    interval_cases j
    exacts [c29_1 t ht, c29_2 t ht, c29_3 t ht, c29_4 t ht, c29_5 t ht, c29_6 t ht, c29_7 t ht, c29_8 t ht, c29_9 t ht, c29_10 t ht, c29_11 t ht, c29_12 t ht, c29_13 t ht, c29_14 t ht, c29_15 t ht, c29_16 t ht, c29_17 t ht, c29_18 t ht, c29_19 t ht, c29_20 t ht, c29_21 t ht, c29_22 t ht, c29_23 t ht, c29_24 t ht, c29_25 t ht, c29_26 t ht, c29_27 t ht, c29_28 t ht, c29_29 t ht]

theorem c34_5 : ∀ t ∈ gen 33 5 29, CovL5 (5 :: t) :=
  gen_split (P := fun t => CovL5 (5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_5_1 t ht, c34_5_2 t ht, c34_5_3 t ht, c34_5_4 t ht, c34_5_5 t ht]

theorem c34_6_6 : ∀ t ∈ gen 32 6 22, CovL5 (6 :: 6 :: t) :=
  gen_split (P := fun t => CovL5 (6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_6_6_1 t ht, c34_6_6_2 t ht, c34_6_6_3 t ht, c34_6_6_4 t ht, c34_6_6_5 t ht, c34_6_6_6 t ht]

theorem c34_6 : ∀ t ∈ gen 33 6 28, CovL5 (6 :: t) :=
  gen_split (P := fun t => CovL5 (6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_6_1 t ht, c34_6_2 t ht, c34_6_3 t ht, c34_6_4 t ht, c34_6_5 t ht, c34_6_6 t ht]

theorem c34_7_7 : ∀ t ∈ gen 32 7 20, CovL5 (7 :: 7 :: t) :=
  gen_split (P := fun t => CovL5 (7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_7_7_1 t ht, c34_7_7_2 t ht, c34_7_7_3 t ht, c34_7_7_4 t ht, c34_7_7_5 t ht, c34_7_7_6 t ht, c34_7_7_7 t ht]

theorem c34_7 : ∀ t ∈ gen 33 7 27, CovL5 (7 :: t) :=
  gen_split (P := fun t => CovL5 (7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_7_1 t ht, c34_7_2 t ht, c34_7_3 t ht, c34_7_4 t ht, c34_7_5 t ht, c34_7_6 t ht, c34_7_7 t ht]

theorem c34_8 : ∀ t ∈ gen 33 8 26, CovL5 (8 :: t) :=
  gen_split (P := fun t => CovL5 (8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_8_1 t ht, c34_8_2 t ht, c34_8_3 t ht, c34_8_4 t ht, c34_8_5 t ht, c34_8_6 t ht, c34_8_7 t ht, c34_8_8 t ht]

theorem c34_9 : ∀ t ∈ gen 33 9 25, CovL5 (9 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_9_1 t ht, c34_9_2 t ht, c34_9_3 t ht, c34_9_4 t ht, c34_9_5 t ht, c34_9_6 t ht, c34_9_7 t ht, c34_9_8 t ht, c34_9_9 t ht]

theorem c34_10 : ∀ t ∈ gen 33 10 24, CovL5 (10 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_10_1 t ht, c34_10_2 t ht, c34_10_3 t ht, c34_10_4 t ht, c34_10_5 t ht, c34_10_6 t ht, c34_10_7 t ht, c34_10_8 t ht, c34_10_9 t ht, c34_10_10 t ht]

theorem c34_11 : ∀ t ∈ gen 33 11 23, CovL5 (11 :: t) :=
  gen_split (P := fun t => CovL5 (11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_11_1 t ht, c34_11_2 t ht, c34_11_3 t ht, c34_11_4 t ht, c34_11_5 t ht, c34_11_6 t ht, c34_11_7 t ht, c34_11_8 t ht, c34_11_9 t ht, c34_11_10 t ht, c34_11_11 t ht]

theorem c34_12 : ∀ t ∈ gen 33 12 22, CovL5 (12 :: t) :=
  gen_split (P := fun t => CovL5 (12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_12_1 t ht, c34_12_2 t ht, c34_12_3 t ht, c34_12_4 t ht, c34_12_5 t ht, c34_12_6 t ht, c34_12_7 t ht, c34_12_8 t ht, c34_12_9 t ht, c34_12_10 t ht, c34_12_11 t ht, c34_12_12 t ht]

theorem c34_13 : ∀ t ∈ gen 33 13 21, CovL5 (13 :: t) :=
  gen_split (P := fun t => CovL5 (13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_13_1 t ht, c34_13_2 t ht, c34_13_3 t ht, c34_13_4 t ht, c34_13_5 t ht, c34_13_6 t ht, c34_13_7 t ht, c34_13_8 t ht, c34_13_9 t ht, c34_13_10 t ht, c34_13_11 t ht, c34_13_12 t ht, c34_13_13 t ht]

theorem c34_14 : ∀ t ∈ gen 33 14 20, CovL5 (14 :: t) :=
  gen_split (P := fun t => CovL5 (14 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 14 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_14_1 t ht, c34_14_2 t ht, c34_14_3 t ht, c34_14_4 t ht, c34_14_5 t ht, c34_14_6 t ht, c34_14_7 t ht, c34_14_8 t ht, c34_14_9 t ht, c34_14_10 t ht, c34_14_11 t ht, c34_14_12 t ht, c34_14_13 t ht, c34_14_14 t ht]

theorem c34_15 : ∀ t ∈ gen 33 15 19, CovL5 (15 :: t) :=
  gen_split (P := fun t => CovL5 (15 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 15 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_15_1 t ht, c34_15_2 t ht, c34_15_3 t ht, c34_15_4 t ht, c34_15_5 t ht, c34_15_6 t ht, c34_15_7 t ht, c34_15_8 t ht, c34_15_9 t ht, c34_15_10 t ht, c34_15_11 t ht, c34_15_12 t ht, c34_15_13 t ht, c34_15_14 t ht, c34_15_15 t ht]

theorem c34_16 : ∀ t ∈ gen 33 16 18, CovL5 (16 :: t) :=
  gen_split (P := fun t => CovL5 (16 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 16 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_16_1 t ht, c34_16_2 t ht, c34_16_3 t ht, c34_16_4 t ht, c34_16_5 t ht, c34_16_6 t ht, c34_16_7 t ht, c34_16_8 t ht, c34_16_9 t ht, c34_16_10 t ht, c34_16_11 t ht, c34_16_12 t ht, c34_16_13 t ht, c34_16_14 t ht, c34_16_15 t ht, c34_16_16 t ht]

theorem cov34 : ∀ t ∈ gen 34 34 34, CovL5 t :=
  gen_split (P := fun t => CovL5 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 34 := by norm_num at hj2; omega
    interval_cases j
    exacts [c34_1 t ht, c34_2 t ht, c34_3 t ht, c34_4 t ht, c34_5 t ht, c34_6 t ht, c34_7 t ht, c34_8 t ht, c34_9 t ht, c34_10 t ht, c34_11 t ht, c34_12 t ht, c34_13 t ht, c34_14 t ht, c34_15 t ht, c34_16 t ht, c34_17 t ht, c34_18 t ht, c34_19 t ht, c34_20 t ht, c34_21 t ht, c34_22 t ht, c34_23 t ht, c34_24 t ht, c34_25 t ht, c34_26 t ht, c34_27 t ht, c34_28 t ht, c34_29 t ht, c34_30 t ht, c34_31 t ht, c34_32 t ht, c34_33 t ht, c34_34 t ht]

theorem c39_4 : ∀ t ∈ gen 38 4 35, CovL5 (4 :: t) :=
  gen_split (P := fun t => CovL5 (4 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 4 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_4_1 t ht, c39_4_2 t ht, c39_4_3 t ht, c39_4_4 t ht]

theorem c39_5_5 : ∀ t ∈ gen 37 5 29, CovL5 (5 :: 5 :: t) :=
  gen_split (P := fun t => CovL5 (5 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_5_5_1 t ht, c39_5_5_2 t ht, c39_5_5_3 t ht, c39_5_5_4 t ht, c39_5_5_5 t ht]

theorem c39_5 : ∀ t ∈ gen 38 5 34, CovL5 (5 :: t) :=
  gen_split (P := fun t => CovL5 (5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_5_1 t ht, c39_5_2 t ht, c39_5_3 t ht, c39_5_4 t ht, c39_5_5 t ht]

theorem c39_6_5 : ∀ t ∈ gen 37 5 28, CovL5 (6 :: 5 :: t) :=
  gen_split (P := fun t => CovL5 (6 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_6_5_1 t ht, c39_6_5_2 t ht, c39_6_5_3 t ht, c39_6_5_4 t ht, c39_6_5_5 t ht]

theorem c39_6_6 : ∀ t ∈ gen 37 6 27, CovL5 (6 :: 6 :: t) :=
  gen_split (P := fun t => CovL5 (6 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_6_6_1 t ht, c39_6_6_2 t ht, c39_6_6_3 t ht, c39_6_6_4 t ht, c39_6_6_5 t ht, c39_6_6_6 t ht]

theorem c39_6 : ∀ t ∈ gen 38 6 33, CovL5 (6 :: t) :=
  gen_split (P := fun t => CovL5 (6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_6_1 t ht, c39_6_2 t ht, c39_6_3 t ht, c39_6_4 t ht, c39_6_5 t ht, c39_6_6 t ht]

theorem c39_7_5 : ∀ t ∈ gen 37 5 27, CovL5 (7 :: 5 :: t) :=
  gen_split (P := fun t => CovL5 (7 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_7_5_1 t ht, c39_7_5_2 t ht, c39_7_5_3 t ht, c39_7_5_4 t ht, c39_7_5_5 t ht]

theorem c39_7_6 : ∀ t ∈ gen 37 6 26, CovL5 (7 :: 6 :: t) :=
  gen_split (P := fun t => CovL5 (7 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_7_6_1 t ht, c39_7_6_2 t ht, c39_7_6_3 t ht, c39_7_6_4 t ht, c39_7_6_5 t ht, c39_7_6_6 t ht]

theorem c39_7_7 : ∀ t ∈ gen 37 7 25, CovL5 (7 :: 7 :: t) :=
  gen_split (P := fun t => CovL5 (7 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_7_7_1 t ht, c39_7_7_2 t ht, c39_7_7_3 t ht, c39_7_7_4 t ht, c39_7_7_5 t ht, c39_7_7_6 t ht, c39_7_7_7 t ht]

theorem c39_7 : ∀ t ∈ gen 38 7 32, CovL5 (7 :: t) :=
  gen_split (P := fun t => CovL5 (7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_7_1 t ht, c39_7_2 t ht, c39_7_3 t ht, c39_7_4 t ht, c39_7_5 t ht, c39_7_6 t ht, c39_7_7 t ht]

theorem c39_8_5 : ∀ t ∈ gen 37 5 26, CovL5 (8 :: 5 :: t) :=
  gen_split (P := fun t => CovL5 (8 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_8_5_1 t ht, c39_8_5_2 t ht, c39_8_5_3 t ht, c39_8_5_4 t ht, c39_8_5_5 t ht]

theorem c39_8_6 : ∀ t ∈ gen 37 6 25, CovL5 (8 :: 6 :: t) :=
  gen_split (P := fun t => CovL5 (8 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_8_6_1 t ht, c39_8_6_2 t ht, c39_8_6_3 t ht, c39_8_6_4 t ht, c39_8_6_5 t ht, c39_8_6_6 t ht]

theorem c39_8_7 : ∀ t ∈ gen 37 7 24, CovL5 (8 :: 7 :: t) :=
  gen_split (P := fun t => CovL5 (8 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_8_7_1 t ht, c39_8_7_2 t ht, c39_8_7_3 t ht, c39_8_7_4 t ht, c39_8_7_5 t ht, c39_8_7_6 t ht, c39_8_7_7 t ht]

theorem c39_8_8 : ∀ t ∈ gen 37 8 23, CovL5 (8 :: 8 :: t) :=
  gen_split (P := fun t => CovL5 (8 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_8_8_1 t ht, c39_8_8_2 t ht, c39_8_8_3 t ht, c39_8_8_4 t ht, c39_8_8_5 t ht, c39_8_8_6 t ht, c39_8_8_7 t ht, c39_8_8_8 t ht]

theorem c39_8 : ∀ t ∈ gen 38 8 31, CovL5 (8 :: t) :=
  gen_split (P := fun t => CovL5 (8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_8_1 t ht, c39_8_2 t ht, c39_8_3 t ht, c39_8_4 t ht, c39_8_5 t ht, c39_8_6 t ht, c39_8_7 t ht, c39_8_8 t ht]

theorem c39_9_5 : ∀ t ∈ gen 37 5 25, CovL5 (9 :: 5 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: 5 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 5 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_9_5_1 t ht, c39_9_5_2 t ht, c39_9_5_3 t ht, c39_9_5_4 t ht, c39_9_5_5 t ht]

theorem c39_9_6 : ∀ t ∈ gen 37 6 24, CovL5 (9 :: 6 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_9_6_1 t ht, c39_9_6_2 t ht, c39_9_6_3 t ht, c39_9_6_4 t ht, c39_9_6_5 t ht, c39_9_6_6 t ht]

theorem c39_9_7 : ∀ t ∈ gen 37 7 23, CovL5 (9 :: 7 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_9_7_1 t ht, c39_9_7_2 t ht, c39_9_7_3 t ht, c39_9_7_4 t ht, c39_9_7_5 t ht, c39_9_7_6 t ht, c39_9_7_7 t ht]

theorem c39_9_8 : ∀ t ∈ gen 37 8 22, CovL5 (9 :: 8 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_9_8_1 t ht, c39_9_8_2 t ht, c39_9_8_3 t ht, c39_9_8_4 t ht, c39_9_8_5 t ht, c39_9_8_6 t ht, c39_9_8_7 t ht, c39_9_8_8 t ht]

theorem c39_9_9 : ∀ t ∈ gen 37 9 21, CovL5 (9 :: 9 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_9_9_1 t ht, c39_9_9_2 t ht, c39_9_9_3 t ht, c39_9_9_4 t ht, c39_9_9_5 t ht, c39_9_9_6 t ht, c39_9_9_7 t ht, c39_9_9_8 t ht, c39_9_9_9 t ht]

theorem c39_9 : ∀ t ∈ gen 38 9 30, CovL5 (9 :: t) :=
  gen_split (P := fun t => CovL5 (9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_9_1 t ht, c39_9_2 t ht, c39_9_3 t ht, c39_9_4 t ht, c39_9_5 t ht, c39_9_6 t ht, c39_9_7 t ht, c39_9_8 t ht, c39_9_9 t ht]

theorem c39_10_6 : ∀ t ∈ gen 37 6 23, CovL5 (10 :: 6 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_10_6_1 t ht, c39_10_6_2 t ht, c39_10_6_3 t ht, c39_10_6_4 t ht, c39_10_6_5 t ht, c39_10_6_6 t ht]

theorem c39_10_7 : ∀ t ∈ gen 37 7 22, CovL5 (10 :: 7 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_10_7_1 t ht, c39_10_7_2 t ht, c39_10_7_3 t ht, c39_10_7_4 t ht, c39_10_7_5 t ht, c39_10_7_6 t ht, c39_10_7_7 t ht]

theorem c39_10_8 : ∀ t ∈ gen 37 8 21, CovL5 (10 :: 8 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_10_8_1 t ht, c39_10_8_2 t ht, c39_10_8_3 t ht, c39_10_8_4 t ht, c39_10_8_5 t ht, c39_10_8_6 t ht, c39_10_8_7 t ht, c39_10_8_8 t ht]

theorem c39_10_9 : ∀ t ∈ gen 37 9 20, CovL5 (10 :: 9 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_10_9_1 t ht, c39_10_9_2 t ht, c39_10_9_3 t ht, c39_10_9_4 t ht, c39_10_9_5 t ht, c39_10_9_6 t ht, c39_10_9_7 t ht, c39_10_9_8 t ht, c39_10_9_9 t ht]

theorem c39_10_10 : ∀ t ∈ gen 37 10 19, CovL5 (10 :: 10 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: 10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_10_10_1 t ht, c39_10_10_2 t ht, c39_10_10_3 t ht, c39_10_10_4 t ht, c39_10_10_5 t ht, c39_10_10_6 t ht, c39_10_10_7 t ht, c39_10_10_8 t ht, c39_10_10_9 t ht, c39_10_10_10 t ht]

theorem c39_10 : ∀ t ∈ gen 38 10 29, CovL5 (10 :: t) :=
  gen_split (P := fun t => CovL5 (10 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 10 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_10_1 t ht, c39_10_2 t ht, c39_10_3 t ht, c39_10_4 t ht, c39_10_5 t ht, c39_10_6 t ht, c39_10_7 t ht, c39_10_8 t ht, c39_10_9 t ht, c39_10_10 t ht]

theorem c39_11_6 : ∀ t ∈ gen 37 6 22, CovL5 (11 :: 6 :: t) :=
  gen_split (P := fun t => CovL5 (11 :: 6 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 6 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_11_6_1 t ht, c39_11_6_2 t ht, c39_11_6_3 t ht, c39_11_6_4 t ht, c39_11_6_5 t ht, c39_11_6_6 t ht]

theorem c39_11_7 : ∀ t ∈ gen 37 7 21, CovL5 (11 :: 7 :: t) :=
  gen_split (P := fun t => CovL5 (11 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_11_7_1 t ht, c39_11_7_2 t ht, c39_11_7_3 t ht, c39_11_7_4 t ht, c39_11_7_5 t ht, c39_11_7_6 t ht, c39_11_7_7 t ht]

theorem c39_11_8 : ∀ t ∈ gen 37 8 20, CovL5 (11 :: 8 :: t) :=
  gen_split (P := fun t => CovL5 (11 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_11_8_1 t ht, c39_11_8_2 t ht, c39_11_8_3 t ht, c39_11_8_4 t ht, c39_11_8_5 t ht, c39_11_8_6 t ht, c39_11_8_7 t ht, c39_11_8_8 t ht]

theorem c39_11_9 : ∀ t ∈ gen 37 9 19, CovL5 (11 :: 9 :: t) :=
  gen_split (P := fun t => CovL5 (11 :: 9 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 9 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_11_9_1 t ht, c39_11_9_2 t ht, c39_11_9_3 t ht, c39_11_9_4 t ht, c39_11_9_5 t ht, c39_11_9_6 t ht, c39_11_9_7 t ht, c39_11_9_8 t ht, c39_11_9_9 t ht]

theorem c39_11 : ∀ t ∈ gen 38 11 28, CovL5 (11 :: t) :=
  gen_split (P := fun t => CovL5 (11 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 11 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_11_1 t ht, c39_11_2 t ht, c39_11_3 t ht, c39_11_4 t ht, c39_11_5 t ht, c39_11_6 t ht, c39_11_7 t ht, c39_11_8 t ht, c39_11_9 t ht, c39_11_10 t ht, c39_11_11 t ht]

theorem c39_12_7 : ∀ t ∈ gen 37 7 20, CovL5 (12 :: 7 :: t) :=
  gen_split (P := fun t => CovL5 (12 :: 7 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 7 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_12_7_1 t ht, c39_12_7_2 t ht, c39_12_7_3 t ht, c39_12_7_4 t ht, c39_12_7_5 t ht, c39_12_7_6 t ht, c39_12_7_7 t ht]

theorem c39_12_8 : ∀ t ∈ gen 37 8 19, CovL5 (12 :: 8 :: t) :=
  gen_split (P := fun t => CovL5 (12 :: 8 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 8 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_12_8_1 t ht, c39_12_8_2 t ht, c39_12_8_3 t ht, c39_12_8_4 t ht, c39_12_8_5 t ht, c39_12_8_6 t ht, c39_12_8_7 t ht, c39_12_8_8 t ht]

theorem c39_12 : ∀ t ∈ gen 38 12 27, CovL5 (12 :: t) :=
  gen_split (P := fun t => CovL5 (12 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 12 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_12_1 t ht, c39_12_2 t ht, c39_12_3 t ht, c39_12_4 t ht, c39_12_5 t ht, c39_12_6 t ht, c39_12_7 t ht, c39_12_8 t ht, c39_12_9 t ht, c39_12_10 t ht, c39_12_11 t ht, c39_12_12 t ht]

theorem c39_13 : ∀ t ∈ gen 38 13 26, CovL5 (13 :: t) :=
  gen_split (P := fun t => CovL5 (13 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 13 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_13_1 t ht, c39_13_2 t ht, c39_13_3 t ht, c39_13_4 t ht, c39_13_5 t ht, c39_13_6 t ht, c39_13_7 t ht, c39_13_8 t ht, c39_13_9 t ht, c39_13_10 t ht, c39_13_11 t ht, c39_13_12 t ht, c39_13_13 t ht]

theorem c39_14 : ∀ t ∈ gen 38 14 25, CovL5 (14 :: t) :=
  gen_split (P := fun t => CovL5 (14 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 14 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_14_1 t ht, c39_14_2 t ht, c39_14_3 t ht, c39_14_4 t ht, c39_14_5 t ht, c39_14_6 t ht, c39_14_7 t ht, c39_14_8 t ht, c39_14_9 t ht, c39_14_10 t ht, c39_14_11 t ht, c39_14_12 t ht, c39_14_13 t ht, c39_14_14 t ht]

theorem c39_15 : ∀ t ∈ gen 38 15 24, CovL5 (15 :: t) :=
  gen_split (P := fun t => CovL5 (15 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 15 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_15_1 t ht, c39_15_2 t ht, c39_15_3 t ht, c39_15_4 t ht, c39_15_5 t ht, c39_15_6 t ht, c39_15_7 t ht, c39_15_8 t ht, c39_15_9 t ht, c39_15_10 t ht, c39_15_11 t ht, c39_15_12 t ht, c39_15_13 t ht, c39_15_14 t ht, c39_15_15 t ht]

theorem c39_16 : ∀ t ∈ gen 38 16 23, CovL5 (16 :: t) :=
  gen_split (P := fun t => CovL5 (16 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 16 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_16_1 t ht, c39_16_2 t ht, c39_16_3 t ht, c39_16_4 t ht, c39_16_5 t ht, c39_16_6 t ht, c39_16_7 t ht, c39_16_8 t ht, c39_16_9 t ht, c39_16_10 t ht, c39_16_11 t ht, c39_16_12 t ht, c39_16_13 t ht, c39_16_14 t ht, c39_16_15 t ht, c39_16_16 t ht]

theorem c39_17 : ∀ t ∈ gen 38 17 22, CovL5 (17 :: t) :=
  gen_split (P := fun t => CovL5 (17 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 17 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_17_1 t ht, c39_17_2 t ht, c39_17_3 t ht, c39_17_4 t ht, c39_17_5 t ht, c39_17_6 t ht, c39_17_7 t ht, c39_17_8 t ht, c39_17_9 t ht, c39_17_10 t ht, c39_17_11 t ht, c39_17_12 t ht, c39_17_13 t ht, c39_17_14 t ht, c39_17_15 t ht, c39_17_16 t ht, c39_17_17 t ht]

theorem c39_18 : ∀ t ∈ gen 38 18 21, CovL5 (18 :: t) :=
  gen_split (P := fun t => CovL5 (18 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 18 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_18_1 t ht, c39_18_2 t ht, c39_18_3 t ht, c39_18_4 t ht, c39_18_5 t ht, c39_18_6 t ht, c39_18_7 t ht, c39_18_8 t ht, c39_18_9 t ht, c39_18_10 t ht, c39_18_11 t ht, c39_18_12 t ht, c39_18_13 t ht, c39_18_14 t ht, c39_18_15 t ht, c39_18_16 t ht, c39_18_17 t ht, c39_18_18 t ht]

theorem c39_19 : ∀ t ∈ gen 38 19 20, CovL5 (19 :: t) :=
  gen_split (P := fun t => CovL5 (19 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 19 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_19_1 t ht, c39_19_2 t ht, c39_19_3 t ht, c39_19_4 t ht, c39_19_5 t ht, c39_19_6 t ht, c39_19_7 t ht, c39_19_8 t ht, c39_19_9 t ht, c39_19_10 t ht, c39_19_11 t ht, c39_19_12 t ht, c39_19_13 t ht, c39_19_14 t ht, c39_19_15 t ht, c39_19_16 t ht, c39_19_17 t ht, c39_19_18 t ht, c39_19_19 t ht]

theorem c39_20 : ∀ t ∈ gen 38 20 19, CovL5 (20 :: t) :=
  gen_split (P := fun t => CovL5 (20 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 19 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_20_1 t ht, c39_20_2 t ht, c39_20_3 t ht, c39_20_4 t ht, c39_20_5 t ht, c39_20_6 t ht, c39_20_7 t ht, c39_20_8 t ht, c39_20_9 t ht, c39_20_10 t ht, c39_20_11 t ht, c39_20_12 t ht, c39_20_13 t ht, c39_20_14 t ht, c39_20_15 t ht, c39_20_16 t ht, c39_20_17 t ht, c39_20_18 t ht, c39_20_19 t ht]

theorem c39_21 : ∀ t ∈ gen 38 21 18, CovL5 (21 :: t) :=
  gen_split (P := fun t => CovL5 (21 :: t)) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 18 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_21_1 t ht, c39_21_2 t ht, c39_21_3 t ht, c39_21_4 t ht, c39_21_5 t ht, c39_21_6 t ht, c39_21_7 t ht, c39_21_8 t ht, c39_21_9 t ht, c39_21_10 t ht, c39_21_11 t ht, c39_21_12 t ht, c39_21_13 t ht, c39_21_14 t ht, c39_21_15 t ht, c39_21_16 t ht, c39_21_17 t ht, c39_21_18 t ht]

theorem cov39 : ∀ t ∈ gen 39 39 39, CovL5 t :=
  gen_split (P := fun t => CovL5 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 39 := by norm_num at hj2; omega
    interval_cases j
    exacts [c39_1 t ht, c39_2 t ht, c39_3 t ht, c39_4 t ht, c39_5 t ht, c39_6 t ht, c39_7 t ht, c39_8 t ht, c39_9 t ht, c39_10 t ht, c39_11 t ht, c39_12 t ht, c39_13 t ht, c39_14 t ht, c39_15 t ht, c39_16 t ht, c39_17 t ht, c39_18 t ht, c39_19 t ht, c39_20 t ht, c39_21 t ht, c39_22 t ht, c39_23 t ht, c39_24 t ht, c39_25 t ht, c39_26 t ht, c39_27 t ht, c39_28 t ht, c39_29 t ht, c39_30 t ht, c39_31 t ht, c39_32 t ht, c39_33 t ht, c39_34 t ht, c39_35 t ht, c39_36 t ht, c39_37 t ht, c39_38 t ht, c39_39 t ht]

/-- **Complete for `n = 5k + 4 ≤ 39`.** The combined rule `casAll8` moves every partition of `n`. -/
theorem casAll8_total (k : ℕ) (hk : k ≤ 7) (p : Nat.Partition (5 * k + 4)) : (casAll8 k).dom p := by
  apply dom_of_covL5
  have hm := sortedParts_mem_gen p
  interval_cases k
  · exact cov4 _ hm
  · exact cov9 _ hm
  · exact cov14 _ hm
  · exact cov19 _ hm
  · exact cov24 _ hm
  · exact cov29 _ hm
  · exact cov34 _ hm
  · exact cov39 _ hm

end InertFive

end OPAC001
