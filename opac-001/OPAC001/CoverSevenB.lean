/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Coverage for `n = 5, 12, 19, 26` (kernel checks over all partitions, in chunks)
-/
import OPAC001.CoverSevenA

namespace OPAC001
namespace InertSeven

set_option maxRecDepth 100000 in
theorem cov5 : ∀ l ∈ gen 5 5 5, CovL 0 l := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov12 : ∀ l ∈ gen 12 12 12, CovL 1 l := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov19 : ∀ l ∈ gen 19 19 19, CovL 2 l := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_1 : ∀ t ∈ gen 25 1 25, CovL 3 (1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_2 : ∀ t ∈ gen 25 2 24, CovL 3 (2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_3 : ∀ t ∈ gen 25 3 23, CovL 3 (3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_4 : ∀ t ∈ gen 25 4 22, CovL 3 (4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_5 : ∀ t ∈ gen 25 5 21, CovL 3 (5 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_6 : ∀ t ∈ gen 25 6 20, CovL 3 (6 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_7 : ∀ t ∈ gen 25 7 19, CovL 3 (7 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_8 : ∀ t ∈ gen 25 8 18, CovL 3 (8 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_9 : ∀ t ∈ gen 25 9 17, CovL 3 (9 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_10 : ∀ t ∈ gen 25 10 16, CovL 3 (10 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_11 : ∀ t ∈ gen 25 11 15, CovL 3 (11 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_12 : ∀ t ∈ gen 25 12 14, CovL 3 (12 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_13 : ∀ t ∈ gen 25 13 13, CovL 3 (13 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_14 : ∀ t ∈ gen 25 14 12, CovL 3 (14 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_15 : ∀ t ∈ gen 25 15 11, CovL 3 (15 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_16 : ∀ t ∈ gen 25 16 10, CovL 3 (16 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_17 : ∀ t ∈ gen 25 17 9, CovL 3 (17 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_18 : ∀ t ∈ gen 25 18 8, CovL 3 (18 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_19 : ∀ t ∈ gen 25 19 7, CovL 3 (19 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_20 : ∀ t ∈ gen 25 20 6, CovL 3 (20 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_21 : ∀ t ∈ gen 25 21 5, CovL 3 (21 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_22 : ∀ t ∈ gen 25 22 4, CovL 3 (22 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_23 : ∀ t ∈ gen 25 23 3, CovL 3 (23 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_24 : ∀ t ∈ gen 25 24 2, CovL 3 (24 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_25 : ∀ t ∈ gen 25 25 1, CovL 3 (25 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26_26 : ∀ t ∈ gen 25 26 0, CovL 3 (26 :: t) := by decide +kernel

theorem cov26 : ∀ t ∈ gen 26 26 26, CovL 3 t :=
  gen_split (P := fun t => CovL 3 t) (by norm_num) fun j hj1 hj2 t ht => by
    have hj : j ≤ 26 := by norm_num at hj2; omega
    interval_cases j
    exacts [c26_1 t ht, c26_2 t ht, c26_3 t ht, c26_4 t ht, c26_5 t ht, c26_6 t ht, c26_7 t ht, c26_8 t ht, c26_9 t ht, c26_10 t ht, c26_11 t ht, c26_12 t ht, c26_13 t ht, c26_14 t ht, c26_15 t ht, c26_16 t ht, c26_17 t ht, c26_18 t ht, c26_19 t ht, c26_20 t ht, c26_21 t ht, c26_22 t ht, c26_23 t ht, c26_24 t ht, c26_25 t ht, c26_26 t ht]

end InertSeven

end OPAC001
