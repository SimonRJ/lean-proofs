/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Coverage for `n = 33`, part 1 of 3 (kernel checks in chunks)
-/
import OPAC001.CoverSevenA

namespace OPAC001
namespace InertSeven

set_option maxRecDepth 100000 in
theorem c33_1 : ∀ t ∈ gen 32 1 32, CovL 4 (1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_2 : ∀ t ∈ gen 32 2 31, CovL 4 (2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_3 : ∀ t ∈ gen 32 3 30, CovL 4 (3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_4 : ∀ t ∈ gen 32 4 29, CovL 4 (4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_5_1 : ∀ t ∈ gen 31 1 27, CovL 4 (5 :: 1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_5_2 : ∀ t ∈ gen 31 2 26, CovL 4 (5 :: 2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_5_3 : ∀ t ∈ gen 31 3 25, CovL 4 (5 :: 3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_5_4 : ∀ t ∈ gen 31 4 24, CovL 4 (5 :: 4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_5_5 : ∀ t ∈ gen 31 5 23, CovL 4 (5 :: 5 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_6_1 : ∀ t ∈ gen 31 1 26, CovL 4 (6 :: 1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_6_2 : ∀ t ∈ gen 31 2 25, CovL 4 (6 :: 2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_6_3 : ∀ t ∈ gen 31 3 24, CovL 4 (6 :: 3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_6_4 : ∀ t ∈ gen 31 4 23, CovL 4 (6 :: 4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_6_5 : ∀ t ∈ gen 31 5 22, CovL 4 (6 :: 5 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_6_6 : ∀ t ∈ gen 31 6 21, CovL 4 (6 :: 6 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_7_1 : ∀ t ∈ gen 31 1 25, CovL 4 (7 :: 1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_7_2 : ∀ t ∈ gen 31 2 24, CovL 4 (7 :: 2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_7_3 : ∀ t ∈ gen 31 3 23, CovL 4 (7 :: 3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_7_4 : ∀ t ∈ gen 31 4 22, CovL 4 (7 :: 4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_7_5 : ∀ t ∈ gen 31 5 21, CovL 4 (7 :: 5 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_7_6 : ∀ t ∈ gen 31 6 20, CovL 4 (7 :: 6 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_7_7 : ∀ t ∈ gen 31 7 19, CovL 4 (7 :: 7 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_1 : ∀ t ∈ gen 31 1 24, CovL 4 (8 :: 1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_2 : ∀ t ∈ gen 31 2 23, CovL 4 (8 :: 2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_3 : ∀ t ∈ gen 31 3 22, CovL 4 (8 :: 3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_4 : ∀ t ∈ gen 31 4 21, CovL 4 (8 :: 4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_5 : ∀ t ∈ gen 31 5 20, CovL 4 (8 :: 5 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_6 : ∀ t ∈ gen 31 6 19, CovL 4 (8 :: 6 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_7 : ∀ t ∈ gen 31 7 18, CovL 4 (8 :: 7 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_8_8 : ∀ t ∈ gen 31 8 17, CovL 4 (8 :: 8 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_1 : ∀ t ∈ gen 31 1 23, CovL 4 (9 :: 1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_2 : ∀ t ∈ gen 31 2 22, CovL 4 (9 :: 2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_3 : ∀ t ∈ gen 31 3 21, CovL 4 (9 :: 3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_4 : ∀ t ∈ gen 31 4 20, CovL 4 (9 :: 4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_5 : ∀ t ∈ gen 31 5 19, CovL 4 (9 :: 5 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_6 : ∀ t ∈ gen 31 6 18, CovL 4 (9 :: 6 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_7 : ∀ t ∈ gen 31 7 17, CovL 4 (9 :: 7 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_8 : ∀ t ∈ gen 31 8 16, CovL 4 (9 :: 8 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_9_9 : ∀ t ∈ gen 31 9 15, CovL 4 (9 :: 9 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_10_1 : ∀ t ∈ gen 31 1 22, CovL 4 (10 :: 1 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_10_2 : ∀ t ∈ gen 31 2 21, CovL 4 (10 :: 2 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_10_3 : ∀ t ∈ gen 31 3 20, CovL 4 (10 :: 3 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_10_4 : ∀ t ∈ gen 31 4 19, CovL 4 (10 :: 4 :: t) := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33_10_5 : ∀ t ∈ gen 31 5 18, CovL 4 (10 :: 5 :: t) := by decide +kernel

end InertSeven

end OPAC001
