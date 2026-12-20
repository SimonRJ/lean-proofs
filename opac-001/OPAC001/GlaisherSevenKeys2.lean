/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked Glaisher table keys for `m = 7`, `c = 2`
-/
import OPAC001.Glaisher

namespace OPAC001

theorem tabOK7_2_4 : TabOK 7 2 4 := by decide +kernel
theorem tabOK7_2_9 : TabOK 7 2 9 := by decide +kernel
theorem tabOK7_2_10 : TabOK 7 2 10 := by decide +kernel
theorem tabOK7_2_11 : TabOK 7 2 11 := by decide +kernel
theorem tabOK7_2_12 : TabOK 7 2 12 := by decide +kernel
theorem tabOK7_2_13 : TabOK 7 2 13 := by decide +kernel
theorem tabOK7_2_14 : TabOK 7 2 14 := by decide +kernel
theorem tabOK7_2_15 : TabOK 7 2 15 := by decide +kernel
theorem tabOK7_2_16 : TabOK 7 2 16 := by decide +kernel

end OPAC001
