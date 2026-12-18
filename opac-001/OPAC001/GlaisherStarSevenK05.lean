/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 5)
-/
import OPAC001.GlaisherStarSevenK04

namespace OPAC001

theorem stab7_2_15 : STabOK 7 2 15 := by decide +kernel
theorem stab7_2_16 : STabOK 7 2 16 := by decide +kernel
theorem stab7_3_0 : STabOK 7 3 0 := by decide +kernel

end OPAC001
