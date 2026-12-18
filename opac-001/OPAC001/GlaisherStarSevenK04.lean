/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 4)
-/
import OPAC001.GlaisherStarSevenK03

namespace OPAC001

theorem stab7_2_12 : STabOK 7 2 12 := by decide +kernel
theorem stab7_2_13 : STabOK 7 2 13 := by decide +kernel
theorem stab7_2_14 : STabOK 7 2 14 := by decide +kernel

end OPAC001
