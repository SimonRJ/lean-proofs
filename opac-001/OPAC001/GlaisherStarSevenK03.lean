/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 3)
-/
import OPAC001.GlaisherStarSevenK02

namespace OPAC001

theorem stab7_2_9 : STabOK 7 2 9 := by decide +kernel
theorem stab7_2_10 : STabOK 7 2 10 := by decide +kernel
theorem stab7_2_11 : STabOK 7 2 11 := by decide +kernel

end OPAC001
