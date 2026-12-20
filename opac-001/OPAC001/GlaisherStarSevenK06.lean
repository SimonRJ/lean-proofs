/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 6)
-/
import OPAC001.GlaisherStarSevenK05

namespace OPAC001

theorem stab7_3_1 : STabOK 7 3 1 := by decide +kernel
theorem stab7_3_2 : STabOK 7 3 2 := by decide +kernel
theorem stab7_3_3 : STabOK 7 3 3 := by decide +kernel

end OPAC001
