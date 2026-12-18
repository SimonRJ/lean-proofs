/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 8)
-/
import OPAC001.GlaisherStarSevenK07

namespace OPAC001

theorem stab7_3_7 : STabOK 7 3 7 := by decide +kernel
theorem stab7_3_8 : STabOK 7 3 8 := by decide +kernel
theorem stab7_3_9 : STabOK 7 3 9 := by decide +kernel

end OPAC001
