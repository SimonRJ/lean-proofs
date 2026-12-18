/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 2)
-/
import OPAC001.GlaisherStarSevenK01

namespace OPAC001

theorem stab7_2_6 : STabOK 7 2 6 := by decide +kernel
theorem stab7_2_7 : STabOK 7 2 7 := by decide +kernel
theorem stab7_2_8 : STabOK 7 2 8 := by decide +kernel

end OPAC001
