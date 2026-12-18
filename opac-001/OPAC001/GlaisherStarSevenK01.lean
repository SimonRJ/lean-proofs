/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 1)
-/
import OPAC001.GlaisherStarSevenK00

namespace OPAC001

theorem stab7_2_3 : STabOK 7 2 3 := by decide +kernel
theorem stab7_2_4 : STabOK 7 2 4 := by decide +kernel
theorem stab7_2_5 : STabOK 7 2 5 := by decide +kernel

end OPAC001
