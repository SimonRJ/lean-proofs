/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 7)
-/
import OPAC001.GlaisherStarSevenK06

namespace OPAC001

theorem stab7_3_4 : STabOK 7 3 4 := by decide +kernel
theorem stab7_3_5 : STabOK 7 3 5 := by decide +kernel
theorem stab7_3_6 : STabOK 7 3 6 := by decide +kernel

end OPAC001
