/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked string-table keys for `m = 7` (part 0)
-/
import OPAC001.GlaisherStar

namespace OPAC001

theorem stab7_2_0 : STabOK 7 2 0 := by decide +kernel
theorem stab7_2_1 : STabOK 7 2 1 := by decide +kernel
theorem stab7_2_2 : STabOK 7 2 2 := by decide +kernel

end OPAC001
