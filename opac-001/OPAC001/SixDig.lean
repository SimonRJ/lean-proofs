/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Durfee sizes of the `m = 7` table keys

The keys of the first table (`SevenTable`) have Durfee size at most 5, and those of the Durfee-6
table (`SixTable`) have Durfee size 6, so the two tables never claim the same region. Checked
bucket by bucket (every key is the first entry of a pair in its hash bucket).
-/
import OPAC001.SevenCycles
import OPAC001.SixCycles
import OPAC001.FullSeven

namespace OPAC001
namespace InertSeven

theorem look_mem : ∀ (l : List (ℕ × ℕ)) (x y : ℕ), look l x = some y → (x, y) ∈ l
  | [], _, _, h => by simp [look] at h
  | (k, v) :: es, x, y, h => by
    unfold look at h
    split_ifs at h with hx
    · cases h; subst hx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (look_mem es x y h)

theorem bdig0 : ∀ e ∈ pb0, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig1 : ∀ e ∈ pb1, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig2 : ∀ e ∈ pb2, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig3 : ∀ e ∈ pb3, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig4 : ∀ e ∈ pb4, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig5 : ∀ e ∈ pb5, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig6 : ∀ e ∈ pb6, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig7 : ∀ e ∈ pb7, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig8 : ∀ e ∈ pb8, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig9 : ∀ e ∈ pb9, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig10 : ∀ e ∈ pb10, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig11 : ∀ e ∈ pb11, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig12 : ∀ e ∈ pb12, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig13 : ∀ e ∈ pb13, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig14 : ∀ e ∈ pb14, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig15 : ∀ e ∈ pb15, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig16 : ∀ e ∈ pb16, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig17 : ∀ e ∈ pb17, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig18 : ∀ e ∈ pb18, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig19 : ∀ e ∈ pb19, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig20 : ∀ e ∈ pb20, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig21 : ∀ e ∈ pb21, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig22 : ∀ e ∈ pb22, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig23 : ∀ e ∈ pb23, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig24 : ∀ e ∈ pb24, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig25 : ∀ e ∈ pb25, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig26 : ∀ e ∈ pb26, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig27 : ∀ e ∈ pb27, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig28 : ∀ e ∈ pb28, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig29 : ∀ e ∈ pb29, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig30 : ∀ e ∈ pb30, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig31 : ∀ e ∈ pb31, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig32 : ∀ e ∈ pb32, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig33 : ∀ e ∈ pb33, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig34 : ∀ e ∈ pb34, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig35 : ∀ e ∈ pb35, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig36 : ∀ e ∈ pb36, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig37 : ∀ e ∈ pb37, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig38 : ∀ e ∈ pb38, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig39 : ∀ e ∈ pb39, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig40 : ∀ e ∈ pb40, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig41 : ∀ e ∈ pb41, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig42 : ∀ e ∈ pb42, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig43 : ∀ e ∈ pb43, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig44 : ∀ e ∈ pb44, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig45 : ∀ e ∈ pb45, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig46 : ∀ e ∈ pb46, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig47 : ∀ e ∈ pb47, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig48 : ∀ e ∈ pb48, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig49 : ∀ e ∈ pb49, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig50 : ∀ e ∈ pb50, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig51 : ∀ e ∈ pb51, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig52 : ∀ e ∈ pb52, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig53 : ∀ e ∈ pb53, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig54 : ∀ e ∈ pb54, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig55 : ∀ e ∈ pb55, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig56 : ∀ e ∈ pb56, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig57 : ∀ e ∈ pb57, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig58 : ∀ e ∈ pb58, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig59 : ∀ e ∈ pb59, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig60 : ∀ e ∈ pb60, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig61 : ∀ e ∈ pb61, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig62 : ∀ e ∈ pb62, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig63 : ∀ e ∈ pb63, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig64 : ∀ e ∈ pb64, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig65 : ∀ e ∈ pb65, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig66 : ∀ e ∈ pb66, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig67 : ∀ e ∈ pb67, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig68 : ∀ e ∈ pb68, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig69 : ∀ e ∈ pb69, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig70 : ∀ e ∈ pb70, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig71 : ∀ e ∈ pb71, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig72 : ∀ e ∈ pb72, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig73 : ∀ e ∈ pb73, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig74 : ∀ e ∈ pb74, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig75 : ∀ e ∈ pb75, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig76 : ∀ e ∈ pb76, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig77 : ∀ e ∈ pb77, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig78 : ∀ e ∈ pb78, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig79 : ∀ e ∈ pb79, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig80 : ∀ e ∈ pb80, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig81 : ∀ e ∈ pb81, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig82 : ∀ e ∈ pb82, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig83 : ∀ e ∈ pb83, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig84 : ∀ e ∈ pb84, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig85 : ∀ e ∈ pb85, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig86 : ∀ e ∈ pb86, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig87 : ∀ e ∈ pb87, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig88 : ∀ e ∈ pb88, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig89 : ∀ e ∈ pb89, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig90 : ∀ e ∈ pb90, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig91 : ∀ e ∈ pb91, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig92 : ∀ e ∈ pb92, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig93 : ∀ e ∈ pb93, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig94 : ∀ e ∈ pb94, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig95 : ∀ e ∈ pb95, dig e.1 0 ≤ 5 := by decide +kernel
theorem bdig96 : ∀ e ∈ pb96, dig e.1 0 ≤ 5 := by decide +kernel

theorem bucket_dig : ∀ i < 97, ∀ e ∈ pairs.getD i [], dig e.1 0 ≤ 5 := by
  intro i hi
  interval_cases i
  · exact bdig0
  · exact bdig1
  · exact bdig2
  · exact bdig3
  · exact bdig4
  · exact bdig5
  · exact bdig6
  · exact bdig7
  · exact bdig8
  · exact bdig9
  · exact bdig10
  · exact bdig11
  · exact bdig12
  · exact bdig13
  · exact bdig14
  · exact bdig15
  · exact bdig16
  · exact bdig17
  · exact bdig18
  · exact bdig19
  · exact bdig20
  · exact bdig21
  · exact bdig22
  · exact bdig23
  · exact bdig24
  · exact bdig25
  · exact bdig26
  · exact bdig27
  · exact bdig28
  · exact bdig29
  · exact bdig30
  · exact bdig31
  · exact bdig32
  · exact bdig33
  · exact bdig34
  · exact bdig35
  · exact bdig36
  · exact bdig37
  · exact bdig38
  · exact bdig39
  · exact bdig40
  · exact bdig41
  · exact bdig42
  · exact bdig43
  · exact bdig44
  · exact bdig45
  · exact bdig46
  · exact bdig47
  · exact bdig48
  · exact bdig49
  · exact bdig50
  · exact bdig51
  · exact bdig52
  · exact bdig53
  · exact bdig54
  · exact bdig55
  · exact bdig56
  · exact bdig57
  · exact bdig58
  · exact bdig59
  · exact bdig60
  · exact bdig61
  · exact bdig62
  · exact bdig63
  · exact bdig64
  · exact bdig65
  · exact bdig66
  · exact bdig67
  · exact bdig68
  · exact bdig69
  · exact bdig70
  · exact bdig71
  · exact bdig72
  · exact bdig73
  · exact bdig74
  · exact bdig75
  · exact bdig76
  · exact bdig77
  · exact bdig78
  · exact bdig79
  · exact bdig80
  · exact bdig81
  · exact bdig82
  · exact bdig83
  · exact bdig84
  · exact bdig85
  · exact bdig86
  · exact bdig87
  · exact bdig88
  · exact bdig89
  · exact bdig90
  · exact bdig91
  · exact bdig92
  · exact bdig93
  · exact bdig94
  · exact bdig95
  · exact bdig96

theorem keys_dig : ∀ x ∈ keys, dig x 0 ≤ 5 := fun x hx =>
  bucket_dig (x % 97) (Nat.mod_lt _ (by norm_num)) _ (look_mem _ _ _ (look_of_key hx))

namespace Six

theorem bdig0 : ∀ e ∈ pb0, dig e.1 0 = 6 := by decide +kernel
theorem bdig1 : ∀ e ∈ pb1, dig e.1 0 = 6 := by decide +kernel
theorem bdig2 : ∀ e ∈ pb2, dig e.1 0 = 6 := by decide +kernel
theorem bdig3 : ∀ e ∈ pb3, dig e.1 0 = 6 := by decide +kernel
theorem bdig4 : ∀ e ∈ pb4, dig e.1 0 = 6 := by decide +kernel
theorem bdig5 : ∀ e ∈ pb5, dig e.1 0 = 6 := by decide +kernel
theorem bdig6 : ∀ e ∈ pb6, dig e.1 0 = 6 := by decide +kernel
theorem bdig7 : ∀ e ∈ pb7, dig e.1 0 = 6 := by decide +kernel
theorem bdig8 : ∀ e ∈ pb8, dig e.1 0 = 6 := by decide +kernel
theorem bdig9 : ∀ e ∈ pb9, dig e.1 0 = 6 := by decide +kernel
theorem bdig10 : ∀ e ∈ pb10, dig e.1 0 = 6 := by decide +kernel
theorem bdig11 : ∀ e ∈ pb11, dig e.1 0 = 6 := by decide +kernel
theorem bdig12 : ∀ e ∈ pb12, dig e.1 0 = 6 := by decide +kernel
theorem bdig13 : ∀ e ∈ pb13, dig e.1 0 = 6 := by decide +kernel
theorem bdig14 : ∀ e ∈ pb14, dig e.1 0 = 6 := by decide +kernel
theorem bdig15 : ∀ e ∈ pb15, dig e.1 0 = 6 := by decide +kernel
theorem bdig16 : ∀ e ∈ pb16, dig e.1 0 = 6 := by decide +kernel
theorem bdig17 : ∀ e ∈ pb17, dig e.1 0 = 6 := by decide +kernel
theorem bdig18 : ∀ e ∈ pb18, dig e.1 0 = 6 := by decide +kernel
theorem bdig19 : ∀ e ∈ pb19, dig e.1 0 = 6 := by decide +kernel
theorem bdig20 : ∀ e ∈ pb20, dig e.1 0 = 6 := by decide +kernel
theorem bdig21 : ∀ e ∈ pb21, dig e.1 0 = 6 := by decide +kernel
theorem bdig22 : ∀ e ∈ pb22, dig e.1 0 = 6 := by decide +kernel
theorem bdig23 : ∀ e ∈ pb23, dig e.1 0 = 6 := by decide +kernel
theorem bdig24 : ∀ e ∈ pb24, dig e.1 0 = 6 := by decide +kernel
theorem bdig25 : ∀ e ∈ pb25, dig e.1 0 = 6 := by decide +kernel
theorem bdig26 : ∀ e ∈ pb26, dig e.1 0 = 6 := by decide +kernel
theorem bdig27 : ∀ e ∈ pb27, dig e.1 0 = 6 := by decide +kernel
theorem bdig28 : ∀ e ∈ pb28, dig e.1 0 = 6 := by decide +kernel
theorem bdig29 : ∀ e ∈ pb29, dig e.1 0 = 6 := by decide +kernel
theorem bdig30 : ∀ e ∈ pb30, dig e.1 0 = 6 := by decide +kernel
theorem bdig31 : ∀ e ∈ pb31, dig e.1 0 = 6 := by decide +kernel
theorem bdig32 : ∀ e ∈ pb32, dig e.1 0 = 6 := by decide +kernel
theorem bdig33 : ∀ e ∈ pb33, dig e.1 0 = 6 := by decide +kernel
theorem bdig34 : ∀ e ∈ pb34, dig e.1 0 = 6 := by decide +kernel
theorem bdig35 : ∀ e ∈ pb35, dig e.1 0 = 6 := by decide +kernel
theorem bdig36 : ∀ e ∈ pb36, dig e.1 0 = 6 := by decide +kernel
theorem bdig37 : ∀ e ∈ pb37, dig e.1 0 = 6 := by decide +kernel
theorem bdig38 : ∀ e ∈ pb38, dig e.1 0 = 6 := by decide +kernel
theorem bdig39 : ∀ e ∈ pb39, dig e.1 0 = 6 := by decide +kernel
theorem bdig40 : ∀ e ∈ pb40, dig e.1 0 = 6 := by decide +kernel
theorem bdig41 : ∀ e ∈ pb41, dig e.1 0 = 6 := by decide +kernel
theorem bdig42 : ∀ e ∈ pb42, dig e.1 0 = 6 := by decide +kernel
theorem bdig43 : ∀ e ∈ pb43, dig e.1 0 = 6 := by decide +kernel
theorem bdig44 : ∀ e ∈ pb44, dig e.1 0 = 6 := by decide +kernel
theorem bdig45 : ∀ e ∈ pb45, dig e.1 0 = 6 := by decide +kernel
theorem bdig46 : ∀ e ∈ pb46, dig e.1 0 = 6 := by decide +kernel
theorem bdig47 : ∀ e ∈ pb47, dig e.1 0 = 6 := by decide +kernel
theorem bdig48 : ∀ e ∈ pb48, dig e.1 0 = 6 := by decide +kernel
theorem bdig49 : ∀ e ∈ pb49, dig e.1 0 = 6 := by decide +kernel
theorem bdig50 : ∀ e ∈ pb50, dig e.1 0 = 6 := by decide +kernel
theorem bdig51 : ∀ e ∈ pb51, dig e.1 0 = 6 := by decide +kernel
theorem bdig52 : ∀ e ∈ pb52, dig e.1 0 = 6 := by decide +kernel
theorem bdig53 : ∀ e ∈ pb53, dig e.1 0 = 6 := by decide +kernel
theorem bdig54 : ∀ e ∈ pb54, dig e.1 0 = 6 := by decide +kernel
theorem bdig55 : ∀ e ∈ pb55, dig e.1 0 = 6 := by decide +kernel
theorem bdig56 : ∀ e ∈ pb56, dig e.1 0 = 6 := by decide +kernel
theorem bdig57 : ∀ e ∈ pb57, dig e.1 0 = 6 := by decide +kernel
theorem bdig58 : ∀ e ∈ pb58, dig e.1 0 = 6 := by decide +kernel
theorem bdig59 : ∀ e ∈ pb59, dig e.1 0 = 6 := by decide +kernel
theorem bdig60 : ∀ e ∈ pb60, dig e.1 0 = 6 := by decide +kernel
theorem bdig61 : ∀ e ∈ pb61, dig e.1 0 = 6 := by decide +kernel
theorem bdig62 : ∀ e ∈ pb62, dig e.1 0 = 6 := by decide +kernel
theorem bdig63 : ∀ e ∈ pb63, dig e.1 0 = 6 := by decide +kernel
theorem bdig64 : ∀ e ∈ pb64, dig e.1 0 = 6 := by decide +kernel
theorem bdig65 : ∀ e ∈ pb65, dig e.1 0 = 6 := by decide +kernel
theorem bdig66 : ∀ e ∈ pb66, dig e.1 0 = 6 := by decide +kernel
theorem bdig67 : ∀ e ∈ pb67, dig e.1 0 = 6 := by decide +kernel
theorem bdig68 : ∀ e ∈ pb68, dig e.1 0 = 6 := by decide +kernel
theorem bdig69 : ∀ e ∈ pb69, dig e.1 0 = 6 := by decide +kernel
theorem bdig70 : ∀ e ∈ pb70, dig e.1 0 = 6 := by decide +kernel
theorem bdig71 : ∀ e ∈ pb71, dig e.1 0 = 6 := by decide +kernel
theorem bdig72 : ∀ e ∈ pb72, dig e.1 0 = 6 := by decide +kernel
theorem bdig73 : ∀ e ∈ pb73, dig e.1 0 = 6 := by decide +kernel
theorem bdig74 : ∀ e ∈ pb74, dig e.1 0 = 6 := by decide +kernel
theorem bdig75 : ∀ e ∈ pb75, dig e.1 0 = 6 := by decide +kernel
theorem bdig76 : ∀ e ∈ pb76, dig e.1 0 = 6 := by decide +kernel
theorem bdig77 : ∀ e ∈ pb77, dig e.1 0 = 6 := by decide +kernel
theorem bdig78 : ∀ e ∈ pb78, dig e.1 0 = 6 := by decide +kernel
theorem bdig79 : ∀ e ∈ pb79, dig e.1 0 = 6 := by decide +kernel
theorem bdig80 : ∀ e ∈ pb80, dig e.1 0 = 6 := by decide +kernel
theorem bdig81 : ∀ e ∈ pb81, dig e.1 0 = 6 := by decide +kernel
theorem bdig82 : ∀ e ∈ pb82, dig e.1 0 = 6 := by decide +kernel
theorem bdig83 : ∀ e ∈ pb83, dig e.1 0 = 6 := by decide +kernel
theorem bdig84 : ∀ e ∈ pb84, dig e.1 0 = 6 := by decide +kernel
theorem bdig85 : ∀ e ∈ pb85, dig e.1 0 = 6 := by decide +kernel
theorem bdig86 : ∀ e ∈ pb86, dig e.1 0 = 6 := by decide +kernel
theorem bdig87 : ∀ e ∈ pb87, dig e.1 0 = 6 := by decide +kernel
theorem bdig88 : ∀ e ∈ pb88, dig e.1 0 = 6 := by decide +kernel
theorem bdig89 : ∀ e ∈ pb89, dig e.1 0 = 6 := by decide +kernel
theorem bdig90 : ∀ e ∈ pb90, dig e.1 0 = 6 := by decide +kernel
theorem bdig91 : ∀ e ∈ pb91, dig e.1 0 = 6 := by decide +kernel
theorem bdig92 : ∀ e ∈ pb92, dig e.1 0 = 6 := by decide +kernel
theorem bdig93 : ∀ e ∈ pb93, dig e.1 0 = 6 := by decide +kernel
theorem bdig94 : ∀ e ∈ pb94, dig e.1 0 = 6 := by decide +kernel
theorem bdig95 : ∀ e ∈ pb95, dig e.1 0 = 6 := by decide +kernel
theorem bdig96 : ∀ e ∈ pb96, dig e.1 0 = 6 := by decide +kernel

theorem bucket_dig : ∀ i < 97, ∀ e ∈ pairs.getD i [], dig e.1 0 = 6 := by
  intro i hi
  interval_cases i
  · exact bdig0
  · exact bdig1
  · exact bdig2
  · exact bdig3
  · exact bdig4
  · exact bdig5
  · exact bdig6
  · exact bdig7
  · exact bdig8
  · exact bdig9
  · exact bdig10
  · exact bdig11
  · exact bdig12
  · exact bdig13
  · exact bdig14
  · exact bdig15
  · exact bdig16
  · exact bdig17
  · exact bdig18
  · exact bdig19
  · exact bdig20
  · exact bdig21
  · exact bdig22
  · exact bdig23
  · exact bdig24
  · exact bdig25
  · exact bdig26
  · exact bdig27
  · exact bdig28
  · exact bdig29
  · exact bdig30
  · exact bdig31
  · exact bdig32
  · exact bdig33
  · exact bdig34
  · exact bdig35
  · exact bdig36
  · exact bdig37
  · exact bdig38
  · exact bdig39
  · exact bdig40
  · exact bdig41
  · exact bdig42
  · exact bdig43
  · exact bdig44
  · exact bdig45
  · exact bdig46
  · exact bdig47
  · exact bdig48
  · exact bdig49
  · exact bdig50
  · exact bdig51
  · exact bdig52
  · exact bdig53
  · exact bdig54
  · exact bdig55
  · exact bdig56
  · exact bdig57
  · exact bdig58
  · exact bdig59
  · exact bdig60
  · exact bdig61
  · exact bdig62
  · exact bdig63
  · exact bdig64
  · exact bdig65
  · exact bdig66
  · exact bdig67
  · exact bdig68
  · exact bdig69
  · exact bdig70
  · exact bdig71
  · exact bdig72
  · exact bdig73
  · exact bdig74
  · exact bdig75
  · exact bdig76
  · exact bdig77
  · exact bdig78
  · exact bdig79
  · exact bdig80
  · exact bdig81
  · exact bdig82
  · exact bdig83
  · exact bdig84
  · exact bdig85
  · exact bdig86
  · exact bdig87
  · exact bdig88
  · exact bdig89
  · exact bdig90
  · exact bdig91
  · exact bdig92
  · exact bdig93
  · exact bdig94
  · exact bdig95
  · exact bdig96

theorem keys_dig : ∀ x ∈ keys, dig x 0 = 6 := fun x hx =>
  bucket_dig (x % 97) (Nat.mod_lt _ (by norm_num)) _ (look_mem _ _ _ (look_of_key hx))

end Six
end InertSeven
end OPAC001
