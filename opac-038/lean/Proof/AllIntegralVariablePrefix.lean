import AllIntegralVariableSeed
import AllFlexCal
import AllIntegralVariableOutlier

/-! A loose exponent window valid at the varying tilt. -/
noncomputable section
namespace OPAC038.Flex.Torus.Iterated.Fitted.Outside.IdealAbel
open OPAC038.Adapt OPAC038.Adapt.Torus.Iterated.Fitted.Outside.IdealAbel
open Tilt Tilt.Sweep
theorem scale_facts (σ : ScaleData) (a : Adapt.Shift.Sample σ) :
    (X σ a)^3 ≤ (Adapt.Shift.Sample.M σ a:ℝ) ∧
    (Adapt.Shift.Sample.M σ a:ℝ) ≤ (X σ a)^10 := by
  let u := Adapt.Shift.Sample.u σ a
  have S := Adapt.Shift.Sample.S σ a
  have ih : 64 ≤ index u := S.big
  obtain ⟨h,y⟩ := Tilt.Flex.Sweep.size_bracket σ S
  unfold X
  rw [← pow_mul,← pow_mul]
  constructor
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : index u * 3 ≤ 8*index u-3)).trans h
  · exact_mod_cast y.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 8*index u+2+index u/100 ≤ index u * 10))

#print axioms scale_facts
end OPAC038.Flex.Torus.Iterated.Fitted.Outside.IdealAbel
