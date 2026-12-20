import AllProfileProduct
import AllProfileRoundedArc
import AllProfileRoundedBand

/-! Both interblock obligations in the original interface. The event
rejected is independent of the nearest-square tie rule and the rank. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.Tilt.ExactDegree
open Sweep Obstruction Arc Chord Rounded

set_option exponentiation.threshold 5000 in
theorem rounded_paid : ∀ᶠ n : ℕ in atTop, ∀ M, Nearest n M →
    ∀ f, Profile n f → rejected n f = false → Sweep.Paid M f ∧ Pairs.ProductBound M f := by
  have room := scale_bounds (ι:=Family) 4200 tests_card
  filter_upwards [facts,log_floor,angle_room,length_room,room,eventually_gt_atTop (0:ℕ)]
    with n a u e l g hn
  intro M near f hf ok
  have h := a M near
  suffices hp : Paid M f from ⟨hp,product_of_paid h hp⟩
  intro r hr rank x t b R z S xl xh lo hi sep cap pr ref band
  have v := window_of_gap h.one xl xh lo hi
  obtain ⟨p,tiny,_⟩ := window_bounds h.one h.large v
  obtain ⟨cut,lw,up,be⟩ := band_cut h.one h.large h.reach v
  have pd : 0 < (M:ℝ)^x := by linarith only [p,hi]
  apply surplus_bound z (by linarith only [p,sep]) (by linarith only [lo,tiny,cap]) cap
  · exact pay_log h v sep hr rank ref z (u M near f ok t v z)
  have sp : 0 < bandIndex t := by
    by_contra! j
    rw [Nat.eq_zero_of_le_zero j,Nat.cast_zero] at lw
    linarith only [lw]
  have le : bandIndex t ≤ lengthScale n := by have := h.order; omega
  have big : 2^20*(2+slack (Family n) n) ≤ (bandIndex t:ℝ) := by
    linarith only [e (Family n) g.2.2.1,h.root,be]
  exact Rounded.extra z h.cal sp cut p up lw ref band pd hi pr
    (angular_clipped (length_positive hn) l (clean f ok).2 (chord_cover n) hf z
      (bandIndex t) sp le big)

#print axioms rounded_paid
end OPAC038.Tilt.ExactDegree

