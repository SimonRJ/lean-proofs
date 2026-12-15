import AllTested
import AllTestsCard
import AllScaleArc
import AllMomentArc
import AllExactScalePaper

/-! The asymptotically sharp lower bound uses a single family at each n.
Fix the required accuracy only after defining the exceptional sets. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

open Arc Chord Comparison

abbrev Family (n : ℕ) := More (Tests n) n

theorem tests_budget :
    ∀ᶠ n in atTop, budget (Index (Family n) n) ≤ (64007 + 4*4200)*log (n:ℝ) := by
  filter_upwards [slack_log (ι:=Family) 4200 tests_card] with n h
  change 2 + (1 + 2*budget (Index (Family n) n)) ≤ _ at h
  have u := slack_nonnegative (Family n) n
  unfold slack at u
  norm_num at h
  linarith only [h,u]

theorem sharp_arc (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f, rejected n f = false →
    ∀ t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3)/2 ≤ t → t ≤ 2*(√(n:ℝ))^(-(1:ℝ)/3) →
    ∀ z : Arc.C, (1-ε)*Kernel.gain z (exp (-t)) * (lengthScale n:ℝ) ≤
      Comparison.chargeSum z (exp (-t)) f (lowEnd n) := by
  obtain ⟨m,h⟩ := exists_nat_gt (max (100:ℝ) (50/ε))
  have hm : 100 ≤ m := by exact_mod_cast (le_max_left _ _).trans h.le
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have e : 50/(m:ℝ) ≤ ε := (div_le_iff₀ mp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans h.le))
  filter_upwards [tests_budget,arc_conditions m (64007+4*4200)] with n hc hc'
  obtain ⟨hl,mh,hk,kn,mk,room,angles⟩ := hc'
  intro f ok t lo hi z
  obtain ⟨p,q,c,d⟩ := angles t lo hi
  have r := (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 16*(m:ℝ)^2)).trans room
  have g := AllMoment.sharp z hl hm mh hk kn mk p q c d r
    (arc_pass (mh.trans (hk.trans kn)) f ok)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left e 1)
    (gain_nonneg z p)) (Nat.cast_nonneg _)).trans g

#print axioms sharp_arc
end OPAC038.Tilt.ExactDegree
