import AllComparison
import AllObstructionWindow

/-! The upper rank cap of the fixed-parameter estimates cannot hold for
a Section 2 row above the indicated threshold. This concerns that
particular sufficient condition for the comparison. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

theorem cap_obstruction {γ : ℝ} {e : ℕ → List ℕ}
    (hg : 0 < γ) (hu : γ < 1) (spec : SectionTwo γ e) (large : 129/200 * alpha < γ) :
    ∀ᶠ n in atTop, ∀ M : ℕ, M*M ≤ n+M → n ≤ M*M+M → 129*M < 200*(rank (e n))^2 := by
  have hr : Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ/alpha)) :=
    AllScale.rank_asymptotic hg hu (spec.mono fun _ h => h.1)
  have q : Tendsto (fun n : ℕ => (129/200:ℝ) / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have h := hr.sub q
  rw [sub_zero] at h
  have a : 129/200 < γ/alpha := (lt_div_iff₀ alpha_pos).mpr large
  filter_upwards [h.eventually (lt_mem_nhds a),eventually_gt_atTop 0] with n b hn
  intro M lo hi
  have m := (Obstruction.nearest_bounds (n:=n) (M:=M) ⟨lo,hi⟩).2
  change 129/200 < (rank (e n):ℝ)^2 / √(n:ℝ) - (129/200) / √(n:ℝ) at b
  rw [← sub_div,lt_div_iff₀ (by positivity)] at b
  exact_mod_cast (show 129*(M:ℝ) < 200*(rank (e n):ℝ)^2 by linarith only [m,b])

theorem nine_tenths_above_cap : 129/200 * alpha < 9/10 := by
  unfold alpha
  linarith only [Enclosure.gamma_bounds.2]

theorem cap_obstruction_nine_tenths {e : ℕ → List ℕ} (spec : SectionTwo (9/10) e) :
    ∀ᶠ n in atTop, ∀ M : ℕ, M*M ≤ n+M → n ≤ M*M+M → 129*M < 200*(rank (e n))^2 :=
  cap_obstruction (by norm_num) (by norm_num) spec nine_tenths_above_cap

#print axioms cap_obstruction
#print axioms nine_tenths_above_cap
#print axioms cap_obstruction_nine_tenths
end OPAC038.Limit
