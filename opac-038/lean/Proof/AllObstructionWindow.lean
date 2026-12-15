import QuantRateCount

/-!
With the original nearest-square rule, only a limiting fraction
1 − exp(−3α/5) of classes can meet the fixed-point window.
The estimates here make no assumptions about the remaining tests.
-/
noncomputable section
open Filter Topology Real
namespace OPAC038.Obstruction
open Limit Singletons Reduction SignCharacter

def Nearest (n M : ℕ) : Prop := M*M ≤ n+M ∧ n ≤ M*M+M

theorem nearest_bounds {n M : ℕ} (h : Nearest n M) :
    √(n:ℝ) - 1 ≤ M ∧ (M:ℝ) ≤ √(n:ℝ) + 1 := by
  have lo : (M:ℝ)*M ≤ (n:ℝ)+M := by exact_mod_cast h.1
  have hi : (n:ℝ) ≤ (M:ℝ)*M+M := by exact_mod_cast h.2
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  constructor
  · rw [sub_le_iff_le_add]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  · by_cases m : (M:ℝ) ≤ 1
    · linarith only [m,Real.sqrt_nonneg (n:ℝ)]
    · rw [← sub_le_iff_le_add]
      apply (Real.le_sqrt (by linarith : (0:ℝ) ≤ M-1) (by positivity)).mpr
      nlinarith

theorem cut_bounds {n M : ℕ} (h : Nearest n M) :
    (3/5:ℝ)*√(n:ℝ) - 2 ≤ cut M ∧ (cut M:ℝ) ≤ (3/5:ℝ)*√(n:ℝ) + 2 := by
  obtain ⟨lo,hi⟩ := nearest_bounds h
  have l : (3:ℝ)*M ≤ 5*(cut M:ℝ)+4 := by
    exact_mod_cast (show 3*M ≤ 5*cut M+4 by unfold cut;omega)
  have u : (5:ℝ)*cut M ≤ 3*M := by
    exact_mod_cast (show 5*cut M ≤ 3*M by unfold cut;omega)
  exact ⟨by linarith,by linarith⟩

theorem cut_limit {M : ℕ → ℕ} (h : ∀ᶠ n in atTop, Nearest n (M n)) :
    Tendsto (fun n => (cut (M n):ℝ)/√(n:ℝ)) atTop (𝓝 (3/5:ℝ)) := by
  have q : Tendsto (fun n : ℕ => (2:ℝ)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have l := (tendsto_const_nhds (x:=(3/5:ℝ))).sub q
  have u := (tendsto_const_nhds (x:=(3/5:ℝ))).add q
  rw [sub_zero] at l
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn np
    have sn : 0 < √(n:ℝ) := by positivity
    have t := div_le_div_of_nonneg_right (cut_bounds hn).1 sn.le
    rw [sub_div,mul_div_cancel_right₀ _ sn.ne'] at t
    exact t
  · filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn np
    have sn : 0 < √(n:ℝ) := by positivity
    have t := div_le_div_of_nonneg_right (cut_bounds hn).2 sn.le
    rw [add_div,mul_div_cancel_right₀ _ sn.ne'] at t
    exact t

theorem window_share {M : ℕ → ℕ} (h : ∀ᶠ n in atTop, Nearest n (M n)) :
    Tendsto (fun n => pct n ((columns n).filter (window (cut (M n)))).length)
      atTop (𝓝 (1 - exp (-(alpha*(3/5))))) := by
  have k := fixed_limit (cut_limit h)
  simp_rw [fixed_count,total_eq] at k
  exact k

#print axioms nearest_bounds
#print axioms cut_bounds
#print axioms cut_limit
#print axioms window_share
end OPAC038.Obstruction
