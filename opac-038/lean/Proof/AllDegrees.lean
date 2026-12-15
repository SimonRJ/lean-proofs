import AllFlexBridge
import AllIntegralVariableResult

/-! Unconditional all-degree comparison at the fixed rank constant.
Both limits concern all conjugacy classes, with each class counted once.
The second normalization discards zero entries only in the denominator. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter


theorem every_degree_comparison :
    ∃ e : ℕ → List ℕ, (∀ᶠ n in atTop, Valid n (e n) ∧ (e n).getLast? = some 1) ∧
      Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (16/25:ℝ)) ∧
      UniformComparison e :=
  transfer comparison_at_scale

theorem every_degree_limits :
    ∃ e : ℕ → List ℕ, (∀ᶠ n in atTop, Valid n (e n) ∧ (e n).getLast? = some 1) ∧
      UniformComparison e ∧
      Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4)) atTop (𝓝 (4/5:ℝ)) ∧
      Tendsto (fun n => rawShare n (e n)) atTop (𝓝 (predicted (16/25))) ∧
      Tendsto (fun n => nonzeroShare n (e n)) atTop (𝓝 (predicted (16/25))) ∧
      Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) := by
  obtain ⟨e,hv,hr,hc⟩ := every_degree_comparison
  have h := payoff (by norm_num : (0:ℝ) < 16/25) hv hr hc
  have eq : √((16:ℝ)/25) = 4/5 := by
    rw [show (16:ℝ)/25 = (4/5:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4/5)]
  rw [eq] at h
  exact ⟨e,hv,hc,h⟩

theorem every_degree_liminfs :
    predicted (16/25) ≤ liminf rawMax atTop ∧
    predicted (16/25) ≤ liminf nonzeroMax atTop := by
  obtain ⟨_,hv,hr,hc⟩ := every_degree_comparison
  exact payoff_liminfs (by norm_num : (0:ℝ) < 16/25) hv hr hc

theorem boundary_nonvanishing :
    ∃ e : ℕ → List ℕ, (∀ᶠ n in atTop, Valid n (e n)) ∧
      Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4)) atTop (𝓝 (4/5:ℝ)) ∧
      Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) := by
  obtain ⟨e,hv,_,len,_,_,van⟩ := every_degree_limits
  exact ⟨e,hv.mono fun _ h => h.1,len,van⟩

#print axioms every_degree_comparison
#print axioms every_degree_limits
#print axioms every_degree_liminfs
#print axioms boundary_nonvanishing
end OPAC038.Limit
