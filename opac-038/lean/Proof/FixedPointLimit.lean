import AsymptoticScale
import AsymptoticDivisor
import LimitIntegrals
import IrreducibleRows
import SchurSign

/-!
# Limiting density for the fixed-point window
The fixed-point statement is unconditional. Transferring its value to a
negative-entry proportion needs the uniform coefficient comparison.
-/
noncomputable section
open Topology Filter Real Equiv
namespace OPAC038.Limit
open Moment Singletons SignCharacter

theorem cumulative_law : CumLaw := cum_of_divisor divisor_limit

theorem partition_ratio {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun n => (j n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => (p (n-j n):ℝ) / p n) atTop (𝓝 (exp (-(alpha*x)))) :=
  moving_ratio cumulative_law hj

def fixedWindow (n k : ℕ) := Nat.card {C : Classes n //
    1 ≤ Fintype.card (Function.fixedPoints (representative C)) ∧
    Fintype.card (Function.fixedPoints (representative C)) ≤ k}

theorem fixed_count (n k : ℕ) :
    fixedWindow n k = ((columns n).filter (window k)).length := by
  have h := count_classes n (window k)
  simp only [window,decide_eq_true_eq,SignCharacter.singleton] at h
  exact h

theorem fixed_limit {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun n => (k n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => (fixedWindow n (k n):ℝ) / Nat.card (Classes n))
      atTop (𝓝 (predicted x)) := by
  simp_rw [fixed_count,total_eq]
  exact window_limit cumulative_law hk

theorem fixed_floor {x : ℝ} (hp : 0 < x) :
    Tendsto (fun n => (fixedWindow n ⌊x*√(n:ℝ)⌋₊:ℝ) / Nat.card (Classes n))
      atTop (𝓝 (predicted x)) := by
  have e : Tendsto (fun n : ℕ => x*√(n:ℝ)/√(n:ℝ)) atTop (𝓝 x) := by
    apply (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (mul_div_cancel_right₀ x (by positivity : √(n:ℝ) ≠ 0)).symm
  obtain ⟨b,l,u⟩ := rounding (y:=fun n => x*√(n:ℝ)) hp e
  apply fixed_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  · filter_upwards [b] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Nat.floor_le (by linarith)).trans (Nat.le_ceil _)

theorem predicted_window :
    Tendsto (fun n => (fixedWindow n ⌊(16/25:ℝ)*√(n:ℝ)⌋₊:ℝ) / Nat.card (Classes n))
      atTop (𝓝 (predicted (16/25))) := fixed_floor (by norm_num)

/-- The role of the remaining analytic estimate in the all-degree assertion. -/
theorem row_limits {e : ℕ → List ℕ} (h : Asymptotic e (16/25)) :
    Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop
      (𝓝 (predicted (16/25))) ∧
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) :=
  h.limits cumulative_law (by norm_num)

theorem eventual_winners {e : ℕ → List ℕ} (h : Asymptotic e (16/25)) :
    ∀ᶠ n in atTop, Schur.Winning n := by
  filter_upwards [h.win cumulative_law,eventually_gt_atTop (0:ℕ)] with n hp hn
  obtain ⟨V,add,mod,fd,ρ,nt,si,tr⟩ := frobenius_irreducible n hn (e n) hp.1
  refine ⟨V,add,mod,fd,ρ,nt,si,?_,?_⟩
  · intro g;rw [tr,Complex.intCast_im]
  · rw [Schur.count_iff _ ρ tr,← negative_eq]
    exact hp.2

#print axioms cumulative_law
#print axioms partition_ratio
#print axioms predicted_window
#print axioms row_limits
#print axioms eventual_winners
end OPAC038.Limit
