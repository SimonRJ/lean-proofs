import AllMomentRadiansBase
import AllProfilePair

/-! Paper statement in radians. The tolerance and the positive
surplus coefficient are fixed before selecting n or a profile. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R : ℝ}

variable {γ : ℝ}

theorem deficit_radians (u t : ℝ) (f : ℕ → ℕ) (C : ℕ → ℝ) (K : ℕ) :
    Sweep.deficit (phasePoint u) (exp (-t)) f (fun k => (C k:ℂ)) K =
      ∑ k ∈ Icc 1 K, (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u)) / (C k)^2 := by
  rw [Sweep.deficit,show Icc 1 K = Ico 1 (K+1) by ext k;rw [mem_Ico,mem_Icc];omega,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [add_comm 1]
  apply sum_congr rfl
  intro i _
  rw [Sweep.term,Kernel.dist2,chord_cos u,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Real.exp_nat_mul,mul_neg,← neg_mul]
  ring

theorem pair_radians (hg : 0 < γ) (hu : γ < 1)
    (r : ℕ → ℕ) (hr : Tendsto (fun n => (r n:ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ / Limit.alpha))) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → rejected n f = false →
    ∀ d t b R : ℝ, (√(n:ℝ))^(-(2:ℝ)/3) ≤ d → d ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
    d/2 ≤ t → t ≤ 2*d → (1-η)*t ≤ b → b ≤ 2*d → 0 < R →
    ∀ C : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 0 < C k ∧ C k ≤ (1+η)*(r n:ℝ)) →
      (∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 1/d ≤ (k:ℝ) → (k:ℝ) ≤ 2/d → C k ≤ 2*R) →
    ∀ u : ℝ, let D := ‖Complex.exp ((u:ℂ)*Complex.I)-1‖;
      log (1 + D^2 / (4*sinh (b/2)^2))/2 +
        c * (log (1+D^2/d^2) + √(n:ℝ)/R^2 * min 1 (D^2/d^2)) ≤
          ∑ k ∈ Icc 1 (lowEnd n), (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u)) / (C k)^2 := by
  have he : 0 < tolerance γ := by unfold tolerance;linarith
  have hs : tolerance γ < 1 := by unfold tolerance;linarith
  refine ⟨tolerance γ,paymentFactor (tolerance γ),he,gamma_payment_pos hu,?_⟩
  filter_upwards [pair_uniform hg hu r hr, eventually_gt_atTop (0:ℕ)] with n h hn
  intro f hf ok d t b R dl du td dt sep cap pr C glob loc u D
  have dp : 0 < d := lt_of_lt_of_le (by positivity) dl
  have tp : 0 < t := lt_of_lt_of_le (by positivity) td
  have bp := lt_of_lt_of_le (mul_pos (sub_pos.mpr hs) tp) sep
  have g : ∀ k, 1 ≤ k → k ≤ lowEnd n → ‖(C k:ℂ)‖ = C k := by
    intro k kl ku
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (glob k kl ku).1]
  have h' := h f hf ok d t b R dl du td dt sep cap pr (fun k => (C k:ℂ))
    (fun k kl ku => by rw [g k kl ku];exact glob k kl ku)
    (fun k kl ku a c => by rw [g k kl ku];exact loc k kl ku a c) (phasePoint u)
  have eq := weyl_eq (phasePoint u) (exp_pos (-b)).le (Real.exp_lt_one_iff.mpr (by linarith))
  rw [gain_radians] at eq
  rw [deficit_radians] at h'
  change log (1 + D^2 / (4*sinh (b/2)^2))/2 +
    paymentFactor (tolerance γ) * (Sweep.V (phasePoint u) d +
      √(n:ℝ)/R^2 * Sweep.U (phasePoint u) d) ≤ _
  unfold D
  rw [← eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h'

#print axioms deficit_radians
#print axioms pair_radians
end OPAC038.Tilt.ExactDegree
