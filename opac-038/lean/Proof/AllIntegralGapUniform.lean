import AllIntegralGapPay

/-! A uniform cross-pair estimate with the actual local slack. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Gap
open Tilt Tilt.ExactDegree Chord Arc Comparison Sweep
variable {γ : ℝ}

theorem pair_uniform (hg : 0 < γ) (hu : γ < 1)
    (r : ℕ → ℕ) (hr : Tendsto (fun n => (r n:ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ / Limit.alpha))) :
    ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → rejected n f = false →
    ∀ d t b R : ℝ, (√(n:ℝ))^(-(2:ℝ)/3) ≤ d → d ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
    d/2 ≤ t → t ≤ 2*d → (1-tolerance γ)*t ≤ b → b ≤ 2*d → 0 < R → R^2 ≤ √(n:ℝ)/Limit.alpha →
    ∀ S : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 0 < ‖S k‖ ∧
      ‖S k‖ ≤ (1+tolerance γ)*(r n:ℝ)) → (∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 1/d ≤ (k:ℝ) → (k:ℝ) ≤ 2/d →
      ‖S k‖ ≤ (1+tolerance γ)*R) →
    ∀ z : Arc.C, weylLog z (exp (-b)) +
      (tolerance γ*Sweep.V z d +
        (√(n:ℝ)/Limit.alpha-R^2)/R^2 * Sweep.U z d)/10^16 ≤
      Sweep.deficit z (exp (-t)) f S (lowEnd n) := by
  have he : 0 < tolerance γ := by unfold tolerance;linarith
  have hs : tolerance γ ≤ 1/100 := by unfold tolerance;linarith
  filter_upwards [trace_range hg hu r hr,sharp_arc _ he,accepted_band,
    small_gap he,eventually_gt_atTop (0:ℕ),Limit.grow_sqrt.eventually (eventually_ge_atTop 2)]
    with n tr sharp band tiny hn big
  intro f hf ok d t b R lo hi td dt sep cap pr room S glob localBound z
  have p : 0 < d := lt_of_lt_of_le (by positivity) lo
  have a : (√(n:ℝ))^(-(2:ℝ)/3)/2 ≤ t := by linarith only [lo,td]
  have u : t ≤ 2*(√(n:ℝ))^(-(1:ℝ)/3) := by linarith only [hi,dt]
  have ap := Limit.alpha_pos
  have ps : 0 < √(n:ℝ)/Limit.alpha := by positivity
  have one : 1 ≤ √(n:ℝ)/Limit.alpha := by
    rw [le_div_iff₀ ap]
    change (2:ℝ) ≤ √(n:ℝ) at big
    linarith only [big,show Limit.alpha ≤ 36/25 from Saddle.alpha_bounds.2]
  have y := length_bounds n
  refine paid hn he hs (by linarith only [p,td]) (u.trans tiny) sep cap
    (by linarith only [tiny,hs,cap,hi]) pr z ps room ?_ ?_ ?_ (tr S glob) localBound
    (sharp f ok t a u z) (band f hf ok d t lo hi dt z)
  · linarith only [div_le_self (sqrt_nonneg (n:ℝ))
      (show 1 ≤ Limit.alpha from Saddle.alpha_bounds.1),sqrt_nonneg (n:ℝ)]
  · exact mul_le_mul (by linarith) y.1 ps.le (by linarith)
  · linarith only [one,y.2,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) (lengthScale n))]

#print axioms pair_uniform
end OPAC038.Gap
