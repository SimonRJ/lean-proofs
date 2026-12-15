import AllComparison

/-! For an arbitrary positive limit of the squared rank divided by √n,
the uniform comparison gives the two negativity limits and controls the
zero count. No special formula for the rows is needed. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

variable {x : ℝ} {e : ℕ → List ℕ}

theorem length_of_rank
    (hl : ∀ᶠ n in atTop, (e n).getLast? = some 1)
    (hr : Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4)) atTop (𝓝 (√x)) := by
  have g : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [grow_sqrt.eventually (eventually_ge_atTop (b^2))] with n hn
    exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hn)
  have b : Tendsto (fun n : ℕ => (1:ℝ) / √(√(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop g
  rw [← add_zero (√x)]
  apply (hr.sqrt.add b).congr'
  filter_upwards [hl] with n hn
  have one : 1 ≤ (e n).length := by
    cases v : e n with
    | nil => simp [v] at hn
    | cons => simp
  have w : (n:ℝ)^((1:ℝ)/4) = √(√(n:ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : (0:ℝ) ≤ n)]
    norm_num
  have u : (rank (e n):ℝ)+1 = (e n).length := by
    exact_mod_cast Nat.sub_add_cancel one
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),← add_div,u,w]

theorem payoff (h : 0 < x)
    (hv : ∀ᶠ n in atTop, Valid n (e n) ∧ (e n).getLast? = some 1)
    (hr : Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 x))
    (hc : UniformComparison e) :
    Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4)) atTop (𝓝 (√x)) ∧
    Tendsto (fun n => rawShare n (e n)) atTop (𝓝 (predicted x)) ∧
    Tendsto (fun n => nonzeroShare n (e n)) atTop (𝓝 (predicted x)) ∧
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) := by
  have hl := hv.mono fun _ v => v.2
  have a : Asymptotic e x := by
    obtain ⟨bad,ε,hb,he,H⟩ := hc
    refine ⟨hv.mono fun _ v => v.1,hl,hr,bad,ε,hb,he,?_⟩
    filter_upwards [H,he.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))] with n hn u
    intro f hf good
    obtain ⟨s,b⟩ := hn f hf good
    exact ⟨s,b.ratios u.le⟩
  have v := a.limits cumulative_law h
  exact ⟨length_of_rank hl hr,v.1,nonzero_limit v.1 v.2,v.2⟩

theorem payoff_liminfs (h : 0 < x)
    (hv : ∀ᶠ n in atTop, Valid n (e n) ∧ (e n).getLast? = some 1)
    (hr : Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 x))
    (hc : UniformComparison e) :
    predicted x ≤ liminf rawMax atTop ∧ predicted x ≤ liminf nonzeroMax atTop := by
  have b := le_raw_liminf (hv.mono fun _ v => v.1) (payoff h hv hr hc).2.1
  exact ⟨b,b.trans raw_liminf_le_nonzero_liminf⟩

#print axioms payoff
#print axioms payoff_liminfs
end OPAC038.Limit
