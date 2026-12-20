import AllRareColumns
import AllWindowSequence
import AllIntegralFree
import AllScaleSample
import AllSubMax

/-! A genuine asymptotic for one increasing sequence, without a fixed
singleton cutoff. The limit of zero entries is taken over all classes. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

open Tilt Tilt.Sweep Torus.Iterated.Fitted.Outside

theorem sequence_comparison :
    ∃ a : ℕ → Shift.Sample, StrictMono (fun k => (a k).n) ∧
      Along (fun k => (a k).n) (fun k => (a k).row) := by
  let ε (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  have hp (k) : 0 < ε k := by unfold ε;positivity
  have g : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have small : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop g
  choose m q H using fun k => accepted_errors (ε k) (hp k)
  obtain ⟨a,inc,scale,bad,thin,test⟩ := full_rare_sequence m q
  refine ⟨a,inc,bad,ε,thin,small,?_⟩
  intro k f hf ok
  obtain ⟨one,h⟩ := test k f ok
  refine ⟨one,?_⟩
  unfold CentralComparison
  rw [abs_of_pos (hp k)]
  exact H k (a k) (scale k).1 (scale k).2 f hf one h

theorem boundary_sequence :
    ∃ (N : ℕ → ℕ) (e : ℕ → List ℕ), StrictMono N ∧
      (∀ k, Valid (N k) (e k)) ∧ Along N e ∧
      Tendsto (fun k => ((e k).length:ℝ) / (N k:ℝ)^((1:ℝ)/4)) atTop (𝓝 (4/5:ℝ)) ∧
      Tendsto (fun k => rawShare (N k) (e k)) atTop (𝓝 (predicted (16/25))) ∧
      Tendsto (fun k => nonzeroShare (N k) (e k)) atTop (𝓝 (predicted (16/25))) ∧
      Tendsto (fun k => (vanishing (N k) (e k):ℝ) / Nat.card (Classes (N k))) atTop (𝓝 0) := by
  obtain ⟨a,inc,h⟩ := sequence_comparison
  have r := AllScale.sample_rank a inc.tendsto_atTop
  obtain ⟨neg,zero⟩ := along_limits inc (by norm_num : (0:ℝ) < 16/25)
    (fun k => (a k).fit.last) r h
  refine ⟨_,_,inc,fun k => (a k).fit.valid,h,?_,neg,nonzero_subsequence neg zero,zero⟩
  have g : Tendsto (fun k => √(√((a k).n:ℝ))) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(grow_sqrt.comp inc.tendsto_atTop).eventually (eventually_ge_atTop (b^2))] with k hk
    exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt hk)
  have v : Tendsto (fun k => (1:ℝ) / √(√((a k).n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop g
  have eq : √((16:ℝ)/25) + 0 = 4/5 := by
    rw [add_zero,show (16:ℝ)/25 = (4/5:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4/5)]
  have t := r.sqrt.add v
  rw [eq] at t
  apply t.congr'
  filter_upwards with k
  have one : 1 ≤ (a k).row.length := by
    have q := (a k).fit.last
    change (a k).row.getLast? = some 1 at q
    cases e : (a k).row with
    | nil => simp [e] at q
    | cons => simp
  have w : ((a k).n:ℝ)^((1:ℝ)/4) = √(√((a k).n:ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : (0:ℝ) ≤ (a k).n)]
    norm_num
  have u : (rank (a k).row:ℝ)+1 = (a k).row.length := by
    exact_mod_cast Nat.sub_add_cancel one
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),← add_div,u,w]
  rfl

theorem sharp_limsup_lower :
    predicted (16/25) ≤ limsup rawMax atTop ∧ predicted (16/25) ≤ limsup nonzeroMax atTop := by
  obtain ⟨N,e,inc,v,_,_,neg,_,_⟩ := boundary_sequence
  exact both_limsup_of_rows inc.tendsto_atTop v neg

#print axioms sequence_comparison
#print axioms boundary_sequence
#print axioms sharp_limsup_lower
end OPAC038.Limit
