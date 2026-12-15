import AllChartTransfer
import AllScaleUnique
import AllFlexBarrier
import AllFlexPayoff

/-! Dependence on the real parameter. Arbitrary prescribed rows are
covered as soon as one family per parameter has been treated. For the
lower-limit problem alone one may even vary the row construction. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter


theorem prescribed_iff : PropositionTwo ↔
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ e, SectionTwo γ e → UniformComparison e := by
  constructor
  · intro h γ hg hu e spec
    obtain ⟨r,t,bad,ε,hb,hε,H⟩ := h γ hg hu
    refine ⟨bad,ε,hb,hε,?_⟩
    filter_upwards [H,section_unique hg hu spec t] with n hn eq
    rw [eq]
    exact hn
  intro h γ hg hu
  obtain ⟨r,t,_⟩ := boundary_rows γ hg hu
  exact ⟨r,t,h γ hg hu r t⟩

theorem full_consequences (h : PropositionTwo) :
    (1-exp (-1) ≤ liminf rawMax atTop ∧ 1-exp (-1) ≤ liminf nonzeroMax atTop) ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ e, SectionTwo γ e →
      Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4)) atTop (𝓝 (√(γ / alpha))) ∧
      Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) ∧
      Tendsto (fun n => rawShare n (e n)) atTop (𝓝 (1-exp (-γ))) ∧
      Tendsto (fun n => nonzeroShare n (e n)) atTop (𝓝 (1-exp (-γ))) :=
  ⟨maxima_of_proposition_two h,fun γ hg hu e spec =>
    boundary_limits spec (prescribed_iff.mp h γ hg hu e spec) hg hu⟩

theorem obstruction_realized :
    ∃ e, SectionTwo (9/10) e ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M*M ≤ n+M → n ≤ M*M+M → 129*M < 200*(rank (e n))^2 := by
  obtain ⟨e,h,_⟩ := boundary_rows (9/10) (by norm_num) (by norm_num)
  exact ⟨e,h,cap_obstruction_nine_tenths h⟩

theorem maxima_of_approach (x : ℕ → ℝ)
    (hx : Tendsto (fun k => alpha*x k) atTop (𝓝 1))
    (hs : ∀ᶠ k in atTop, 0 < x k ∧ ∃ e : ℕ → List ℕ,
      (∀ᶠ n in atTop, Valid n (e n) ∧ (e n).getLast? = some 1) ∧
      Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (x k)) ∧
      UniformComparison e) :
    1-exp (-1) ≤ liminf rawMax atTop ∧ 1-exp (-1) ≤ liminf nonzeroMax atTop := by
  have g : Tendsto (fun k => predicted (x k)) atTop (𝓝 (1-exp (-1))) :=
    ((Real.continuous_exp.tendsto _).comp hx.neg).const_sub 1
  have b : 1-exp (-1) ≤ liminf rawMax atTop := by
    apply le_of_tendsto g
    filter_upwards [hs] with k hk
    obtain ⟨hp,e,v,r,c⟩ := hk
    exact (payoff_liminfs hp v r c).1
  exact ⟨b,b.trans raw_liminf_le_nonzero_liminf⟩

#print axioms prescribed_iff
#print axioms full_consequences
#print axioms obstruction_realized
#print axioms maxima_of_approach
end OPAC038.Limit
