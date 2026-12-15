import AllDegrees
import AllMillerBase

/-! Both negative fractions and the zero fraction on the same genuine
irreducible character, with all counts taken over conjugacy classes. -/
noncomputable section
open Real Filter Topology Equiv
namespace OPAC038
open SignCharacter Limit

theorem eventual_trace_limits :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    let N := Nat.card {C : ConjClasses (Perm (Fin n)) //
      (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0}
    let D := Nat.card {C : ConjClasses (Perm (Fin n)) //
      LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C))) ≠ 0}
    let Z := Nat.card {C : ConjClasses (Perm (Fin n)) //
      LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C))) = 0}
    let P := Nat.card (ConjClasses (Perm (Fin n)))
    let L := 1 - exp (-(π / √6 * (16/25)))
    0 < D ∧ |(N:ℝ)/P - L| < δ ∧ |(N:ℝ)/D - L| < δ ∧ (Z:ℝ)/P ≤ δ := by
  intro δ hδ
  obtain ⟨e,hv,_,_,hr,hd,hz⟩ := every_degree_limits
  filter_upwards [hv,eventually_ge_atTop (1:ℕ),Metric.tendsto_nhds.mp hr δ hδ,
    Metric.tendsto_nhds.mp hd δ hδ,hz.eventually (gt_mem_nhds hδ)] with n v hn raw nz zero
  obtain ⟨V,add,mod,fd,ρ,ir,tr,cnt⟩ := trace_row n hn (e n) v.1
  have neg : Miller.neg ρ = negatives n (e n) := cnt.trans (negative_eq _ _).symm
  have vanish : Miller.zeros ρ = vanishing n (e n) := by
    simp only [Miller.zeros,vanishing,classValue,tr,Int.cast_eq_zero]
  have den : Miller.nonzero ρ = Nat.card (Classes n) - vanishing n (e n) := by
    rw [Miller.denominator,total_eq,vanish]
  rw [Real.dist_eq] at raw nz
  refine ⟨V,add,mod,fd,ρ,ir,fun g => by rw [tr,Complex.intCast_im],?_⟩
  change 0 < Miller.nonzero ρ ∧
    |(Miller.neg ρ:ℝ) / Nat.card (Classes n) - predicted (16/25)| < δ ∧
    |(Miller.neg ρ:ℝ) / Miller.nonzero ρ - predicted (16/25)| < δ ∧
    (Miller.zeros ρ:ℝ) / Nat.card (Classes n) ≤ δ
  rw [neg,den,vanish]
  exact ⟨Limit.nonzero_pos hn v.1,raw,nz,zero.le⟩

#check @eventual_trace_limits
#print axioms eventual_trace_limits
end OPAC038
