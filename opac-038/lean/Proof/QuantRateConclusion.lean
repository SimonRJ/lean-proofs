import QuantRateRadial
import QuantRateDeficit
import QuantRateQuiet
import QuantRateAbsorb
import SchurSign

/-! OPAC-038. The chosen radius is fixed before the uniform constants,
the sample, the column, and the exterior configuration. All estimates
are now theorems. The final result has no contour hypothesis. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

theorem fitted_suppression : UniformSuppression (10^15) := by
  have hr : (10:ℝ)^6 ≤ 10^15 := by norm_num
  have cap : (10:ℝ)^15 ≤ Real.exp 100000 := by
    have b : (10:ℝ)^4 ≤ exp 10000 := by linarith only [Real.add_one_le_exp 10000]
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^4) b 10
    rw [← Real.exp_nat_mul] at e
    norm_num at e
    exact le_trans (by norm_num) e
  exact suppression_of_costs _ le_rfl cap (radial_uniform _ hr)
    (savedTotal_uniform _ hr) (quiet_sum _ hr)

/-- Both estimates for the same source and the same physical scalar. -/
theorem equation29_uniform :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Small a (chargeConstant C) →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f (10^15)) (s : Solution a f (10^15)),
        let g := s.geometry p.safe.widths
        (∃ pieces : Pieces a, Slices f g.D C g.L g.t (normalization f s.U) g.scales pieces) ∧
        ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
          ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
            exp (-7*Iterated.price (a:=a) (g.deleted x)) *
              (normalization f s.U * g.paddedProduct x) := by
  obtain ⟨C,hc,k,H⟩ := common_uniform (10^15) (by norm_num)
  obtain ⟨m,G⟩ := fitted_suppression
  refine ⟨C,hc,k+m,?_⟩
  intro a hm sm f hf reg p s g
  obtain ⟨⟨j,hj⟩,e⟩ := H a (by omega) f hf reg p s C le_rfl
  have out := s.exterior_of_suppression p.safe.widths p e (G a (by omega) f hf reg p s)
  have sl : Slices f g.D C g.L g.t (normalization f s.U) g.scales j.pieces := by
    rw [← hj]
    exact j.slices hc sm
  exact ⟨⟨j.pieces,sl⟩,g.padded_of_analytic (p.safe.widths.first_three s.U).2.2 sl.scale
    (s.analytic_outside p.safe.widths hc sm out)⟩

theorem uniform_contour : UniformContour :=
  uniform_of_suppression (by norm_num : (10:ℝ)^6 ≤ 10^15) fitted_suppression

theorem padded_estimates : PaddedEstimates := padded_of_uniform uniform_contour

#print axioms fitted_suppression
#print axioms equation29_uniform
#print axioms uniform_contour
#print axioms padded_estimates
end OPAC038.Torus.Iterated.Fitted.Outside

namespace OPAC038
open Torus.Iterated.Fitted.Outside Equiv

/-- Strict victories in arbitrarily large degrees, hence failure of eventual maximality. -/
theorem disproof :
    (∀ b : ℕ, ∃ n ≥ b, Schur.Winning n) ∧ ¬Reduction.EventualMaximum :=
  winning_of_padded padded_estimates

theorem unbounded_winning : ∀ b : ℕ, ∃ n ≥ b, Schur.Winning n := disproof.1

theorem not_eventual_maximum : ¬Reduction.EventualMaximum := disproof.2

/-- Statement in standard representation-theoretic terms. The choice
of representatives is made once for each conjugacy class. -/
theorem unbounded_irreducible :
    ∀ b : ℕ, ∃ n ≥ b,
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      Nat.card {C : ConjClasses (Perm (Fin n)) //
        (Perm.sign (Classical.choose (ConjClasses.mk_surjective C)) : ℤ) < 0} <
      Nat.card {C : ConjClasses (Perm (Fin n)) //
        (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0} := by
  intro b
  obtain ⟨n,hn,V,add,mod,fd,ρ,nt,ir,real,win⟩ := unbounded_winning b
  exact ⟨n,hn,V,add,mod,fd,ρ,Schur.simple_of_subspaces ρ nt ir,real,win⟩

#print OPAC038.disproof
#check @OPAC038.unbounded_irreducible
#print axioms OPAC038.disproof
#print axioms OPAC038.unbounded_winning
#print axioms OPAC038.not_eventual_maximum
#print axioms OPAC038.unbounded_irreducible
end OPAC038

