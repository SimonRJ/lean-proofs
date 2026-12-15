import SpinTraceCost
import SpinDamping

/-! Mixed terms in the actual finite-source power logarithm. Each
frequency is charged once. Only individual trace variations need a
fluctuation estimate. No mixed derivative bound is assumed. -/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Coupled.FiniteSource
open OPAC038.Torus.Iterated.Fitted.Spin
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] {R : ℝ}
variable (s : FiniteSource ι κ) (μ ν : ι → Measure ℂ) (u v : ι → Disk R)

def crossPower :=
  ∑ p, (s.multiplicity p:ℂ) * (Complex.log (s.P ν v p) - Complex.log (s.P μ u p) -
    ∑ j, (Complex.log (s.P μ u p + (s.traceTerm ν v p j - s.traceTerm μ u p j)) -
      Complex.log (s.P μ u p)))

variable {s μ ν u v}
variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
variable {Y U : ι → ℝ} {H δ : ℝ}

set_option maxHeartbeats 900000 in
theorem TightHierarchy.crossPower_bound (h : s.TightHierarchy R)
    (hμ : ∀ j, ∀ᵐ y ∂μ j, ‖y‖ ≤ R) (hν : ∀ j, ∀ᵐ y ∂ν j, ‖y‖ ≤ R)
    (bu : ‖u‖ ≤ 1/8) (bv : ‖v‖ ≤ 1/8)
    (inj : Function.Injective s.frequency)
    (hh : 0 ≤ H) (hd : 0 ≤ δ) (hy : ∀ j, 0 ≤ Y j) (hu : ∀ j, 0 ≤ U j)
    (col : ∀ p, (s.frequency p:ℝ) * s.multiplicity p ≤ H)
    (single : ∀ p j, ‖s.traceTerm ν v p j - s.traceTerm μ u p j‖ ≤
      (4/5) * (U j * Y j * s.frequency p * exp (-(s.frequency p:ℝ) * s.depth j / 2)))
    (sep : ∀ i j, i < j → 0 < s.depth j ∧ 16*H*U i*U j ≤ δ*(s.depth j)^2) :
    ‖s.crossPower μ ν u v‖ ≤
      (3/2) * (Fintype.card ι * δ) * ∑ j, (Y j)^2 := by
  classical
  let K := univ.image s.frequency
  let b : ℕ → ℝ := Function.extend s.frequency (fun p => (s.multiplicity p:ℝ)) 0
  let z : ℕ → ι → ℂ := Function.extend s.frequency (s.traceChange μ ν u v) 0
  have bk (p) : b (s.frequency p) = s.multiplicity p := inj.extend_apply _ _ _
  have zk (p) : z (s.frequency p) = s.traceChange μ ν u v p := inj.extend_apply _ _ _
  have dc : Damp univ K z b s.depth U Y H δ := by
    refine ⟨hh,hd,?_,fun j _ => hu j,fun j _ => hy j,?_,?_,fun i _ j _ => sep i j⟩
    · intro j _
      by_cases e : j = s.top
      · rw [e,h.topZero]
      exact (h.depth j e).le
    · intro k hk
      obtain ⟨p,_,rfl⟩ := mem_image.mp hk
      rw [bk]
      exact ⟨Nat.cast_nonneg _,col p⟩
    · intro k hk j _
      obtain ⟨p,_,rfl⟩ := mem_image.mp hk
      have low := (h.changes hμ hν bu bv p).1
      rw [zk,traceChange,norm_div,div_le_iff₀ (by linarith only [low] : 0 < ‖s.P μ u p‖),mul_comm _ ‖s.P μ u p‖]
      exact (single p j).trans (mul_le_mul_of_nonneg_right low
        (mul_nonneg (mul_nonneg (mul_nonneg (hu j) (hy j)) (Nat.cast_nonneg _)) (exp_pos _).le))
  have sm (k) (hk : k ∈ K) : ∑ i, ‖z k i‖ ≤ 1/2 := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hk
    rw [zk]
    exact (h.changes hμ hν bu bv p).2
  have t := dc.mixed sm
  rw [Finset.card_univ,show K = univ.image s.frequency from rfl,Finset.sum_image inj.injOn] at t
  simp only [zk,bk,Complex.ofReal_natCast] at t
  unfold crossPower
  simp_rw [h.log_discrepancy hμ hν bu bv]
  exact t

#print axioms TightHierarchy.crossPower_bound
end OPAC038.Coupled.FiniteSource
