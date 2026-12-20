import QuantLogScalar

/-! Pairing of separable kernels against the actual two empirical
contrasts. The two integration variables are independent even when
the same empirical list occurs in both variables. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Outside.FittedReference

variable {N M : ℕ} {R : ℝ} {a : Sample} {κ : Type} [Fintype κ]

def delta (x : Fin N → ℝ) (R : ℝ) (F : ℂ → ℂ) (i : Fin N) (z : ℂ) : ℂ :=
  F (clip R (x i)) - F z.re

def drift (R : ℝ) (i : Block a) (x : Coord a i) (F : ℂ → ℂ) : ℂ :=
  ∑ k, ∫ z, delta (full i x).points R F k z ∂reference (full i x).n R

theorem ref_int (hR : 1 ≤ R) (hN : 1 ≤ N) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 R)) :
    Integrable F (reference N R) := by
  haveI := probability hN hR
  have b : ∀ᵐ z ∂reference N R, z ∈ closedBall (0:ℂ) R :=
    (support_real N hR).mono fun z hz => by simpa [mem_closedBall] using hz.1
  rw [← Measure.restrict_eq_self_of_ae_mem b]
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hF

theorem ref_delta (hR : 1 ≤ R) (hN : 1 ≤ N) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 R)) (x : Fin N → ℝ) (i : Fin N) :
    Integrable (delta x R F i) (reference N R) ∧
    (∫ z, delta x R F i z ∂reference N R) = F (clip R (x i)) - ∫ z, F z ∂reference N R := by
  haveI := probability hN hR
  have h : Integrable (fun z => F (z.re:ℂ)) (reference N R) := by
    refine (ref_int hR hN hF).congr ?_
    filter_upwards [support_real N hR] with z hz
    have e : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz.2]
    rw [e]
  refine ⟨(integrable_const _).sub h,?_⟩
  unfold delta
  rw [integral_sub (integrable_const _) h]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [support_real N hR] with z hz
  have e : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz.2]
  rw [e]

theorem drift_eq (hR : 1 ≤ R) (i : Block a) (x : Coord a i) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 R)) :
    drift R i x F =
      (∑ k, F (clip R ((full i x).points k))) - (full i x).n * ∫ z, F z ∂laws a R i := by
  unfold drift
  simp_rw [fun k => (ref_delta hR (full i x).positive hF (full i x).points k).2]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 2
  unfold laws
  rw [full_size]

def separated (c : κ → ℂ) (F G : κ → ℂ → ℂ) (z : ℂ × ℂ) :=
  ∑ p, c p * F p z.1 * G p z.2

theorem contrast_sum (hR : 1 ≤ R) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : Fin N → ℝ) (y : Fin M → ℝ) (c : κ → ℂ) (F G : κ → ℂ → ℂ)
    (hf : ∀ p, ContinuousOn (F p) (closedBall 0 R))
    (hg : ∀ p, ContinuousOn (G p) (closedBall 0 R)) (i : Fin N) (j : Fin M) :
    (∫ z, KernelPair.sample (fun s t => separated c F G (s,t)) (fun _ => clip R (x i))
      Complex.re (fun _ => clip R (y j)) Complex.re z ∂(reference N R).prod (reference M R)) =
      ∑ p, c p * (∫ z, delta x R (F p) i z ∂reference N R) *
        (∫ z, delta y R (G p) j z ∂reference M R) := by
  haveI := probability hN hR
  haveI := probability hM hR
  let f := fun p (z : ℂ × ℂ) => c p * delta x R (F p) i z.1 * delta y R (G p) j z.2
  have ix (p : κ) (_ : p ∈ univ) : Integrable (f p) ((reference N R).prod (reference M R)) :=
    ((ref_delta hR hN (hf p) x i).1.const_mul (c p)).mul_prod (ref_delta hR hM (hg p) y j).1
  calc
    _ = ∫ z, ∑ p, f p z ∂(reference N R).prod (reference M R) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [KernelPair.sample,KernelPair.contrast,separated,f,delta,←sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by
      rw [integral_finset_sum _ ix]
      apply sum_congr rfl
      intro p _
      rw [← integral_const_mul (c p),← integral_prod_mul]

theorem pairing_separated (hR : 1 ≤ R)
    (i j : Block a) (x : Coord a i) (y : Coord a j)
    (c : κ → ℂ) (F G : κ → ℂ → ℂ)
    (hf : ∀ p, ContinuousOn (F p) (closedBall 0 R))
    (hg : ∀ p, ContinuousOn (G p) (closedBall 0 R)) :
    pairing R (separated c F G) i j x y = ∑ p, c p * drift R i x (F p) * drift R j y (G p) := by
  unfold pairing bilinear drift
  simp_rw [contrast_sum hR (full i x).positive (full j y).positive _ _ c F G hf hg]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun (_ : Fin (full i x).n) (_ : κ) => _)]
  rw [sum_comm]
  simp only [mul_sum,sum_mul]

#print axioms drift_eq
#print axioms contrast_sum
#print axioms pairing_separated
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog

