import QuantTopGradient
import QuantHeight
import QuantPairGradient

/-! The complete top gradient. Its linear coefficient uses the degree of
the actual high frequency band and the adjusted top height of the sample.
The power, height and pair errors cost 1/16, 1/16 and 1/32. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

theorem top_height_mismatch {a : Sample} {f : ℕ → ℕ} (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (z : ℂ) :
    ‖Complex.I * (topBand a f:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)^2 -
       Complex.I * (a.x:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)‖ ≤
        (1024/Saddle.T a.M) * ‖z‖ := by
  have hn : 0 < N a := fitted_size_pos a (first a)
  have nz : (N a:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : 0 ≤ topTau a f := by unfold topTau; positivity
  have eq :
      Complex.I * (topBand a f:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)^2 -
      Complex.I * (a.x:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ) =
      Complex.I * (((topBand a f:ℝ) - (N a:ℝ)*a.x : ℝ):ℂ) * (topTau a f:ℂ) /
        (N a:ℂ)^2 * z := by
    push_cast
    field_simp
    ring
  rw [eq,norm_mul,norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,norm_pow,
    Complex.norm_natCast,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,topBand_eq reg]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Shift.degree_error a.h a.S.toSampling a.g a.fit hf reg.estimates) ht)
    (sq_nonneg (N a:ℝ))).trans (top_first_small hf reg)

theorem fitted_gradient_top (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ z : ℂ, ‖z‖ ≤ 40*R →
        ‖(fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) (first a) z‖ ≤ 1/4 := by
  have bp : 0 < 40*R := by linarith only [hR]
  obtain ⟨m₀,H₀⟩ := top_power_gradient R hR
  obtain ⟨m₁,H₁⟩ := top_first_threshold (show 0 < 1/(16*(40*R)) by positivity)
  obtain ⟨m₂,H₂⟩ := fitted_pair_gradient R hR
  refine ⟨max m₂ (max m₀ m₁),?_⟩
  intro a h bd f hf reg z hz
  let s := fittedSource a f
  let u := (0 : Index a → Disk R)
  let A := ∑ k, s.num k (first a) z / s.P (laws a R) u k
  let B := Complex.I * (topBand a f:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)^2
  let H := Complex.I * (a.x:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)
  let J := ∑ j, ∫ y, s.pairKernel (first a) j z (FiniteSource.node u j y) ∂laws a R j
  have pow : ‖A - (B-z^2/2)‖ ≤ 1/16 := H₀ a (by omega) bd f hf reg z hz
  have hei : ‖B-H‖ ≤ 1/16 := by
    refine (top_height_mismatch hf reg z).trans ?_
    refine (mul_le_mul (H₁ a (by omega)) hz (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  have pai : ‖J‖ ≤ 1/32 := by
    have q : ‖J - fittedPairMain a (first a) z‖ ≤ 1/32 :=
      H₂ a (by omega) bd f hf reg (first a) z hz
    rwa [fittedPairMain_first,sub_zero] at q
  have decomp : s.gradient (laws a R) u (first a) z =
       (A-(B-z^2/2)) + (B-H) + J := by
    rw [FiniteSource.gradient,show s.height (first a) = a.x from fitted_height_top a f,
      show s.width (first a) = topTau a f from width_first a f,
      show s.size (first a) = N a from rfl]
    change z^2/2 - H + A + J = _
    ring
  rw [decomp]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add pow hei))
    pai).trans (by norm_num))

#print axioms top_height_mismatch
#print axioms fitted_gradient_top
end OPAC038.Torus.Iterated.Fitted.Outside

