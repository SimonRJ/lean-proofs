import AllMomentPaper
import AllAngleRadians
import AllMomentRadians
import AllExactScalePaper

/-! The entire column event in Lemma 3. The exceptional set is fixed
independently of epsilon, gamma, the angles and the row. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

structure TypicalAt (ε : ℝ) (n : ℕ) (f : ℕ → ℕ) : Prop where
  ones : 1 ≤ f 1
  prefixBounds : PaperBounds 4200 n f
  moments :
    (√(n:ℝ))^3 / 32768 ≤ (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^2 * Sweep.cycles f k) ∧
    (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^2 * Sweep.cycles f k) ≤ 784 * (√(n:ℝ))^3 ∧
    (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^4 * Sweep.cycles f k) ≤ 442432 * (√(n:ℝ))^5
  high :
    ∀ u : ℝ, angleConstant/2*√(n:ℝ)*(min 1 (√(n:ℝ)*‖Complex.exp ((u:ℂ)*Complex.I)-1‖))^2 ≤
      ∑ k ∈ Ioc (lowEnd n) n, (Sweep.cycles f k:ℝ)*(1-cos ((k:ℝ)*u))
  logarithmic :
    ∀ t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3)/2 ≤ t → t ≤ 2*(√(n:ℝ))^(-(1:ℝ)/3) →
    ∀ u : ℝ, (1-ε)*(√(n:ℝ)/Limit.alpha)/2 * log (1 + ‖Complex.exp ((u:ℂ)*Complex.I)-1‖^2 /
      (4*sinh (t/2)^2)) ≤
    ∑ k ∈ Icc 1 (lowEnd n), (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u))
  band :
    ∀ d t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3) ≤ d → d ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
    t ≤ 2*d → ∀ u : ℝ,
    exp (-4)*angleConstant/2*√(n:ℝ)*(min 1 (‖Complex.exp ((u:ℂ)*Complex.I)-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u))

theorem lemma_three :
    Tendsto (Limit.badShare rejected) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f →
      rejected n f = false → TypicalAt ε n f := by
  refine ⟨null_fraction,?_⟩
  intro ε hp hu
  filter_upwards [scale_bounds (ι:=Family) 4200 tests_card,
    paper_bounds (ι:=Family) 4200 tests_card,high_moments,angle_high_cos,
    sharp_radians ε hp hu,angle_band_cos] with n s g m h l b
  intro f hf ok
  obtain ⟨one,pass⟩ := clean f ok
  exact ⟨one,g (checked n) f hf one pass,m f hf ok,
    h _ (checked n) f hf pass (chord_cover n) s.2.2.1,l f ok,
    b _ (checked n) f hf pass (chord_cover n) s.2.2.1⟩

#print axioms lemma_three
end OPAC038.Tilt.ExactDegree
