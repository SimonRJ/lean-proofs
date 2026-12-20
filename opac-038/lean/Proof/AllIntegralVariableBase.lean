import AllIntegralLiftBase

/-! The scale can vary between successive logarithmic blocks. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons Chord PartitionTail Reduction

structure ScaleData where
  scale : ℕ → ℕ
  low : ∀ d, 2^(8*d) ≤ scale d
  high : ∀ d, scale d ≤ 2^(8*d + d/100)

theorem ScaleData.pos (σ : ScaleData) (d : ℕ) : 0 < σ.scale d :=
  lt_of_lt_of_le (by positivity) (σ.low d)

namespace Flex

def width (σ : ScaleData) (d : ℕ) := 8*(σ.scale d)^2

structure Sampling (σ : ScaleData) (d n M : ℕ) : Prop where
  big : 64 ≤ d
  banded : band (σ.scale d) n
  scaleLower : σ.scale d ≤ 5*M
  scaleUpper : M ≤ 4*σ.scale d
  large : PartitionTail.threshold ≤ M
  lowerSquare : M*M ≤ n+M
  upperSquare : n ≤ M*M+M

theorem Sampling.window {σ : ScaleData} {d n M : ℕ} (S : Sampling σ d n M) : Sampling σ d n M := S

structure Estimates (σ : ScaleData) (d : ℕ) (f : ℕ → ℕ) : Prop where
  cap : ∀ k : ℕ, (k:ℝ)*f k ≤ (σ.scale d:ℝ)*(1+factor d)
  absent : ∀ k : ℕ, (σ.scale d:ℝ)*(1+factor d)<k → f k = 0
  abel : ∀ j : ℕ, 0 < j → j ≤ width σ d →
    |(weight j f : ℝ) - j*(σ.scale d:ℝ)| ≤
      (σ.scale d:ℝ)*√(j:ℝ)*factor d + (j:ℝ)^2
  exactCenter : ∀ j : ℕ, 0 < j → j ≤ width σ d →
    |(weight j f : ℝ) - σ.scale d*partialMean (σ.scale d) j| ≤
      (σ.scale d:ℝ)*√(j:ℝ)*factor d
  angular : ∀ (z : Chord.Circle) (s : ℕ), 2^d ≤ s → s ≤ σ.scale d →
    amp*σ.scale d*(level s z.val)^2 ≤ 131072 *
      ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2

open OPAC038.Tilt.Sweep
structure Admissible (σ : ScaleData) (d M : ℕ) (f : ℕ → ℕ) : Prop where
  singleton : 1 ≤ f 1
  estimates : Estimates σ d f
  paid : Paid M f
  product : Pairs.ProductBound M f

end Flex
end OPAC038.Tilt
