import ShiftRadial
import ShiftWave

/-!
The high-frequency product after separately centring the two lists of
top log radii. The later nodes use the corresponding centred units.
-/
noncomputable section
open Real Finset
namespace OPAC038.Shift
open Outlier

def bandProduct {N : ℕ} (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ)
    (s a : ℕ → Fin N → ℝ) {r : ℕ} (Z : Fin r → ℂ) :=
  ∏ k ∈ Outlier.band d J, ‖wave X (wt (s k)) (a k) (omegaK k) + ∑ i, (Z i)^k‖^(f k)

theorem band_nonneg {N r : ℕ} (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ)
    (s a : ℕ → Fin N → ℝ) (Z : Fin r → ℂ) :
    0 ≤ bandProduct d J f X s a Z :=
  prod_nonneg fun _ _ => by positivity

/-- Bounds are on uncentred displacements. Only inlier shifts must be
identical between the lists. At the pivot the replacement phases agree. -/
structure Moves {N : ℕ} (I : Finset (Fin N)) (y : ℝ)
    (s t a b : Fin N → ℝ) : Prop where
  actualRad : ∀ i, |s i| ≤ y/1000000
  refRad : ∀ i, |t i| ≤ y/1000000
  actualArg : ∀ i, |a i| ≤ y/1000000
  refArg : ∀ i, |b i| ≤ y/1000000
  keepRad : ∀ i ∈ I, s i = t i
  keepArg : ∀ i ∈ I, a i = b i
  pivotArg : ∀ i ∈ Iᶜ, ∀ j ∈ Iᶜ, b i = b j

end OPAC038.Shift
