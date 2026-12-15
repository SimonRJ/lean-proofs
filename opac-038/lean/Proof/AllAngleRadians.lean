import AllAngle

/-! Convert the chord-square floors to 1 − cos(k u) for every real u. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord
variable {ι : Type} [Fintype ι] {L n : ℕ} {a : ι → Fin n → ℝ} {f : ℕ → ℕ}


def phasePoint (u : ℝ) : Chord.Circle :=
  ⟨Complex.exp ((u:ℂ)*Complex.I),by simp⟩

theorem chord_cos (u : ℝ) (k : ℕ) :
    D (phasePoint u).val k ^ 2 = 2*(1 - cos ((k:ℝ)*u)) := by
  rw [← Kernel.dist2,Kernel.real_part]
  change 2 - 2*(Complex.exp ((u:ℂ)*Complex.I)^k).re = _
  rw [← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul]
  simp [Complex.exp_re]
  ring

theorem chord_sum (u : ℝ) (I : Finset ℕ) (F : ℕ → ℝ) :
    (∑ k ∈ I, F k * D (phasePoint u).val k ^ 2) =
      2 * ∑ k ∈ I, F k * (1 - cos ((k:ℝ)*u)) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [chord_cos]
  ring

theorem angle_high_cos : ∀ᶠ n : ℕ in atTop, ∀ (J : Type) [Fintype J] (a : J → Fin n → ℝ)
    (f : ℕ → ℕ), Profile n f → passes (lengthScale n) (family a) f →
    (∀ j, ∃ i, a i = weights (lengthScale n) n j) →
    (2+slack J n)^9 ≤ (lengthScale n:ℝ) →
    ∀ u : ℝ, angleConstant/2*√(n:ℝ)*(min 1 (√(n:ℝ)*‖Complex.exp ((u:ℂ)*Complex.I)-1‖))^2 ≤
      ∑ k ∈ Ioc (lowEnd n) n, (Sweep.cycles f k:ℝ)*(1-cos ((k:ℝ)*u)) := by
  filter_upwards [angle_high] with n H
  intro J inst a f hf pass cov tiny u
  have q := H J a f hf pass cov tiny (phasePoint u)
  rw [chord_sum u _ (fun k => (Sweep.cycles f k:ℝ))] at q
  unfold phasePoint at q
  dsimp only at q
  linarith only [q]

theorem angle_band_cos : ∀ᶠ n : ℕ in atTop, ∀ (J : Type) [Fintype J] (a : J → Fin n → ℝ)
    (f : ℕ → ℕ), Profile n f → passes (lengthScale n) (family a) f →
    (∀ j, ∃ i, a i = weights (lengthScale n) n j) →
    (2+slack J n)^9 ≤ (lengthScale n:ℝ) →
    ∀ d t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3) ≤ d → d ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
    t ≤ 2*d → ∀ u : ℝ,
    exp (-4)*angleConstant/2*√(n:ℝ)*(min 1 (‖Complex.exp ((u:ℂ)*Complex.I)-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u)) := by
  filter_upwards [angle_band] with n H
  intro J inst a f hf pass cov tiny d t dl du ht u
  have q := H J a f hf pass cov tiny d t dl du ht (phasePoint u)
  rw [chord_sum u _ (fun k => (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t))] at q
  unfold phasePoint at q
  dsimp only at q
  linarith only [q]

#print axioms chord_cos
#print axioms angle_high_cos
#print axioms angle_band_cos
end OPAC038.Tilt.ExactDegree
