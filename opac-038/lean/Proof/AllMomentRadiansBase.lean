import AllMomentArc
import AllAngleRadians
import AllProfileLambert

/-! From the normalized chord and clipped singleton convention to the
exact logarithmic kernel and cycle multiplicity of Lemma 3. -/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.ExactDegree
open Arc Chord Comparison

theorem gain_radians (u t : ℝ) :
    Kernel.gain (phasePoint u) (exp (-t)) =
      log (1 + ‖Complex.exp ((u:ℂ)*Complex.I)-1‖^2 / (4*sinh (t/2)^2)) := by
  have a := AllProfile.geom_exact t
  unfold AllProfile.geom at a
  rw [Kernel.gain,a,Kernel.dist2,Chord.D,pow_one]
  change log (1 + 1/(2*sinh (t/2))^2 * ‖Complex.exp ((u:ℂ)*Complex.I)-1‖^2) = _
  congr 1
  rw [mul_pow]
  ring

theorem charge_radians (u t : ℝ) (f : ℕ → ℕ) (K : ℕ) :
    chargeSum (phasePoint u) (exp (-t)) f K ≤
      2 * ∑ k ∈ Icc 1 K, (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u)) := by
  rw [← chord_sum u _ (fun k => (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t))]
  let G (k : ℕ) := (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*D (phasePoint u).val k^2
  have b : ∑ i ∈ range K, G (i+1) = ∑ k ∈ Icc 1 K, G k := by
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      change i+1 ∈ Icc 1 K
      exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
    · intro i _ j _ e
      change i+1 = j+1 at e
      omega
    · intro k hk
      have := mem_Icc.mp hk
      exact ⟨k-1,mem_range.mpr (by omega),by change k-1+1=k;omega⟩
    · intro i _;rfl
  change _ ≤ ∑ k ∈ Icc 1 K, G k
  rw [← b]
  apply sum_le_sum
  intro i _
  have c : removed f (i+1) ≤ Sweep.cycles f (i+1) := by
    unfold removed Sweep.cycles
    split <;> omega
  unfold G
  rw [← Real.exp_nat_mul,mul_neg,← neg_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr c) (exp_pos _).le) (sq_nonneg _)

theorem to_radians {ε : ℝ} {n : ℕ} {f : ℕ → ℕ} {t u : ℝ} (le : ε ≤ 1)
    (h : (1-ε)*Kernel.gain (phasePoint u) (exp (-t)) * (lengthScale n:ℝ) ≤
      chargeSum (phasePoint u) (exp (-t)) f (lowEnd n)) :
    (1-ε)*(√(n:ℝ)/Limit.alpha)/2 * log (1 + ‖Complex.exp ((u:ℂ)*Complex.I)-1‖^2 /
      (4*sinh (t/2)^2)) ≤
    ∑ k ∈ Icc 1 (lowEnd n), (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u)) := by
  have g := mul_nonneg (sub_nonneg.mpr le) (Comparison.gain_nonneg (phasePoint u) (exp_pos (-t)).le)
  have w := (mul_le_mul_of_nonneg_left (length_bounds n).1 g).trans
    (h.trans (charge_radians u t f (lowEnd n)))
  rw [← gain_radians]
  linarith only [w]

#print axioms gain_radians
#print axioms charge_radians
#print axioms to_radians
end OPAC038.Tilt.ExactDegree
