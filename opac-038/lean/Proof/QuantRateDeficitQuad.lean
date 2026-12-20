import QuantRateDeficitSum

/-! Quadratic low-power moment at any later block. Damping is
retained after the square of the saved denominator is removed. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Coupled Chord
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem deficit_quadratic {z : Chord.Circle} {r A d B : ℝ} {S : ℕ → ℂ}
    (k : ℕ) (f : ℕ → ℕ) (ha : 0 < A) (hr : 0 ≤ r)
    (h₁ : r ≤ exp (-(3*d/4))) (h₂ : A/2 * exp (-(k:ℝ)*(d/8)) ≤ ‖S k‖)
    (h₃ : D z.val k ≤ (k:ℝ)*B) :
    Sweep.term z r f S k ≤ 2*B^2/A^2 *
      ((Sweep.cycles f k:ℝ) * ((k:ℝ)^2 * exp (-(k:ℝ)*d/2))) := by
  have hq := pow_le_pow_left₀ hr h₁ k
  have hz := pow_le_pow_left₀ (show 0 ≤ D z.val k from norm_nonneg _) h₃ 2
  have low := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2)
    (by norm_num : (0:ℝ) ≤ 2)
  unfold Sweep.term Kernel.dist2
  refine (div_le_div₀ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) (Sweep.cycles f k))) hz
      (sq_nonneg _) (by positivity)) (by positivity) low).trans_eq ?_
  rw [← Real.exp_nat_mul,mul_pow (A/2),← Real.exp_nat_mul]
  have eh : exp ((k:ℝ)* -(3*d/4)) =
      exp (-(k:ℝ)*d/2)*exp ((↑(2:ℕ):ℝ)* (-(k:ℝ)*(d/8))) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [eh]
  field_simp
  <;> ring

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem saved_quad (reg : Sweep.Regular (index a.u) a.M f)
    (i : Fin a.tail.length) (e : Formula.Edge a)
    (h₁ : (physicalLabel a e.1).1 = i.succ) (h₂ : (physicalLabel a e.2).1 ≤ i.succ)
    {B : ℝ} (hb : p.savedDist U x e ≤ B) :
    p.savedTotal U x e ≤ 2*B^2/(laterBefore a i:ℝ)^2 * (200*a.M/(laterDepth a i)^2) := by
  have ha : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  rw [p.saved_total_eq U x reg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (LaterAbel.second reg i)
    (by positivity : 0 ≤ 2*B^2/(laterBefore a i:ℝ)^2))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  split
  · positivity
  have q := p.saved_prod_decay U x i e h₁ h₂
  have rp : 0 ≤ p.savedProd U x e := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact deficit_quadratic (z:=p.savedDirPair U x e) (S:=p.savedSums U x) k.val f ha rp q
    (p.saved_prefix U x i k) ((deficit_dir_dist _ _ _ _).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))

theorem saved_span (e : Formula.Edge a) :
    p.savedDist U x e ≤ (R+1)*(fittedSource a f).width (physicalLabel a e.1).1 +
      (R+1)*(fittedSource a f).width (physicalLabel a e.2).1 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.commonPhase U x) _).trans ?_
  rw [norm_sub_rev (p.commonPhase U x)]
  exact add_le_add (p.saved_dir_bound U x _) (p.saved_dir_bound U x _)

#print axioms saved_quad
#print axioms saved_span
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

