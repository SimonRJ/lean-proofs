import SlicePad
import SliceLower
import CompactRatio

/-!
The trace comparison after removing m labels, retaining the old degree,
Gaussian coefficient and centring constants. The cost is relative to
the full normalising integral.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Slice
open Powers
variable {N d p m : ℕ} {R s a : ℝ}

def padded (N m : ℕ) (R : ℝ) (x : Fin p → ℝ) :=
  clipped (gaussian N (3*R)) (p+m) R (pad m x)

theorem padded_nonneg (N m : ℕ) (R : ℝ) (x : Fin p → ℝ) (hr : 1 ≤ R) :
    0 ≤ padded N m R x := by
  have : 0 < R := by linarith
  exact tsum_nonneg (fun _ => by positivity)

theorem padded_cont (pn : 1 ≤ N) (hr : 1 ≤ R) (d m : ℕ) :
    Continuous (padded (p:=d+1) N m R) := by
  have h : 1 ≤ 3*R := by linarith
  haveI : IsProbabilityMeasure (law (gaussian N (3*R)) (d+1+m)) := by
    rw [show d+1+m=d+m+1 by omega]
    exact law_probability (gaussian_ne_zero pn h) (by linarith) (gaussian_support _ _) _
  exact (clipped_cont (gaussian_pos pn h _) (by linarith : 0 < R)).comp (pad_cont _ _)

theorem pad_compare (pn : 1 ≤ N) (hr : 1 ≤ R)
    (hs : |s| ≤ R*m) (v : Fin d → ℝ) :
    padded N m R (restorePair (s,v)) ≤
      clipped (gaussian N (3*R)) (d+1) R (restorePair (0,v)) + 3*m := by
  let μ := gaussian N (3*R)
  have nz : μ ≠ 0 := gaussian_ne_zero pn (by linarith)
  have rp : 0 < R := by linarith
  have b := pad_bound nz (by positivity) (gaussian_support _ _) rp m (restorePair (s,v))
  have q := clipped_move μ rp (Nat.succ_pos d) (restorePair (0,v)) 0 s
  change |clipped μ (d+1) R (shift (restorePair (0,v)) ((s-0)/((d+1:ℕ):ℝ))) -
    clipped μ (d+1) R (restorePair (0,v))| ≤ _ at q
  rw [restore_shift,sub_zero] at q
  have t : 2*|s|/R ≤ 2*m := by rw [div_le_iff₀ rp];linarith only [hs]
  apply b.trans
  change clipped μ (d+1) R (restorePair (s,v)) + m ≤
    clipped μ (d+1) R (restorePair (0,v)) + 3*m
  linarith only [(abs_le.mp q).2,t]

theorem padded_exponent {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y + 3*m)
    (lo : 0 ≤ a) (hi : a ≤ 1/2304) :
    exp (a*x^2) ≤ exp (18*a*(m:ℝ)^2) * exp (y^2/1152) := by
  have v : x^2 ≤ 2*y^2 + 18*(m:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ hx h 2,sq_nonneg (y-3*m)]
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left v lo,mul_le_mul_of_nonneg_right hi (sq_nonneg y)]

theorem deleted_slice (eq : d+1+m = N) (near : 9*N ≤ 10*(d+1)) (hr : 1 ≤ R)
    (hs : |s| ≤ R*m) (lo : 0 ≤ a) (hi : a ≤ 1/2304) :
    let F := fun v : Fin d → ℝ =>
      weight N (restorePair (s,v)) * exp (a * (padded N m R (restorePair (s,v)))^2)
    IntegrableOn F (level d s R) ∧
      exp (s^2/2) * (∫ v in level d s R, F v) ≤
        30 * exp (3*(N:ℝ)*m + 18*a*(m:ℝ)^2) * Z (gaussian N (3*R)) N := by
  intro F
  have pn : 1 ≤ N := by omega
  let G := fun v : Fin d → ℝ => weight N (restorePair (s,v)) *
    moment N (d+1) R (restorePair (0,v))
  let B := exp (18*a*(m:ℝ)^2)
  have cf : Continuous F := ((weight_cont N).comp (level_cont s d)).mul
    (continuous_const.mul (((padded_cont pn hr d m).comp (level_cont s d)).pow 2)).rexp
  have cg : Continuous G := ((weight_cont N).comp (level_cont s d)).mul
    ((moment_cont pn hr d).comp (section_cont d))
  have i := cf.continuousOn.integrableOn_compact (level_compact d s R) (μ:=volume)
  refine ⟨i,?_⟩
  have point (v : Fin d → ℝ) : F v ≤ B * G v := by
    unfold F G
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (padded_exponent
      (padded_nonneg N m R _ hr) (pad_compare pn hr hs v) lo hi) (weight_nonneg _ _)
  have w : (∫ v in level d s R, F v) ≤ B * ∫ v in level d s R, G v := by
    rw [← integral_const_mul]
    exact integral_mono i ((cg.continuousOn.integrableOn_compact (level_compact d s R)).const_mul B) point
  have price := sharp_deletion_ratio pn (by linarith : 1 ≤ 3*R)
    (show d+1+m ≤ N from eq.le)
  rw [eq,div_le_iff₀ (gaussian_pos pn (by linarith : 1 ≤ 3*R) _)] at price
  apply (mul_le_mul_of_nonneg_left w (exp_pos _).le).trans
  rw [mul_left_comm _ B]
  have r := slice_bound (show d+1 ≤ N by omega) near hr s
  apply (mul_le_mul_of_nonneg_left (r.trans
    (mul_le_mul_of_nonneg_left price (by norm_num : (0:ℝ) ≤ 30))) (show 0 ≤ B from (exp_pos _).le)).trans
  unfold B
  rw [exp_add]
  exact le_of_eq (by ring)

end OPAC038.Compact.Slice
