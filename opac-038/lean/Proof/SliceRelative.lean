import SliceBox

/-!
Relative comparison for any nonempty deletion pattern in one block.
The original full-rank compact reference mass appears on the right.
No factor from the torus contour is postulated here.
-/
noncomputable section
open MeasureTheory Real
namespace OPAC038.Compact.Slice
open Powers
variable {N p d m : ℕ} {R s a : ℝ}

theorem absorb_price (large : 16 ≤ N) (pos : 1 ≤ m) (le : m ≤ N)
    (hi : a ≤ 1/2304) :
    180 * exp (3*(N:ℝ)*m + 18*a*(m:ℝ)^2) ≤ exp (4*(N:ℝ)*m) := by
  have u : (180:ℝ) ≤ exp 8 := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith only [Real.add_one_le_exp 1]) 8
    rw [← Real.exp_nat_mul] at e
    norm_num at e
    linarith only [e]
  have w : (m:ℝ)^2 ≤ N*(m:ℝ) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have b : (16:ℝ) ≤ N*(m:ℝ) := by
    exact_mod_cast large.trans (Nat.le_mul_of_pos_right N pos)
  apply (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans
  rw [← exp_add,Real.exp_le_exp]
  linarith only [b,w,mul_le_mul_of_nonneg_right hi (sq_nonneg (m:ℝ))]

theorem compare_mass {Z₀ A X : ℝ} (large : 16 ≤ N) (pos : 1 ≤ m) (le : m ≤ N)
    (hi : a ≤ 1/2304) (nn : 0 ≤ A) (mass : Z₀ ≤ 6*A)
    (cap : X ≤ 30*exp (3*(N:ℝ)*m + 18*a*(m:ℝ)^2)*Z₀) :
    X ≤ exp (4*(N:ℝ)*m)*A := by
  apply cap.trans
  apply (mul_le_mul_of_nonneg_left mass (by positivity :
    0 ≤ 30*exp (3*(N:ℝ)*m + 18*a*(m:ℝ)^2))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (absorb_price large pos le hi) nn)
  exact le_of_eq (by ring)

theorem trace_relative (large : 16 ≤ N) (eq : d+1+m = N) (pos : 1 ≤ m)
    (near : 9*N ≤ 10*(d+1)) (big : 10^6 ≤ R) (hs : |s| ≤ R*m)
    (lo : 0 ≤ a) (hi : a ≤ 1/2304) :
    exp (s^2/2) * (∫ v in level d s R, weight N (restorePair (s,v)) *
       exp (a*(padded N m R (restorePair (s,v)))^2)) ≤
      exp (4*(N:ℝ)*m) * (∫ v in sectionBox (N-1) (R/32), weight N (restorePair (0,v))) := by
  have mass := zero_slice_control (d:=N-1) big (A:=sectionBox (N-1) (R/32))
    (Set.Subset.refl _) (by
      intro v hv
      exact cube_iff.mpr fun i => (cube_iff.mp
        (show restorePair (0,v) ∈ cube (N-1+1) (R/32) from hv) i).trans (by linarith))
  obtain ⟨_,b,_⟩ := mass
  have w : Z (gaussian N (3*R)) N ≤ 6*(∫ v in sectionBox (N-1) (R/32),
      weight N (restorePair (0,v))) := by
    cases N with
    | zero => omega
    | succ N => exact b
  exact compare_mass large pos (by omega) hi (integral_nonneg fun _ => weight_nonneg _ _) w
    (deleted_slice eq near (by linarith) hs lo hi).2

theorem cube_mass (big : 10^6 ≤ R) (pn : 1 ≤ N) :
    Z (gaussian N (3*R)) N ≤ 6 * (∫ x in cube N (R/64), weight N x) := by
  cases N with
  | zero => omega
  | succ d =>
    have q : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast pn
    have z := gaussian_pos pn (by linarith : 1 ≤ 3*R) (d+1)
    have h : exp (-((d+1:ℕ):ℝ)) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith only [q,Real.add_one_le_exp ((d+1:ℕ):ℝ)])
    linarith only [small_cube (d:=d) big le_rfl,z,mul_le_mul_of_nonneg_right h z.le]

theorem box_relative (large : 16 ≤ N) (eq : p+m = N) (pos : 1 ≤ m)
    (big : 10^6 ≤ R) (lo : 0 ≤ a) (hi : a ≤ 1/2304) :
    (∫ x in cube p R, weight N x * exp (a*(padded N m R x)^2)) ≤
      exp (4*(N:ℝ)*m) * (∫ x in cube N (R/64), weight N x) :=
  compare_mass large pos (by omega) hi (integral_nonneg fun _ => weight_nonneg _ _)
    (cube_mass big (by omega)) (deleted_box (by omega) eq (by linarith) lo hi).2

end OPAC038.Compact.Slice
