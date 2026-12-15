import AllProfileLambert

/-! Signed combination of three geometric series. After summation
it leaves a positive multiple of M, enough to cover discretization. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Tilt.AllProfile
open Singletons Limit


def kernel (M x : ℝ) :=
  (1+1024/M) * exp (-x) - (1024/M) * exp (-(2*x)) - (16/M) * exp (-(x/2))

def mass (M t : ℝ) :=
  (1+1024/M)*geom t - (1024/M)*geom (2*t) - (16/M)*geom (t/2)

theorem kernel_cut {M x : ℝ} (hm : 2048 ≤ M) (hx : M ≤ x) :
    exp (-x) * (1+1024*x/M-x^2/M) ≤ 0 := by
  have mp : 0 < M := by linarith
  refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
  rw [sub_nonpos,← le_sub_iff_add_le,← sub_div,le_div_iff₀ mp]
  nlinarith only [mul_nonneg (show 0 ≤ x-1025 by linarith) (show 0 ≤ x by linarith),hx]

theorem kernel_le {M x : ℝ} (hm : 0 < M) (hx : 0 ≤ x) :
    kernel M x ≤ exp (-x) * (1+1024*x/M-x^2/M) := by
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos (-x)).le
  rw [←Real.exp_add,show -x + -x = -(2*x) by ring] at a
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ x/4)
    (show x/4 ≤ exp (x/4) by linarith only [add_one_le_exp (x/4)]) 2
  rw [← Real.exp_nat_mul] at b
  have c := mul_le_mul_of_nonneg_right b (exp_pos (-x)).le
  rw [← Real.exp_add,show (↑(2:ℕ):ℝ)*(x/4)+ -x = -(x/2) by norm_num;ring] at c
  unfold kernel
  apply le_of_mul_le_mul_left _ hm
  field_simp
  rw [neg_div] 
  linarith only [a,c]

theorem kernel_sum (M : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun d : ℕ => (d:ℝ) * kernel M (t*d)) (mass M t) := by
  have s := (((geom_sum ht).mul_left (1+1024/M)).sub
    ((geom_sum (show 0 < 2*t by positivity)).mul_left (1024/M))).sub
      ((geom_sum (show 0 < t/2 by positivity)).mul_left (16/M))
  convert s using 1
  ext d
  simp only [kernel]
  ring_nf

theorem mass_lower {M t : ℝ} (hm : 2048 ≤ M) (ht : 0 < t) :
    (1+704/M)*(1/t^2) - 2 ≤ mass M t := by
  have mp : 0 < M := by linarith
  have a := mul_le_mul_of_nonneg_left (geom_bounds ht).1
    (show 0 ≤ 1+1024/M by positivity)
  have b := mul_le_mul_of_nonneg_left (geom_bounds (show 0 < 2*t by positivity)).2
    (show 0 ≤ 1024/M by positivity)
  have c := mul_le_mul_of_nonneg_left (geom_bounds (show 0 < t/2 by positivity)).2
    (show 0 ≤ 16/M by positivity)
  unfold mass
  refine le_trans ?_ (sub_le_sub (sub_le_sub a b) c)
  exact (sub_le_sub_left
      (show 1+1024/M ≤ 2 by linarith only [(div_le_iff₀ mp).mpr (show 1024 ≤ (1:ℝ)*M by linarith)])
      ((1+704/M)*(1/t^2))).trans_eq (by ring)

#print axioms kernel_le
#print axioms kernel_sum
#print axioms mass_lower
end OPAC038.Tilt.AllProfile
