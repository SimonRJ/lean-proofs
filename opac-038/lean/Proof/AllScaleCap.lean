import AllScaleHeight
import AllScaleChain
/-! Room at the top for the exact binary adjustment at every degree. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

theorem first_margin (h : Ready γ n) (p : 1 ≤ L) :
    100 ≤ depth n L 1 * N n * √(M n) := by
  have d := h.mass
  have z := h.depth_pos
  have v : (M n)^((1:ℝ)/3) ≤ depth n L 1 * M n := by
    have j := mul_le_mul_of_nonneg_right (radii h le_rfl p).1 d.le
    rw [← Real.rpow_add_one d.ne',show -(2:ℝ)/3 + 1 = 1/3 by norm_num] at j
    exact j
  have a : 200*Tn n^5 ≤ (M n)^((1:ℝ)/3) := by
    refine le_trans ?_ h.mass_bound
    rw [show (10:ℕ)=5+5 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right ((by linarith only [h.depth] : 200 ≤ Tn n).trans
      (le_self_pow₀ (by linarith only [h.depth]) (by decide))) (by positivity)
  have e := mul_le_mul_of_nonneg_right h.N_room (Real.sqrt_nonneg (M n))
  rw [Real.mul_self_sqrt d.le] at e
  have w := mul_le_mul_of_nonneg_left e (depth_pos (L:=L) h le_rfl).le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Tn n ^ 5)
  linarith only [a,v,w]

theorem cap (h : Ready γ n) (a : Allowed γ n (N n) (B n)) (t : List ℕ) :
    2 * ((Hfirst n t:ℝ)+N n) ≤ M n*√(M n) := by
  have p : 1 ≤ t.length + 1 := by omega
  let i := ideal n (t.length+1) 1 (N n) (B n)
  have v : 0 ≤ i := le_trans (by norm_num) (ideal_large h a le_rfl p)
  have w : 100*i ≤ M n * √(M n) := by
    have b := mul_le_mul_of_nonneg_left (first_margin h p) v
    have u := mul_le_mul_of_nonneg_right (height_bounds h a le_rfl (t.length+1)).2
      (sqrt_nonneg (M n))
    unfold i at *
    linarith only [b,u]
  have e := (abs_le.mp (rounded h a le_rfl p).2).2
  have k := mul_le_mul_of_nonneg_right h.big (sqrt_nonneg (M n))
  have root : 1 ≤ √(M n) := by
    simpa using sqrt_le_sqrt (by linarith only [h.big] : 1 ≤ M n)
  unfold i at w
  unfold Hfirst
  linarith only [w,e,k,root,a.rank_le h]

theorem room (h : Ready γ n) (a : Allowed γ n (N n) (B n))
    (p : Chain γ n (N n + B n) t)
    (l : ∀ i ∈ expand (rest n t), 1 < i ∧ i < Hfirst n t) :
    (expand (rest n t)).sum + 1 + B n*Hfirst n t + B n*(N n-1) + N n*(Hfirst n t+N n) ≤ n := by
  have k := mul_le_mul (upper_root h p) (cap h a t) (by positivity) (sqrt_nonneg _)
  rw [mul_left_comm (√(M n)),Real.mul_self_sqrt h.mass.le,←sq,M_sq] at k
  have m : 2*(N n+B n+t.sum)*(Hfirst n t+N n) ≤ n := by
    exact_mod_cast (show 2*(↑(N n+B n+t.sum):ℝ)*((Hfirst n t:ℝ)+N n) ≤ n by
      linarith only [k])
  have z := sum_cap _ _ l
  rw [rest_length] at z
  have c := Nat.mul_le_mul_left (B n) (show N n-1 ≤ N n from Nat.sub_le _ _)
  have pn : 2 ≤ n := by
    have e := pow_le_pow_left₀ (by norm_num) h.big 2
    rw [M_sq] at e
    exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  nlinarith only [m,z,c,pn,Nat.zero_le (t.sum * N n)]

#print axioms cap
#print axioms room
end OPAC038.AllScale
