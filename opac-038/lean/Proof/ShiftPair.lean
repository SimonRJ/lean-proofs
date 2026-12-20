import TailClosure

/-!
# Angular errors for the displaced top block

Here the real angles and shifts already include the frequency. The estimates
depend on the loss at the original angle and the squared short-angle scale.
No lower bound on the displaced wave sum is used.
-/

noncomputable section
open Real Finset
namespace OPAC038.Shift
open Outlier

variable {y x x' a b c q q' : ℝ}

/-- The sine term keeps its original angular gain even for a long angle. -/
theorem loss_shift (x z : ℝ) (hz : |z| ≤ 1) :
    |loss (x+z) - loss x| ≤ z^2 + |sin x| * (2*|z|) := by
  have eq : loss (x+z) - loss x = cos x * loss z + sin x * sin z := by
    unfold loss
    rw [cos_add]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Outlier.nonneg z)]
  apply add_le_add
  · have hc : |cos x| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    exact (mul_le_of_le_one_left (Outlier.nonneg z) hc).trans (Outlier.taylor hz).2.1
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have sqz : z^2 ≤ |z| := by
      rw [← sq_abs,sq]
      exact mul_le_of_le_one_right (abs_nonneg _) hz
    have h := abs_add_le (sin z-z) z
    rw [sub_add_cancel] at h
    linarith only [h,sqz,(Outlier.taylor hz).2.2]

/-- One ordered pair, including the change of radial weight. -/
theorem pair_error (p : 0 ≤ y) (v : y ≤ 1/100)
    (h : |q-1| ≤ y/100000) (ha : |a| ≤ y/1000000) (hb : |b| ≤ y/1000000) :
    |q * loss (x + (a-b)) - loss x| ≤ loss x/10000 + y^2/50000 := by
  have small : |a-b| ≤ y/500000 := by linarith only [abs_sub a b,ha,hb]
  have hs := loss_shift x (a-b) (by linarith only [small,v])
  have h2 : (a-b)^2 ≤ (y/500000)^2 := by
    rw [sq_le_sq,abs_of_nonneg (show 0 ≤ y/500000 by positivity)]
    exact small
  have h1 := mul_le_mul_of_nonneg_left small (abs_nonneg (sin x))
  have hq : |q| ≤ 2 := by
    obtain ⟨lo,hi⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have err := mul_le_mul_of_nonneg_right hq (abs_nonneg (loss (x+(a-b)) - loss x))
  have rad := mul_le_mul_of_nonneg_right (show |q-1| ≤ 1/100000 by linarith only [h,v])
    (Outlier.nonneg x)
  rw [show q * loss (x+(a-b)) - loss x =
    q * (loss (x+(a-b)) - loss x) + (q-1)*loss x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Outlier.nonneg x)]
  linarith only [err,rad,hs,h1,h2,sine_charge y x,Outlier.nonneg x,sq_nonneg y]

/-- The angular factor multiplying any change of centring on an inlier pair. -/
theorem short_loss (p : 0 ≤ y) (v : y ≤ 1/100) (hx : |x| ≤ 2*y)
    (ha : |a| ≤ y/1000000) (hb : |b| ≤ y/1000000) :
    loss (x + (a-b)) ≤ 10*y^2 := by
  have h : |x+(a-b)| ≤ 3*y := by
    linarith only [abs_add_le x (a-b),abs_sub a b,hx,ha,hb,p]
  apply (Outlier.taylor (show |x+(a-b)| ≤ 1 by linarith only [h,v])).2.1.trans
  have w := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at w
  linarith only [w,sq_nonneg y]

/-- Compare the actual and reference costs for one outlier against one inlier. -/
theorem mixed (p : 0 ≤ y) (v : y ≤ 1/100) (hx : |x'| ≤ y)
    (h : |q-1| ≤ y/100000) (h' : |q'-1| ≤ y/100000)
    (ha : |a| ≤ y/1000000) (hb : |b| ≤ y/1000000) (hc : |c| ≤ y/1000000) :
    loss (x-x') - loss x' - (loss x/1000 + y^2/1000) ≤
      q*loss (x-x'+(a-b)) - q'*loss (0-x'+(c-b)) := by
  have act := (abs_le.mp (pair_error (x:=x-x') p v h ha hb)).1
  have ref := (abs_le.mp (pair_error (x:=0-x') p v h' hc hb)).2
  have sym : loss (0-x') = loss x' := by rw [zero_sub,loss,cos_neg,loss]
  rw [sym] at ref
  have sh := (le_abs_self _).trans
    (loss_shift x (-x') (by rw [abs_neg];linarith only [hx,v]))
  rw [← sub_eq_add_neg,neg_sq,abs_neg] at sh
  have b2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at b2
  have b1 := mul_le_mul_of_nonneg_left hx (abs_nonneg (sin x))
  have short := (Outlier.taylor (show |x'| ≤ 1 by linarith only [hx,v])).2.1
  linarith only [act,ref,sh,short,b2,b1,sine_charge y x,Outlier.nonneg x,sq_nonneg y]

end OPAC038.Shift

