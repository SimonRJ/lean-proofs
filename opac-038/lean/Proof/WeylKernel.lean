import Chord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite bounds for the logarithmic angular Weyl factor

The derivative has a nonnegative chord-square expansion. Estimating
the derivative at a slightly larger radius bounds the omitted tail,
without dividing by a chord that may vanish.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Kernel
open Chord
variable {x q : ℝ} (z : Chord.Circle)

def dist2 (k : ℕ) := D z.val k ^ 2
def den (x : ℝ) := (1-x)^2 + x * dist2 z 1
def gain (x : ℝ) := log (1+x / (1-x)^2 * dist2 z 1)
def slope (x : ℝ) := (1+x)*dist2 z 1 / ((1-x)*den z x)
def poly (q : ℝ) (K : ℕ) :=
  ∑ i ∈ range K, (q^(i+1)/((i:ℝ)+1)) * dist2 z (i+1)
def grad (q : ℝ) (K : ℕ) := ∑ i ∈ range K, q^i * dist2 z (i+1)

theorem nonneg (k : ℕ) : 0 ≤ dist2 z k := sq_nonneg _
theorem upper (k : ℕ) : dist2 z k ≤ 4 := by
  have a := norm_sub_le (z.val^k) 1
  rw [norm_pow,z.property,one_pow,norm_one] at a
  exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (by norm_num)

theorem real_part (k : ℕ) : dist2 z k = 2 - 2*(z.val^k).re := by
  rw [dist2,D,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,norm_pow,z.property]
  simp
  ring

theorem den_pos (h : 0 ≤ x) (hx : x < 1) : 0 < den z x :=
  add_pos_of_pos_of_nonneg (pow_pos (sub_pos.mpr hx) 2) (mul_nonneg h (nonneg z 1))

theorem complex_den (x : ℝ) : Complex.normSq (1 - (x:ℂ)*z.val) = den z x := by
  rw [den,real_part,pow_one,Complex.normSq_sub,Complex.normSq_mul,
    Complex.normSq_eq_norm_sq z.val,z.property,Complex.normSq_ofReal]
  simp
  ring

theorem geometric (h : 0 ≤ x) (hx : x < 1) :
    HasSum (fun i : ℕ => x^i * dist2 z (i+1)) (slope z x) := by
  have a := hasSum_geometric_of_lt_one h hx
  have b := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one
    (show ‖(x:ℂ)*z.val‖ < 1 by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h,z.property,mul_one];exact hx)).mul_left z.val)
  have v (i : ℕ) : x^i * dist2 z (i+1) =
      2*x^i - 2*(z.val * ((x:ℂ)*z.val)^i).re := by
    rw [real_part,pow_succ',mul_pow,mul_left_comm z.val,← Complex.ofReal_pow,
        Complex.re_ofReal_mul]
    ring
  have e : slope z x = 2*(1-x)⁻¹ - 2*(z.val * (1-(x:ℂ)*z.val)⁻¹).re := by
    have g : z.val.re*z.val.re + z.val.im*z.val.im = 1 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,z.property,one_pow]
    rw [slope,← div_eq_mul_inv z.val,Complex.div_re,complex_den]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    have c := den_pos z h hx
    have u : 0 < 1-x := by linarith
    field_simp
    unfold den
    rw [real_part,pow_one]
    ring_nf
    nlinarith [congrArg (fun t => t*x) g,congrArg (fun t => t*x^2) g]
  simp_rw [v,e]
  exact (a.mul_left 2).sub (b.mul_left 2)

theorem gain_eq (h : 0 ≤ x) (hx : x < 1) :
    gain z x = log (den z x) - 2 * log (1-x) := by
  have a := sub_pos.mpr hx
  rw [gain,show 1 + x / (1-x)^2 * dist2 z 1 = den z x / (1-x)^2 by
    unfold den; field_simp,log_div (den_pos z h hx).ne' (by positivity),log_pow]
  norm_num

theorem derivative (h : 0 ≤ x) (hx : x < 1) :
    HasDerivAt (gain z) (slope z x) x := by
  let a := (hasDerivAt_id' x).const_sub (1:ℝ)
  have p := sub_pos.mpr hx
  have w : 0 < 1+x/(1-x)^2*dist2 z 1 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (nonneg z _))
  have c := den_pos z h hx
  have t := ((((hasDerivAt_id' x).div (a.pow 2) (by dsimp; positivity)).mul_const
    (dist2 z 1)).const_add 1).log w.ne'
  apply t.congr_deriv
  simp only [slope,Nat.cast_ofNat, Nat.reduceSub,pow_one]
  rw [show 1+x/(1-x)^2*dist2 z 1 = den z x / (1-x)^2 by
    unfold den;field_simp]
  field_simp
  ring

theorem primitive (hq : 0 ≤ q) (hu : q < 1) :
    ∫ x in (0:ℝ)..q, slope z x = gain z q := by
  have c : ContinuousOn (slope z) (Set.uIcc 0 q) := by
    unfold slope den
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [Set.uIcc_of_le hq] at hx
    exact (mul_pos (sub_pos.mpr (hx.2.trans_lt hu)) (den_pos z hx.1 (hx.2.trans_lt hu))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := gain z) (by
      intro x hx
      rw [Set.uIcc_of_le hq] at hx
      exact derivative z hx.1 (hx.2.trans_lt hu)) c.intervalIntegrable]
  simp [gain]

theorem grad_cont (K : ℕ) : Continuous (fun x => grad z x K) :=
  continuous_finset_sum _ fun i _ => (continuous_id.pow i).mul continuous_const

theorem poly_deriv (K : ℕ) (x : ℝ) :
    HasDerivAt (fun y => poly z y K) (grad z x K) x := by
  apply HasDerivAt.sum
  intro i _
  have p := ((hasDerivAt_pow (i+1) x).div_const ((i:ℝ)+1)).mul_const (dist2 z (i+1))
  apply p.congr_deriv
  rw [Nat.cast_succ,Nat.add_sub_cancel,mul_div_cancel_left₀ _ (by positivity)]

theorem grad_int (K : ℕ) (q : ℝ) :
    ∫ x in (0:ℝ)..q, grad z x K = poly z q K := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => poly_deriv z K x)
    ((grad_cont z K).intervalIntegrable _ _)]
  simp [poly]

theorem slope_int (hq : 0 ≤ q) (hu : q < 1) :
    IntervalIntegrable (slope z) volume 0 q := by
  apply ContinuousOn.intervalIntegrable
  unfold slope den
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  rw [Set.uIcc_of_le hq] at hx
  exact (mul_pos (sub_pos.mpr (hx.2.trans_lt hu)) (den_pos z hx.1 (hx.2.trans_lt hu))).ne'

theorem grad_le (h : 0 ≤ x) (hx : x < 1) (K : ℕ) : grad z x K ≤ slope z x := by
  have b := geometric z h hx
  rw [← b.tsum_eq]
  exact b.summable.sum_le_tsum _ (fun i _ => mul_nonneg (by positivity) (nonneg z _))

theorem poly_le (h : 0 ≤ q) (hq : q < 1) (K : ℕ) : poly z q K ≤ gain z q := by
  rw [← primitive z h hq, ← grad_int]
  exact intervalIntegral.integral_mono_on h ((grad_cont z K).intervalIntegrable _ _)
    (slope_int z h hq) (fun x hx => grad_le z hx.1 (hx.2.trans_lt hq) K)

theorem shifted (h : 0 ≤ x) (hx : x < 1) :
    slope z ((1+x)/2) ≤ 16*slope z x := by
  let y := (1+x)/2
  have ey : 0 ≤ y := by unfold y;linarith
  have ly : y < 1 := by unfold y;linarith
  have e : den z x ≤ 4*den z y := by
    unfold den y
    linarith only [mul_nonneg h (nonneg z 1),nonneg z 1]
  have a : (1-x)*den z x ≤ 8*((1-y)*den z y) := by
    have u := mul_le_mul_of_nonneg_left e (sub_pos.mpr hx).le
    unfold y at *
    linarith only [u]
  have p := den_pos z h hx
  have c := den_pos z ey ly
  have w : (1+y)*dist2 z 1 ≤ 2*((1+x)*dist2 z 1) :=
    by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold y;linarith) (nonneg z _)
  change slope z y ≤ _
  rw [slope,slope,← mul_div_assoc,div_le_div_iff₀
    (mul_pos (sub_pos.mpr ly) c) (mul_pos (sub_pos.mpr hx) p)]
  linarith only [mul_le_mul w a (mul_pos (sub_pos.mpr hx) p).le
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (nonneg z _)))]

theorem stretch (h : 0 ≤ x) (hx : x < 1) {K i : ℕ}
    (cut : 6400 ≤ (K:ℝ)*(1-x)) (hi : K ≤ i) :
    x^i ≤ (1/3200:ℝ)*((1+x)/2)^i := by
  let t := (1-x)/2
  have u : 0 ≤ t := by unfold t;linarith
  have a : 3200 ≤ (1+t)^i := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ t) i)
    have b : (K:ℝ) ≤ i := by exact_mod_cast hi
    unfold t
    linarith only [cut,mul_le_mul_of_nonneg_right b (sub_pos.mpr hx).le]
  have v : x*(1+t) ≤ (1+x)/2 := by unfold t;nlinarith [sq_nonneg (1-x)]
  have c := pow_le_pow_left₀ (by positivity) v i
  rw [mul_pow] at c
  linarith only [mul_le_mul_of_nonneg_left a (pow_nonneg h i),c]

theorem keep_grad (h : 0 ≤ x) (hx : x < 1) {K : ℕ} (cut : 6400 ≤ (K:ℝ)*(1-x)) :
    199/200*slope z x ≤ grad z x K := by
  let y := (1+x)/2
  let f := fun (s : ℝ) (i : ℕ) => s^i * dist2 z (i+1)
  have a : HasSum (f x) (slope z x) := geometric z h hx
  have b : HasSum (f y) (slope z y) :=
    geometric z (by unfold y;linarith) (by unfold y;linarith)
  have hx' := (summable_nat_add_iff K).mpr a.summable
  have hy' := (summable_nat_add_iff K).mpr b.summable
  have t : ∀ i : ℕ, f x (i+K) ≤ 1/3200 * f y (i+K) := by
    intro i
    unfold f y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (stretch h hx cut (by omega)) (nonneg z _)
  have v := hx'.tsum_le_tsum t (hy'.mul_left (1/3200:ℝ))
  rw [tsum_mul_left] at v
  have ea := a.summable.sum_add_tsum_nat_add K
  have eb := b.summable.sum_add_tsum_nat_add K
  rw [a.tsum_eq] at ea
  rw [b.tsum_eq] at eb
  have c : 0 ≤ ∑ i ∈ Finset.range K, f y i :=
    sum_nonneg fun i _ => mul_nonneg (pow_nonneg (by unfold y;linarith) _) (nonneg z _)
  have w : slope z y ≤ 16 * slope z x := shifted z h hx
  change 199/200*slope z x ≤ ∑ i ∈ Finset.range K, f x i
  linarith only [ea,eb,v,c,w]

theorem keep (h : 0 ≤ q) (hu : q < 1) {K : ℕ} (cut : 6400 ≤ (K:ℝ)*(1-q)) :
    199/200*gain z q ≤ poly z q K := by
  rw [← primitive z h hu, ← grad_int,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h ((slope_int z h hu).const_mul _)
    ((grad_cont z K).intervalIntegrable _ _)
  intro x hx
  exact keep_grad z hx.1 (hx.2.trans_lt hu)
    (cut.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)))

theorem boost {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 4) (m : ℕ) :
    (1+a*t)^m ≤ 1 + (1+4*a)^m * t := by
  induction m with
  | zero => simp;exact ht
  | succ m ih =>
    rw [pow_succ,pow_succ]
    have b := pow_le_pow_left₀ (by positivity : 0 ≤ 1+a*t)
      (show 1+a*t ≤ 1+4*a by nlinarith) m
    linarith only [ih,mul_le_mul_of_nonneg_right b (mul_nonneg ha ht),
      mul_nonneg (by positivity : 0 ≤ (1+4*a)^m) (mul_nonneg ha ht)]

theorem compare {v : ℝ} (hv : 0 ≤ v) {m : ℕ}
    (e : (1+4*(v/(1-v)^2))^m ≤ q/(1-q)^2) :
    m*gain z v ≤ gain z q := by
  have h0 := nonneg z 1
  have a : 0 ≤ v/(1-v)^2 := by positivity
  rw [gain,gain,← log_pow]
  exact log_le_log (by positivity)
    ((boost a h0 (upper z 1) m).trans
      (by linarith only [mul_le_mul_of_nonneg_right e h0]))

theorem discard (h : 0 ≤ q) (hu : q < 1) {H : ℕ} (hp : 0 < H)
    (far : (1+16*(H:ℝ)^2)^400 ≤ q/(1-q)^2) :
    poly z q H ≤ 1/200 * gain z q := by
  let v := 1-1/(2*(H:ℝ))
  have y : 1 ≤ (H:ℝ) := by exact_mod_cast hp
  have a : 0 ≤ v := by
    unfold v
    rw [sub_nonneg,div_le_one (by positivity)];linarith
  have b : v < 1 := sub_lt_self _ (by positivity)
  have c : 1/2 ≤ v^H := by
    have eq : 1+(H:ℝ)*(-(1/(2*(H:ℝ)))) = 1/2 := by field_simp;ring
    rw [← eq]
    exact one_add_mul_le_pow (by unfold v at a;linarith) H
  have comp : (1+4*(v/(1-v)^2))^400 ≤ q/(1-q)^2 := by
    have u : 1-v = 1/(2*(H:ℝ)) := by unfold v;ring
    rw [u,div_pow,one_pow,one_div,div_inv_eq_mul]
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 400) far
    linarith only [mul_le_mul_of_nonneg_right b.le (sq_nonneg (H:ℝ))]
  have p : (1/2:ℝ)*poly z q H ≤ poly z v H := by
    rw [poly,poly,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_assoc,← mul_div_assoc]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (nonneg z _)
    exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/2)
      (pow_le_one₀ h hu.le)).trans
      (c.trans (pow_le_pow_of_le_one a b.le (mem_range.mp hi)))
  have w := compare z a comp
  norm_num at w
  linarith only [p,poly_le z a b H,w]

end Kernel

end OPAC038.Tilt
