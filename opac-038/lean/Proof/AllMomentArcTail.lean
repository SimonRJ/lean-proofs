import ArcComparison

/-! Variable loss in the two truncations of the logarithmic kernel. -/
noncomputable section
open Finset Real MeasureTheory
namespace OPAC038.Tilt.AllMoment
open Arc Chord Comparison
variable {m L N H K j : ℕ} {R q : ℝ} {f : ℕ → ℕ}

open Kernel
variable {x : ℝ}

theorem tail_ratio (hm : 0 < m) (h : 0 ≤ x) (hx : x < 1) {K i : ℕ}
    (cut : 2*(m:ℝ) ≤ (K:ℝ)*(1-x)) (hi : K ≤ i) :
    x^i ≤ (1/(m:ℝ):ℝ)*((1+x)/2)^i := by
  let t := (1-x)/2
  have u : 0 ≤ t := by unfold t;linarith
  have a : (m:ℝ) ≤ (1+t)^i := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ t) i)
    have b : (K:ℝ) ≤ i := by exact_mod_cast hi
    unfold t
    linarith only [cut,mul_le_mul_of_nonneg_right b (sub_pos.mpr hx).le]
  have v : x*(1+t) ≤ (1+x)/2 := by unfold t;nlinarith [sq_nonneg (1-x)]
  have c := pow_le_pow_left₀ (by positivity) v i
  rw [mul_pow] at c
  rw [one_div,le_inv_mul_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg h i)).trans (by rw [mul_comm];exact c)

theorem tail_grad (z : C) (hm : 0 < m) (h : 0 ≤ x) (hx : x < 1) {K : ℕ} (cut : 2*(m:ℝ) ≤ (K:ℝ)*(1-x)) :
    (1-16/(m:ℝ))*slope z x ≤ grad z x K := by
  let y := (1+x)/2
  let f := fun (s : ℝ) (i : ℕ) => s^i * dist2 z (i+1)
  have a : HasSum (f x) (slope z x) := geometric z h hx
  have b : HasSum (f y) (slope z y) :=
    geometric z (by unfold y;linarith) (by unfold y;linarith)
  have hx' := (summable_nat_add_iff K).mpr a.summable
  have hy' := (summable_nat_add_iff K).mpr b.summable
  have t : ∀ i : ℕ, f x (i+K) ≤ 1/(m:ℝ) * f y (i+K) := by
    intro i
    unfold f y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tail_ratio hm h hx cut (by omega)) (nonneg z _)
  have v := hx'.tsum_le_tsum t (hy'.mul_left (1/(m:ℝ):ℝ))
  rw [tsum_mul_left] at v
  have ea := a.summable.sum_add_tsum_nat_add K
  have eb := b.summable.sum_add_tsum_nat_add K
  rw [a.tsum_eq] at ea
  rw [b.tsum_eq] at eb
  have c : 0 ≤ ∑ i ∈ Finset.range K, f y i :=
    sum_nonneg fun i _ => mul_nonneg (pow_nonneg (by unfold y;linarith) _) (nonneg z _)
  have w : slope z y ≤ 16 * slope z x := shifted z h hx
  change (1-16/(m:ℝ))*slope z x ≤ ∑ i ∈ Finset.range K, f x i
  have d := v.trans (mul_le_mul_of_nonneg_left (show (∑' i, f y (i+K)) ≤ 16 * slope z x by
    linarith only [eb,c,w]) (by positivity))
  rw [show 1/(m:ℝ)*(16*slope z x) = 16/m*slope z x by ring] at d
  linarith only [ea,d]

theorem tail_bound (z : C) (hm : 0 < m) (h : 0 ≤ q) (hu : q < 1) {K : ℕ} (cut : 2*(m:ℝ) ≤ (K:ℝ)*(1-q)) :
    (1-16/(m:ℝ))*gain z q ≤ poly z q K := by
  rw [← primitive z h hu, ← grad_int,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h ((slope_int z h hu).const_mul _)
    ((grad_cont z K).intervalIntegrable _ _)
  intro x hx
  exact tail_grad z hm hx.1 (hx.2.trans_lt hu)
    (cut.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)))

theorem discard_bound (z : C) (hm : 0 < m) (h : 0 ≤ q) (hu : q < 1) {H : ℕ} (hp : 0 < H)
    (far : (1+16*(H:ℝ)^2)^m ≤ q/(1-q)^2) :
    poly z q H ≤ (2/(m:ℝ)) * gain z q := by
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
  have comp : (1+4*(v/(1-v)^2))^m ≤ q/(1-q)^2 := by
    have u : 1-v = 1/(2*(H:ℝ)) := by unfold v;ring
    rw [u,div_pow,one_pow,one_div,div_inv_eq_mul]
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ m) far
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
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (p.trans (poly_le z a b H))
    (Nat.cast_nonneg (α:=ℝ) m),w]


#print axioms tail_bound
#print axioms discard_bound
end OPAC038.Tilt.AllMoment
