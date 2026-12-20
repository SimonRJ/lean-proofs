import QuantGap

/-! Scalar bounds for replacing the denominator in a later-block moment. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

theorem scalar_mass {a : Sample} {f : ℕ → ℕ}
    (reg : Sweep.Regular (index a.u) a.M f) :
    let s := fittedSource a f
    ∑ k, (s.multiplicity k:ℝ) ≤ 13000 * (a.M:ℝ) * (Saddle.T a.M)^2 := by
  let d := index a.u
  let K := Moments.cutoff d
  have hv : K ≤ 2^(16*d+3) := by
    refine (Moments.range_cut a.S.toSampling.big).2.trans_eq ?_
    unfold Tilt.width Tilt.scale d
    rw [← pow_mul,show 8*index a.u*2 = 16*index a.u by omega,pow_add,mul_comm]
    norm_num
  have v := sum_le_sum_of_subset_of_nonneg (range_mono hv)
    (f:=fun i : ℕ => 1/((i:ℝ)+1)) (fun _ _ _ => by positivity)
  have z := v.trans (TailTest.doubling (16*d+3))
  push_cast at z
  have hn : ∑ k ∈ range K, 1/((k:ℝ)+1) ≤ 20 * Saddle.T a.M := by
    have y : (d:ℝ) ≤ Saddle.T a.M := TailTest.index_le a.S.toSampling
    linarith only [z,y,a.large]
  have sub : powers a f ⊆ Ico 1 (K+1) := by
    intro k hk
    have h := mem_Icc.mp (mem_filter.mp hk).1
    exact mem_Ico.mpr ⟨h.1,Nat.lt_succ_of_le h.2⟩
  apply (sum_attach (powers a f) (fun k => (Sweep.cycles f k:ℝ))).trans_le
  refine (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => Nat.cast_nonneg _)).trans ?_
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have q := gap_cutoff a
  have upper := mul_le_mul q hn
    (sum_nonneg (fun _ _ => by positivity)) ((Nat.cast_nonneg _).trans q)
  refine le_trans ?_ (upper.trans_eq (by ring))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have a1 := reg.estimates.cap (i+1)
  push_cast at a1
  rw [add_comm 1 i,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (i:ℝ)+1))
    (a1.trans_eq ?_)
  · exact_mod_cast (show cycles f (i+1) ≤ f (i+1) by unfold cycles; split <;> omega)
  · unfold Moments.cutoff Tilt.factor
    push_cast
    ring

namespace Scalar
theorem exp_bound {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : r ≤ 4) :
    exp (-x) * x^r ≤ 256 := by
  have h : x ≤ 4 * exp (x/4) := by linarith only [Real.add_one_le_exp (x/4)]
  have u : 1 ≤ 4 * exp (x/4) := by linarith only [hx,Real.add_one_le_exp (x/4)]
  have w := (pow_le_pow_left₀ hx h r).trans (pow_le_pow_right₀ u hr)
  rw [mul_pow,← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(x/4) = x by push_cast; ring] at w
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith only [w]

theorem earlier {G x y : ℝ} (hg : 0 < G) (hx : 0 ≤ x) (hy : 0 ≤ y) (le : G*y ≤ x) :
    G*x*|exp (-y) - 1| ≤ 1+x^2 := by
  have u := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  rw [abs_of_nonpos (by linarith only [u] : exp (-y) - 1 ≤ 0)]
  have d : -(exp (-y) - 1) ≤ y := by linarith only [Real.add_one_le_exp (-y)]
  linarith only [mul_le_mul_of_nonneg_left le hx,mul_le_mul_of_nonneg_left d (mul_nonneg hg.le hx)]

theorem later {G x y : ℝ} (le : G*x ≤ y) :
    G*x*|exp (-y)| ≤ 1+x^2 := by
  rw [abs_of_pos (Real.exp_pos _),Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [le,Real.add_one_le_exp y,mul_nonneg (sq_nonneg x) (Real.exp_pos y).le]

theorem ratio_err {D D₀ C N G x W : ℝ} {r : ℕ}
    (hd : 0 < D) (hd₀ : 0 < D₀) (hc : 0 ≤ C) (hn : 0 < N) (hx : 0 ≤ x)
    (hr : 1 ≤ r) (hr' : r ≤ 3)
    (h : G*x*|D-D₀| ≤ N*(1+x^2)) (hN : C*N ≤ W*D*D₀) :
    G*|(C*exp (-x)/D)*x^r - (C*exp (-x)/D₀)*x^r| ≤ 512*W := by
  have q : 0 ≤ W := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left ((mul_nonneg hc hn.le).trans hN) hd₀) hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have v : exp (-x) * x^k * (1+x^2) ≤ 512 := by
    have a1 := exp_bound hx (r:=k) (by omega)
    have a2 := exp_bound hx (r:=k+2) (by omega)
    rw [pow_add] at a2
    linarith only [a1,a2]
  rw [← sub_mul,div_sub_div _ _ hd.ne' hd₀.ne',show C * exp (-x) * D₀ - D * (C * exp (-x)) =
      C * exp (-x) * (D₀-D) by ring,abs_mul,abs_div,abs_mul,abs_sub_comm,
    abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le),abs_of_pos (mul_pos hd hd₀),
    abs_of_nonneg (pow_nonneg hx _),pow_succ,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_iff₀ (mul_pos hd hd₀)]
  have z := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C * exp (-x) * x^k)
  have w := mul_le_mul_of_nonneg_left v (mul_nonneg hc hn.le)
  linarith only [z,w,hN]

end Scalar
end OPAC038.Torus.Iterated.Fitted.Outside

