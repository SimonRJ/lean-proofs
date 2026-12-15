import QuantLaterAbel
import QuantGap

/-! First damped moment and scalar bounds at the physical later widths. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

theorem LaterAbel.first_scaled {a : Sample} {f : ℕ → ℕ}
    (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length) :
    let s := fittedSource a f
    ∑ k, (s.multiplicity k : ℝ) * (((s.frequency k:ℝ) * laterDepth a i) *
      exp (-((s.frequency k:ℝ)*laterDepth a i)/4)) ≤ 50 * (a.M:ℝ) := by
  let d := laterDepth a i
  let n := Moments.cutoff (index a.u)
  let v := fun k : ℕ => (Sweep.cycles f k:ℝ)*(((k:ℝ)*d)*exp (-((k:ℝ)*d)/4))
  have hd : 0 < d := later_pos a i
  apply (sum_attach (powers a f) v).trans_le
  have sub : powers a f ⊆ Ico 1 (n+1) := by
    intro k hk
    have h := mem_Icc.mp (mem_filter.mp hk).1
    exact mem_Ico.mpr ⟨h.1,Nat.lt_succ_of_le h.2⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => by unfold v; positivity)).trans
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  have u := mul_le_mul_of_nonneg_right (LaterAbel.first reg i) hd.le
  refine le_trans ?_ (u.trans_eq (div_mul_cancel₀ _ hd.ne'))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k _
  have vc : (Sweep.cycles f (k+1):ℝ) ≤ f (k+1) := by
    exact_mod_cast (show Sweep.cycles f (k+1) ≤ f (k+1) by unfold Sweep.cycles; split <;> omega)
  unfold v
  rw [add_comm 1 k,Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_right vc (by positivity : 0 ≤ ((k:ℝ)+1)*d *
    exp (-(((k:ℝ)+1)*d)/4))).trans_eq ?_
  rw [show -(((k:ℝ)+1)*d)/4 = -(d/4*((k:ℝ)+1)) by ring]
  unfold d
  ring

theorem laterSigma_ratio (a : Sample) (i : Fin a.tail.length) :
    (laterSigma a widthJ i)^2 * a.M ≤ 50*(laterBefore a i:ℝ)*laterDim a i := by
  have mp : 0 < (a.M:ℝ) := by
    exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  obtain ⟨_,_,hi,_⟩ := laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)
  have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have bp : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have rat := (div_le_iff₀ ap).mp (laterRatio_bounds a i).2
  have v := (step_small (Saddle.initial a.h) a.S.toSampling).2
  have b : (laterBefore a i:ℝ) + laterDim a i ≤ 2 * laterBefore a i := by
    linarith only [ap,rat,mul_le_mul_of_nonneg_right v ap.le]
  refine ((le_div_iff₀ mp).mp hi).trans ?_
  linarith only [mul_le_mul_of_nonneg_left b bp.le]

theorem laterRatio_decay (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length)
    (k : ↥(powers a f)) :
    let s := fittedSource a f
    s.realWeight k i.succ / s.aligned k ≤ (laterDim a i:ℝ) / laterBefore a i *
      exp (-((s.frequency k:ℝ)*laterDepth a i)/2) := by
  let s := fittedSource a f
  have prev : s.previous i.succ = (laterBefore a i:ℝ) := fitted_previous a i
  have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have pos : 0 < s.previous i.succ := prev.symm ▸ ap
  have h := s.ratio_earlier k i.succ pos (fun j hj => depth_order a f j i.succ hj)
  rw [prev,show s.size i.succ = laterDim a i from (suffix_size a i).symm,
    show s.depth i.succ = laterDepth a i from depth_later a f i] at h
  exact h.trans_eq (by unfold s; rw [← mul_div_assoc,neg_mul])

theorem later_taylor_damping {x t w p y : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hw : w ≤ p * exp (-x/2)) (hy : 0 ≤ y) (hxy : y ≤ x*t) (hs : t ≤ 1/8) :
    w*(y^3*exp y) ≤ 256*p*t^3 * (x * exp (-x/4)) := by
  have a : x/16 ≤ exp (x/16) := by linarith only [add_one_le_exp (x/16)]
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(x/16) = x/8 by push_cast; ring] at b
  have c := Real.exp_le_exp.mpr (show -x/2+y+x/8 ≤ -x/4 by
    linarith only [hxy,mul_le_mul_of_nonneg_left hs hx])
  have e : x^2 * exp (-x/2+y) ≤ 256 * exp (-x/4) := by
    rw [Real.exp_add (-x/2+y)] at c
    linarith only [c,mul_le_mul_of_nonneg_right b (exp_pos (-x/2+y)).le]
  apply (mul_le_mul hw (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy 3) (exp_pos y).le)
    (by positivity) (by positivity)).trans
  rw [Real.exp_add] at e
  linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ p*t^3*x)]

#print axioms LaterAbel.first_scaled
#print axioms laterSigma_ratio
#print axioms laterRatio_decay
#print axioms later_taylor_damping
end OPAC038.Torus.Iterated.Fitted.Outside

