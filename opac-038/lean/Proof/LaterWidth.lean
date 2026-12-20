import FittedQuantifiers

/-!
# The actual widths on the later fitted blocks

The lower bound for the dilogarithmic moment uses N/(A+N), with
A the sum of the earlier block sizes. Thus the rank bound controls
the denominator even before using any smallness of the size ratios.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep WindowLaw

def laterBefore (a : Sample) (i : Fin a.tail.length) : ℕ :=
  Saddle.startBlock a.M + (a.tail.take i.val).sum

def laterRatio (a : Sample) (i : Fin a.tail.length) : ℝ :=
  (laterDim a i:ℝ) / laterBefore a i

def laterDepth (a : Sample) (i : Fin a.tail.length) : ℝ :=
  Saddle.delta a.M a.tail.length (i.val+1)

def laterDenom (a : Sample) (J : ℝ → ℝ) (i : Fin a.tail.length) : ℝ :=
  a.M / Saddle.alpha * J (laterRatio a i) - (laterBefore a i:ℝ) * laterDim a i

def laterSigma (a : Sample) (J : ℝ → ℝ) (i : Fin a.tail.length) : ℝ :=
  √((laterDim a i:ℝ)^2 / laterDenom a J i)

def laterTurns (a : Sample) (J : ℝ → ℝ) (i : Fin a.tail.length) : ℝ :=
  laterDepth a i * laterSigma a J i / (2*π)

theorem laterRank (a : Sample) (i : Fin a.tail.length) :
    1 ≤ laterBefore a i ∧ 1 ≤ laterDim a i ∧
    laterBefore a i + laterDim a i ≤ rank a.row := by
  have hy : 1 ≤ laterDim a i := dim_pos a i.succ (Fin.succ_ne_zero i)
  have hN : 400 ≤ Saddle.startBlock a.M := (Saddle.first_room a.h a.S.toSampling).1
  have hs : Saddle.startBlock a.M + a.tail.sum = rank a.row := a.len
  have hk : laterDim a i - 1 < a.tail.get i := by rw [← suffix_size a i]; omega
  have he := (slot_take a.tail i _ hk).1
  unfold laterBefore
  omega

theorem laterDepth_scale (a : Sample) (i : Fin a.tail.length) :
    1 / (a.M:ℝ) ≤ laterDepth a i ∧
    laterDepth a i ≤ ((a.M:ℝ)^((1:ℝ)/3))⁻¹ := by
  have big := big_M a.S.toSampling
  have hm : 1 ≤ (a.M:ℝ) := by exact_mod_cast (show 1 ≤ a.M by omega)
  have hp : 0 < (a.M:ℝ) := by linarith only [hm]
  constructor
  · have b := (Saddle.radii (L:=a.tail.length) (l:=i.val+1) hm (by omega) i.isLt).1
    rw [one_div, ← rpow_neg_one]
    exact (rpow_le_rpow_of_exponent_le hm (by norm_num : (-1:ℝ) ≤ -2/3)).trans b
  · rw [laterDepth,Saddle.delta,if_neg (by omega : i.val+1 ≠ 0),← Real.rpow_neg hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hm
    have a1 : ((i.val+1:ℕ):ℝ) ≤ a.tail.length := by exact_mod_cast i.isLt
    have a2 : ((i.val+1:ℕ):ℝ)/(3*((a.tail.length:ℝ)+1)) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [a1]
    linarith only [a2]

theorem laterDepth_bounds (a : Sample) (i : Fin a.tail.length) :
    0 ≤ laterDepth a i ∧ laterDepth a i ≤ 1/1000 := by
  obtain ⟨l,h⟩ := laterDepth_scale a i
  have big := big_M a.S.toSampling
  have hp : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by omega)
  have t := Saddle.large a.h a.S.toSampling
  have u := (pow_le_pow_left₀ (by norm_num) t 6).trans (Saddle.scale_power t hp)
  have v : 1000 ≤ (a.M:ℝ)^((1:ℝ)/3) := le_trans (by norm_num) u
  exact ⟨(by positivity : 0 ≤ 1/(a.M:ℝ)).trans l,h.trans (by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) v)⟩

private theorem den_bounds {M A B j : ℝ} (hm : 0 < M) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (cap : 200*(A+B)^2 ≤ 129*M)
    (h : (B/A)/(1+B/A) ≤ j ∧ j ≤ B/A) :
    (M/25)*(B/(A+B)) ≤ M/Saddle.alpha*j - A*B ∧
    M/Saddle.alpha*j - A*B ≤ M*(B/A) := by
  have ap : 0 < A := by linarith only [ha]
  have bp : 0 < B := by linarith only [hb]
  have u : B/(A+B) ≤ j := by
    rw [show B/(A+B) = (B/A)/(1+B/A) by field_simp]; exact h.1
  have ep : 0 < Saddle.alpha := by linarith only [Saddle.alpha_bounds.1]
  have q : (25/36)*M ≤ M/Saddle.alpha := by
    rw [le_div_iff₀ ep]
    linarith only [mul_le_mul_of_nonneg_left Saddle.alpha_bounds.2 hm.le]
  have r : M/25 ≤ M/Saddle.alpha-A*(A+B) := by
    nlinarith only [q,cap,hm,mul_nonneg bp.le (add_pos ap bp).le]
  constructor
  · have a1 := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ B/(A+B))
    have a2 := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ M/Saddle.alpha)
    have e : (A*(A+B))*(B/(A+B)) = A*B := by field_simp; ring
    linarith only [a1,a2,e]
  · have v : M/Saddle.alpha ≤ M := div_le_self hm.le Saddle.alpha_bounds.1
    have w := mul_le_mul v h.2 (le_trans (by positivity) u) hm.le
    linarith only [w,mul_pos ap bp]

private theorem sigma_bounds {M A B D : ℝ} (hm : 1 ≤ M) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (cap : 200*(A+B)^2 ≤ 129*M)
    (hd : (M/25)*(B/(A+B)) ≤ D ∧ D ≤ M*(B/A)) :
    0 < D ∧ A*B/M ≤ (√(B^2/D))^2 ∧ (√(B^2/D))^2 ≤ 25*B*(A+B)/M ∧
    1/M ≤ √(B^2/D) ∧ √(B^2/D) ≤ 5 := by
  have ap : 0 < A := by linarith only [ha]
  have bp : 0 < B := by linarith only [hb]
  have mp : 0 < M := by linarith only [hm]
  have dp : 0 < D := lt_of_lt_of_le (by positivity) hd.1
  have lo : A*B/M ≤ B^2/D := by
    rw [div_le_div_iff₀ mp dp]
    refine (mul_le_mul_of_nonneg_left hd.2 (by positivity : 0 ≤ A*B)).trans_eq ?_
    field_simp; ring
  have hi : B^2/D ≤ 25*B*(A+B)/M := by
    rw [div_le_div_iff₀ dp mp]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd.1 (by positivity : 0 ≤ 25*B*(A+B)))
    field_simp; ring
  have e := Real.sq_sqrt (by positivity : 0 ≤ B^2/D)
  rw [e]
  refine ⟨dp,lo,hi,?_,?_⟩
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [e,div_pow,one_pow]
    refine le_trans ?_ lo
    have ab : 1 ≤ A*B := one_le_mul_of_one_le_of_one_le ha hb
    refine (one_div_le_one_div_of_le mp (show M ≤ M^2 by nlinarith only [hm])).trans ?_
    exact div_le_div_of_nonneg_right ab mp.le
  · rw [Real.sqrt_le_iff]
    refine ⟨by norm_num,hi.trans ?_⟩
    rw [div_le_iff₀ mp]
    nlinarith only [cap,mp,mul_nonneg ap.le (add_pos ap bp).le]

theorem laterSigma_bounds (a : Sample) (i : Fin a.tail.length)
    (J : ℝ → ℝ) (hJ : ∀ {p : ℝ}, 0 < p → p/(1+p) ≤ J p ∧ J p ≤ p)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M) :
    0 < laterDenom a J i ∧
    (laterBefore a i:ℝ)*laterDim a i/a.M ≤ (laterSigma a J i)^2 ∧
    (laterSigma a J i)^2 ≤ 25*(laterDim a i:ℝ)*(laterBefore a i + (laterDim a i:ℝ))/a.M ∧
    1/(a.M:ℝ) ≤ laterSigma a J i ∧ laterSigma a J i ≤ 5 := by
  have big := big_M a.S.toSampling
  have hm : 1 ≤ (a.M:ℝ) := by exact_mod_cast (show 1 ≤ a.M by omega)
  have hp : 0 < (a.M:ℝ) := by linarith only [hm]
  obtain ⟨ha,hb,hs⟩ := laterRank a i
  have u : 1 ≤ (laterBefore a i:ℝ) := by exact_mod_cast ha
  have v : 1 ≤ (laterDim a i:ℝ) := by exact_mod_cast hb
  have cp : 200*((laterBefore a i:ℝ)+(laterDim a i:ℝ))^2 ≤ 129*(a.M:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hs 2)).trans bd
  have rat : 0 < (laterDim a i:ℝ)/laterBefore a i :=
    div_pos (by linarith only [v]) (by linarith only [u])
  exact sigma_bounds hm u v cp (den_bounds hp u v cp (hJ rat))

theorem laterTurns_bounds (R : ℝ) (hR : 10^6 ≤ R)
    (J : ℝ → ℝ) (hJ : ∀ {p : ℝ}, 0 < p → p/(1+p) ≤ J p ∧ J p ≤ p) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ i : Fin a.tail.length, 1/(a.M:ℝ)^3 ≤ laterTurns a J i ∧
      0 < laterTurns a J i ∧ laterTurns a J i * R ≤ 1/2000 := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((10000*R)^3)
  refine ⟨m,?_⟩
  intro a am bd i
  have rp : 0 < R := by linarith only [hR]
  have big := big_M a.S.toSampling
  have up : 8 ≤ (a.M:ℝ) := by exact_mod_cast (show 8 ≤ a.M by omega)
  have mp : 0 < (a.M:ℝ) := by linarith only [up]
  obtain ⟨l,h⟩ := laterDepth_scale a i
  obtain ⟨_,_,_,s,t⟩ := laterSigma_bounds a i J hJ bd
  have pos : 0 < laterDepth a i := lt_of_lt_of_le (by positivity) l
  have spos : 0 < laterSigma a J i := lt_of_lt_of_le (by positivity) s
  have v : 10000*R ≤ (a.M:ℝ)^((1:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast mp.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,Real.rpow_one]
    exact hm.le.trans (by exact_mod_cast am)
  unfold laterTurns
  refine ⟨?_,by positivity,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul l s (by positivity) pos.le)
    rw [div_mul_eq_mul_div,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    have pu : 2*π ≤ (a.M:ℝ) := by linarith only [up,Real.pi_le_four]
    linarith only [mul_le_mul_of_nonneg_right pu (sq_nonneg (a.M:ℝ))]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have small : laterDepth a i ≤ 1/(10000*R) := by
      apply h.trans
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) v
    refine (mul_le_mul_of_nonneg_right (mul_le_mul small t spos.le (by positivity)) rp.le).trans ?_
    rw [show 1/(10000*R)*5*R = 1/2000 by field_simp; ring]
    linarith only [Real.two_le_pi]

#print axioms laterRank
#print axioms laterDepth_bounds
#print axioms laterSigma_bounds
#print axioms laterTurns_bounds

end OPAC038.Torus.Iterated.Fitted.Outside

