import WeylPayment

/-!
The integer cutoff, the continuous range of scales and the reciprocal frequency band.
The separation b may be smaller than t by one part in a thousand.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Sweep
open Arc Comparison
variable {d u n M r K s : ℕ} {f : ℕ → ℕ} {t b : ℝ}

def gaps (d : ℕ) (t : ℝ) : Prop :=
  2 ≤ (2:ℝ)^(lowerExp d)*t ∧ (2:ℝ)^(2*d)*t ≤ 1

theorem gap_size (hd : 64 ≤ d) (g : gaps d t) : 0 < t ∧ t ≤ 1/1000 := by
  have pos := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<2).trans_le g.1)
    (by positivity : 0 ≤ (2:ℝ)^(lowerExp d))
  have a := (mul_le_mul_of_nonneg_right (pow_mono 10 (2*d) (by omega)) pos.le).trans g.2
  exact ⟨pos,by linarith only [a]⟩

theorem exp_lower (h : 0 < t) : t/(1+t) ≤ 1-exp (-t) := by
  have a := one_div_le_one_div_of_le (by positivity : 0 < 1+t)
    (by linarith only [add_one_le_exp t] : 1+t ≤ exp t)
  rw [exp_neg,← one_div]
  linarith only [a,show t/(1+t)+1/(1+t)=1 by rw [← add_div,add_comm,div_self (by positivity)]]

theorem radius_fit (hd : 64 ≤ d) (g : gaps d t) : radii d (exp (-t)) := by
  obtain ⟨p,a⟩ := gap_size hd g
  have b : t/2 ≤ 1-exp (-t) :=
    le_trans (div_le_div_of_nonneg_left p.le (by positivity) (by linarith)) (exp_lower p)
  refine ⟨?_,(mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-t)] :
    1-exp (-t) ≤ t) (by positivity)).trans g.2⟩
  linarith only [g.1,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2:ℝ)^(lowerExp d))]

theorem nearby (hd : 64 ≤ d) (g : gaps d t) (sep : 999*t ≤ 1000*b) :
    exp (-b) < 1 ∧
    100*(exp (-b)/(1-exp (-b))^2) ≤ 101*(exp (-t)/(1-exp (-t))^2) := by
  obtain ⟨p,a⟩ := gap_size hd g
  have pos : 0 < b := by linarith
  have lp : exp (-b) < 1 := exp_lt_one_iff.mpr (by linarith)
  have lq : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ep : (998/1000)*t ≤ 1-exp (-b) := by
    have hb : 1-exp (-((999/1000)*t)) ≤ 1-exp (-b) :=
      sub_le_sub_left (exp_le_exp.mpr (by linarith)) _
    apply le_trans _ ((exp_lower (by positivity)).trans hb)
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right a p.le,p]
  have eq : 1-exp (-t) ≤ t := by linarith only [add_one_le_exp (-t)]
  have h1 : 0 < 1-exp (-t) := sub_pos.mpr lq
  have h2 : 0 < 1-exp (-b) := sub_pos.mpr lp
  refine ⟨lp,?_⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have v := mul_le_mul (show 100*exp (-b) ≤ 100 by linarith)
    (pow_le_pow_left₀ h1.le eq 2) (sq_nonneg _) (by norm_num)
  have w := mul_le_mul (show 101*(999/1000) ≤ 101*exp (-t) by linarith)
    (pow_le_pow_left₀ (by positivity) ep 2) (sq_nonneg _) (by positivity)
  linarith only [v,w,sq_nonneg t]

end Sweep

namespace Sweep
variable {d n M K : ℕ} {t : ℝ}

theorem size_bracket (S : Sampling d n M) : 2^(8*d-3) ≤ M ∧ M ≤ 2^(8*d+2) := by
  have v := S.scaleLower
  have w := S.scaleUpper
  have hd := S.big
  have a : scale d = 2^(8*d-3)*2^3 := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : 3 ≤ 8*d)]
    rfl
  have b : 2^(8*d+2) = scale d*2^2 := by rw [pow_add];rfl
  constructor <;> omega

def cutoff_range (M K : ℕ) : Prop := M^4 ≤ K^5 ∧ K^10 ≤ M^9
def gap_range (M : ℕ) (t : ℝ) : Prop :=
  0 < t ∧ 1 ≤ 8*t^3*(M:ℝ)^2 ∧ t^3*M ≤ 8

theorem cutoffs (S : Sampling d n M) (c : cutoff_range M K) :
    reach d ≤ K ∧ 1000*K ≤ scale d := by
  obtain ⟨a,b⟩ := size_bracket S
  have hd := S.big
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le K)
    refine le_trans ?_ ((Nat.pow_le_pow_left a 4).trans c.1)
    unfold reach
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left
      (by decide : 1000 ≤ 2^10) 10) (c.2.trans (Nat.pow_le_pow_left b 9))) ?_
    unfold scale
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem radial (S : Sampling d n M) (c : gap_range M t) : gaps d t := by
  obtain ⟨a,b⟩ := size_bracket S
  have hd := S.big
  obtain ⟨p,lo,hi⟩ := c
  have u : (M:ℝ) ≤ (2:ℝ)^(8*d+2) := by exact_mod_cast b
  have l : (2:ℝ)^(8*d-3) ≤ (M:ℝ) := by exact_mod_cast a
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow]
    have e : 2^6*(M:ℝ)^2 ≤ ((2:ℝ)^(lowerExp d))^3 := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) u 2) (by positivity : (0:ℝ) ≤ 2^6))
      rw [← pow_mul,← pow_add,← pow_mul]
      exact pow_mono _ _ (by unfold lowerExp;omega)
    linarith only [lo,mul_le_mul_of_nonneg_right e (pow_nonneg p.le 3)]
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,one_pow]
    have e : 2^3*((2:ℝ)^(2*d))^3 ≤ M := by
      rw [← pow_mul,← pow_add]
      exact (pow_mono _ _ (by omega)).trans l
    linarith only [hi,mul_le_mul_of_nonneg_right e (pow_nonneg p.le 3)]

end Sweep

namespace Sweep
variable {d n M : ℕ} {t x : ℝ}
def standard (M : ℕ) := ⌊(M:ℝ) ^ ((17:ℝ)/20)⌋₊

theorem big_M (S : Sampling d n M) : 2^24 ≤ M := by
  have hd := S.big
  exact (Nat.pow_le_pow_right (by decide) (by omega : 24 ≤ 8*d-3)).trans (size_bracket S).1

theorem standard_range (h : 2^24 ≤ M) : cutoff_range M (standard M) := by
  let y := (M:ℝ)^((17:ℝ)/20)
  have pos : 0 < M := by omega
  have a : y^20 = (M:ℝ)^17 := by
    unfold y
    rw [← rpow_mul_natCast (by positivity),
      show (17:ℝ)/20 * (↑(20:ℕ)) = (↑(17:ℕ):ℝ) by norm_num,rpow_natCast]
  have v : (standard M:ℝ) ≤ y := Nat.floor_le (by positivity)
  have w : y < (standard M:ℝ)+1 := Nat.lt_floor_add_one y
  have z : 1 ≤ y := one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
  have b : 1 ≤ (standard M:ℝ) := by
    have j : 0 < standard M := Nat.floor_pos.mpr z
    exact_mod_cast j
  have hi := (pow_le_pow_left₀ (Nat.cast_nonneg _) v 20).trans a.le
  have lo := a.ge.trans (pow_le_pow_left₀ (by unfold y;positivity)
    (by linarith only [w,b] : y ≤ 2*(standard M:ℝ)) 20)
  have lo' : M^17 ≤ (2*standard M)^20 := by exact_mod_cast lo
  have hi' : standard M ^20 ≤ M^17 := by exact_mod_cast hi
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,← pow_mul]
    apply le_of_mul_le_mul_left _ (by decide : 0 < 2^20)
    rw [mul_pow] at lo'
    exact (Nat.mul_le_mul_right _ (show 2^20 ≤ M by omega)).trans
      ((pow_succ' M 16).ge.trans lo')
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,← pow_mul]
    exact hi'.trans (Nat.pow_le_pow_right pos (by decide : 17 ≤ 9*2))

theorem standard_gap (h : 2^24 ≤ M)
    (xlo : -(2:ℝ)/3 ≤ x) (xhi : x ≤ -(1:ℝ)/3)
    (lo : (M:ℝ)^x ≤ 2*t) (hi : t ≤ 2*(M:ℝ)^x) :
    gap_range M t := by
  have p : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have pm : (0:ℝ) < M := by linarith
  have pt := rpow_pos_of_pos pm x
  have tp : 0 < t := by linarith
  refine ⟨tp,?_,?_⟩
  · have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pt.le lo 3) (sq_nonneg (M:ℝ))
    rw [← rpow_mul_natCast pm.le,← rpow_natCast (M:ℝ) 2,← rpow_add pm] at a
    have b := one_le_rpow p (show (0:ℝ) ≤ x*(↑(3:ℕ)) + ↑(2:ℕ) by push_cast; linarith)
    rw [rpow_natCast (M:ℝ) 2] at a
    linarith only [a,b]
  · have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tp.le hi 3) pm.le
    rw [mul_pow,← rpow_mul_natCast pm.le,mul_assoc,← rpow_add_one pm.ne'] at a
    have b := rpow_le_one_of_one_le_of_nonpos p
      (show x*(↑(3:ℕ):ℝ) + 1 ≤ 0 by push_cast;linarith)
    linarith only [a,b]

end Sweep

namespace Sweep
variable {d u K : ℕ} {t : ℝ}

def bandIndex (t : ℝ) := ⌊1/t⌋₊

theorem band_fit (h : 64 ≤ u) (g : gaps (index u) t) (k : reach (index u) ≤ K)
    (top : 1000*K ≤ scale (index u)) :
    2^(index u) ≤ bandIndex t ∧ bandIndex t ≤ scale (index u) ∧
    4*bandIndex t ≤ K ∧ 1/2 ≤ (bandIndex t:ℝ)*t ∧ (bandIndex t:ℝ)*t ≤ 1 := by
  have hd : 64 ≤ index u := by unfold index;omega
  obtain ⟨p,a⟩ := gap_size hd g
  have lo : 2^(index u) ≤ bandIndex t := by
    apply Nat.le_floor
    rw [le_div_iff₀ p]
    push_cast
    exact (mul_le_mul_of_nonneg_right (pow_mono _ (2*index u) (by omega)) p.le).trans g.2
  have le := (le_div_iff₀ p).mp
    (Nat.floor_le (by positivity : 0 ≤ 1/t))
  have hi : (bandIndex t:ℝ)*t ≤ 1 := le
  have up := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (1/t))
  have mid : 1/2 ≤ (bandIndex t:ℝ)*t := by unfold bandIndex;linarith only [a,up]
  have big := (conditions h (radius_fit hd g) k).2.2.1
  have b : (6400:ℝ) ≤ K*t := by
    linarith only [big,mul_le_mul_of_nonneg_left (add_one_le_exp (-t))
      (Nat.cast_nonneg (α:=ℝ) K)]
  have c : 4*(bandIndex t:ℝ) ≤ K := by
    apply le_of_mul_le_mul_right _ p
    linarith only [b,hi]
  have ci : 4*bandIndex t ≤ K := by exact_mod_cast c
  exact ⟨lo,by omega,ci,mid,hi⟩

end Sweep

end OPAC038.Tilt
