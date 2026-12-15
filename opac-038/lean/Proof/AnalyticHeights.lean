import CofinalProducts

noncomputable section
open Real Finset
namespace OPAC038.Tilt
open Sweep Growth

/-!
Explicit saddle heights for the geometric multiplicities. The cutoff below
is deliberately conservative so that the height ordering has a large margin.
-/
namespace Saddle

variable {u n M R b l L : ℕ} {t : List ℕ}

def threshold := 100000000
def alpha := π / √6
def startBlock (M : ℕ) := 2 ^ firstIndex M
def T (M : ℕ) := log (M:ℝ)
def cube (M : ℕ) := (T M)^((1:ℝ)/3)
def delta (M L l : ℕ) : ℝ :=
  if l = 0 then 0 else (M:ℝ)^(-(2:ℝ)/3 + (l:ℝ)/(3*(L+1)))
def centre (M R b : ℕ) :=
  log (1+(b:ℝ)/R) / (alpha * (b / √(M:ℝ))) - R / √(M:ℝ)
def rawHeight (M L l R b : ℕ) :=
  √(M:ℝ) / delta M L l * centre M R b
def height (M L l R b : ℕ) := ⌊rawHeight M L l R b + 1/2⌋₊

theorem sineDerivative (a : ℝ) : HasDerivAt sin (cos a) a := by
  have h := ((((hasDerivAt_id' (a:ℂ)).mul_const Complex.I).cexp).mul_const
    (-Complex.I)).real_of_complex
  simpa [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using h

theorem alpha_bounds : 1 ≤ alpha ∧ alpha ≤ 36/25 := by
  have it := continuous_cos.intervalIntegrable (μ:=MeasureTheory.volume) 0 (π/6)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => sineDerivative a) it
  rw [sin_pi_div_six,sin_zero,sub_zero] at e
  have c : 6/7 ≤ cos (π/6) := by
    rw [cos_pi_div_six]
    have h : 12/7 ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h]
  have p : 0 ≤ π/6 := by positivity
  have a := intervalIntegral.integral_mono_on p (intervalIntegrable_const (c:=(6/7:ℝ))) it
    (fun x hx => c.trans (cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos]) hx.2))
  have b := intervalIntegral.integral_mono_on p it (intervalIntegrable_const (c:=(1:ℝ)))
    (fun x _ => cos_le_one x)
  rw [e,intervalIntegral.integral_const,smul_eq_mul] at a b
  have u : √6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have v : 61/25 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold alpha
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [a,b,u,v]

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem initial (h : threshold ≤ u) : 4096 ≤ u := by unfold threshold at h;omega

theorem large (h : threshold ≤ u) (S : Sampling (index u) n M) :
    (10000:ℝ)^3 ≤ T M := by
  let j := 8*index u-3
  have b : (2:ℝ)^j ≤ M := by exact_mod_cast (size_bracket S).1
  have jp : (2000000000000:ℝ) ≤ j := by
    exact_mod_cast (show 2000000000000 ≤ j by unfold j index;unfold threshold at h;omega)
  have m := log_le_log (by positivity) b
  rw [log_pow] at m
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at a
  unfold T
  linarith only [m,jp,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]

theorem scale_power (hl : 10000^3 ≤ T M) (pm : 0 < (M:ℝ)) :
    T M ^ 6 ≤ (M:ℝ)^((1:ℝ)/3) := by
  have p : 0 < T M := by linarith
  have w : T M ≤ exp (T M/18) := by
    have g := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ T M/36)
      (show T M/36 ≤ exp (T M/36) by linarith [add_one_le_exp (T M/36)]) 2
    rw [← exp_nat_mul] at g
    norm_num at g
    rw [show 2*(T M/36) = T M/18 by ring] at g
    linarith only [g,mul_le_mul_of_nonneg_right hl p.le,p]
  have v := pow_le_pow_left₀ p.le w 6
  rw [← exp_nat_mul] at v
  rw [rpow_def_of_pos pm]
  rwa [show log (M:ℝ)*(1/3) = ↑(6:ℕ)*(T M/18) by unfold T;push_cast;ring]

theorem cube_facts (hl : 10000^3 ≤ T M) :
    10000 ≤ cube M ∧ cube M ^ 3 = T M ∧ step M * cube M = 1 := by
  have p : 0 < T M := by linarith
  have a : cube M ^3 = T M := by
    rw [cube,← rpow_mul_natCast p.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
  have b : 10000 ≤ cube M := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by unfold cube;positivity)
    exact hl.trans a.ge
  refine ⟨b,a,?_⟩
  change T M ^ (-((1:ℝ)/3)) * cube M = 1
  rw [rpow_neg p.le]
  exact inv_mul_cancel₀ (show cube M ≠ 0 by linarith)

theorem log_bound (hl : 10000^3 ≤ T M) : log (2*(T M)^5) ≤ 16*cube M := by
  obtain ⟨a,b,_⟩ := cube_facts hl
  have p : 0 < T M := by linarith
  have q : 0 < cube M := by linarith
  have k : log (T M) = 3*log (cube M) := by
    rw [← b,log_pow];norm_num
  rw [log_mul (by norm_num) (by positivity),log_pow,k]
  push_cast
  linarith only [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),Real.log_le_self q.le,a]

theorem first_room (h : threshold ≤ u) (S : Sampling (index u) n M) :
    400 ≤ startBlock M ∧
    200*(T M)^5 ≤ (M:ℝ)^((1:ℝ)/3) ∧
    √(M:ℝ) ≤ startBlock M * (2*(T M)^5) := by
  have hl := large h S
  have p : 0 < T M := by linarith
  have big := big_M S
  have m : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have a := scale_power hl (by linarith)
  have w := (first_bounds (initial h) S).2.1
  rw [pow_succ] at w
  have v : √(M:ℝ) ≤ startBlock M * (2*(T M)^5) := by
    rw [startBlock,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
    exact ((div_lt_iff₀ (by positivity : 0 < T M^5)).mp w).le
  refine ⟨?_,?_,v⟩
  · have b : (M:ℝ)^((1:ℝ)/3) ≤ √(M:ℝ) := by
      rw [sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_le m (by norm_num)
    have low : 800*(T M)^5 ≤ T M^6 := by
      rw [pow_succ,mul_comm (800:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e := low.trans (a.trans (b.trans v))
    have c : (400:ℝ) ≤ startBlock M := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (T M)^5)
      linarith only [e]
    exact_mod_cast c
  · refine le_trans ?_ a
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem log_ratio {x : ℝ} (pos : 0 ≤ x) : x/(1+x) ≤ log (1+x) := by
  have a := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (1+x)⁻¹)
  rw [log_inv,← one_div] at a
  have b : x/(1+x)+1/(1+x) = 1 := by rw [← add_div,add_comm,div_self (by positivity)]
  linarith only [a,b]

theorem tail_growth (pos : 0 < step M) (small : step M ≤ 1/400)
    (h : Tail M R t) (p : 0 < R) :
    t.length * (step M/2) ≤ log ((R:ℝ)+t.sum) - log R := by
  induction h with
  | stop m h => simp
  | more m l before rest ih =>
    let j := ⌈step M*m⌉₊
    have a := ih (by omega)
    have b : step M/2 ≤ log (1+step M) := by
      refine le_trans ?_ (log_ratio pos.le)
      exact div_le_div_of_nonneg_left pos.le (by positivity) (by linarith)
    have c : (1+step M)*m ≤ (m:ℝ)+j := by
      unfold j
      linarith only [Nat.le_ceil (step M * m)]
    have d := log_le_log (by positivity) c
    rw [log_mul (by positivity) (by positivity)] at d
    rw [List.length_cons,List.sum_cons]
    push_cast at a ⊢
    rw [← add_assoc (m:ℝ)]
    unfold j at d
    linarith only [a,b,d]

theorem rank_le (g : Recipe M t) :
    (startBlock M:ℝ)+second M+t.sum ≤ √(M:ℝ) := by
  have a := g.upper
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  unfold startBlock
  exact_mod_cast (show (2^firstIndex M + second M + t.sum)^2 ≤ M by omega)

theorem length_log (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) : (t.length:ℝ)*(step M/2) ≤ 16*cube M := by
  obtain ⟨p,small⟩ := step_small (initial h) S
  obtain ⟨start,_,e⟩ := first_room h S
  let R := startBlock M + second M
  have rp : 0 < R := by unfold R;omega
  have a := tail_growth p small (R:=R) g.follows rp
  have v := large h S
  have c : 0 < T M := by linarith
  have d : (R:ℝ)+t.sum ≤ R*(2*T M^5) := by
    have b := mul_le_mul_of_nonneg_right
      (show (startBlock M:ℝ) ≤ R by exact_mod_cast Nat.le_add_right _ _) (by positivity : 0 ≤ 2*T M^5)
    apply le_trans _ (e.trans b)
    simpa only [R,Nat.cast_add] using rank_le g
  have w := log_le_log (by positivity) d
  rw [log_mul (by positivity) (by positivity)] at w
  linarith only [a,w,log_bound v]

theorem separation (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) : 192*((t.length:ℝ)+2) ≤ T M := by
  obtain ⟨a,b,c⟩ := cube_facts (large h S)
  have v := mul_le_mul_of_nonneg_right (length_log h S g) (by linarith : 0 ≤ cube M)
  have w' := mul_le_mul_of_nonneg_left c.ge (Nat.cast_nonneg (α:=ℝ) t.length)
  have q := mul_le_mul_of_nonneg_right a (sq_nonneg (cube M))
  linarith only [b,v,w',q,pow_le_pow_left₀ (by norm_num) a 2]

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem radii (m : 1 ≤ (M:ℝ)) (p : 1 ≤ l) (le : l ≤ L) :
    (M:ℝ)^(-(2:ℝ)/3) ≤ delta M L l ∧ delta M L l ≤ 1 := by
  rw [delta,if_neg (by omega : l ≠ 0)]
  constructor
  · exact rpow_le_rpow_of_exponent_le m (le_add_of_nonneg_right (by positivity))
  · apply rpow_le_one_of_one_le_of_nonpos m
    have a : (l:ℝ) ≤ L := by exact_mod_cast le
    have b : (l:ℝ)/(3*(L+1)) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

theorem radius_pos (m : 0 < M) (p : 1 ≤ l) : 0 < delta M L l := by
  rw [delta,if_neg (by omega : l ≠ 0)]
  positivity

theorem stretch (m : 0 < M) (p : 1 ≤ l) (room : 192*((L:ℝ)+1) ≤ T M) :
    64*delta M L l ≤ delta M L (l+1) := by
  have pm : 0 < (M:ℝ) := by positivity
  have a : (64:ℝ) ≤ (M:ℝ)^(1/(3*((L:ℝ)+1))) := by
    rw [Real.rpow_def_of_pos pm,← mul_div_assoc,mul_one]
    apply le_trans _ (add_one_le_exp _)
    have q : 64 ≤ T M/(3*((L:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [room]
    unfold T at q
    linarith
  simp only [delta,if_neg (by omega : l ≠ 0),Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  rw [add_div,← add_assoc,Real.rpow_add pm _ (1/(3*((L:ℝ)+1))),mul_comm (64:ℝ)]
  exact mul_le_mul_of_nonneg_left a (by positivity)

theorem first_margin (h : threshold ≤ u) (S : Sampling (index u) n M) (p : 1 ≤ L) :
    100 ≤ delta M L 1 * startBlock M * √(M:ℝ) := by
  have big := big_M S
  have m : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have mp : 0 < (M:ℝ) := by linarith
  have pt : 0 < T M := by linarith [large h S]
  obtain ⟨_,a,b⟩ := first_room h S
  have v : (M:ℝ)^((1:ℝ)/3) ≤ delta M L 1 * M := by
    have j := mul_le_mul_of_nonneg_right (radii m le_rfl p).1 mp.le
    rw [← Real.rpow_add_one mp.ne',show -(2:ℝ)/3 + 1 = 1/3 by norm_num] at j
    exact j
  have e := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg (M:ℝ))
  rw [← sq,sq_sqrt mp.le] at e
  have w := mul_le_mul_of_nonneg_left e (radius_pos (L:=L) (by omega : 0 < M) le_rfl).le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < T M ^ 5)
  linarith only [a,v,w]

end Saddle

namespace Saddle
variable {M R b l L : ℕ}

theorem coefficient {p : ℝ} (pos : 0 < p) (small : p ≤ 1/100) :
    17/25 ≤ log (1+p)/(alpha*p) ∧ log (1+p)/(alpha*p) ≤ 1 := by
  obtain ⟨a,b⟩ := alpha_bounds
  have y : 0 < alpha*p := mul_pos (by linarith) pos
  rw [le_div_iff₀ y,div_le_iff₀ y]
  constructor
  · apply le_trans _ (log_ratio pos.le)
    rw [le_div_iff₀ (by positivity)]
    have m := mul_le_mul b (add_le_add_right small 1) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right m pos.le,pos]
  · linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+p),
      mul_le_mul_of_nonneg_right a pos.le]

structure ValidStep (M R b : ℕ) : Prop where
  wide : 400 ≤ R
  before : 25*R^2 < 16*M
  positive : 0 < b
  small : 100*b ≤ R

theorem saddle_identity (h : ValidStep M R b) (p : 1 ≤ l) (L : ℕ) :
    rawHeight M L l R b * (delta M L l * R) + (R:ℝ)^2 =
      (M:ℝ)*(log (1+(b:ℝ)/R)/(alpha*((b:ℝ)/R))) := by
  have m : 0 < M := by have := h.before;omega
  have r : 0 < R := by have := h.wide;omega
  have s := h.positive
  have a : 0 < alpha := by linarith [alpha_bounds.1]
  have v := radius_pos (L:=L) m p
  have y := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M)
  unfold rawHeight centre
  conv_rhs => lhs;rw [← y]
  field_simp
  ring_nf
  rw [show (√(M:ℝ))^3 = M * √(M:ℝ) by rw [pow_succ,y]]
  ring

theorem raw_bounds (h : ValidStep M R b) (p : 1 ≤ l) (L : ℕ) :
    (M:ℝ) ≤ 25*(rawHeight M L l R b * (delta M L l * R)) ∧
    rawHeight M L l R b * (delta M L l * R) ≤ M := by
  have r : 0 < R := by have := h.wide;omega
  have s := h.positive
  have v : (b:ℝ)/R ≤ 1/100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast h.small
  obtain ⟨a,c⟩ := coefficient (by positivity) v
  have g := saddle_identity h p L
  have w : 25*(R:ℝ)^2 < 16*M := by exact_mod_cast h.before
  constructor
  · linarith only [g,w,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) M)]
  · linarith only [g,sq_nonneg (R:ℝ),mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) M)]

end Saddle

namespace Saddle
variable {M R b l L : ℕ}

theorem raw_large (h : ValidStep M R b) (p : 1 ≤ l) (le : l ≤ L) :
    8 ≤ rawHeight M L l R b := by
  have m : 0 < M := by have := h.before;omega
  have mr : (1:ℝ) ≤ M := by exact_mod_cast m
  have r : (400:ℝ) ≤ R := by exact_mod_cast h.wide
  have v : 25*(R:ℝ)^2 < 16*(M:ℝ) := by exact_mod_cast h.before
  have u := mul_le_mul_of_nonneg_right (radii mr p le).2 (Nat.cast_nonneg (α:=ℝ) R)
  have q := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) R)
  have a := (raw_bounds h p L).1
  apply le_of_mul_le_mul_right _ (mul_pos (radius_pos (L:=L) m p) (by linarith : 0 < (R:ℝ)))
  linarith only [v,r,u,q,a]

theorem rounded (h : ValidStep M R b) (p : 1 ≤ l) (le : l ≤ L) :
    1 < height M L l R b ∧
    |(height M L l R b:ℝ) - rawHeight M L l R b| ≤ 1/2 := by
  have a := raw_large h p le
  let y := rawHeight M L l R b
  have b1 : 8 ≤ y := a
  have w := Nat.lt_floor_add_one (y+1/2)
  have z := Nat.floor_le (by linarith : 0 ≤ y+1/2)
  change 1 < ⌊y+1/2⌋₊ ∧ |(⌊y+1/2⌋₊:ℝ) - y| ≤ 1/2
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact_mod_cast (show (1:ℝ) < ⌊y+1/2⌋₊ by linarith)

theorem height_drop {c : ℕ} (h : ValidStep M R b) (g : ValidStep M (R+b) c)
    (p : 1 ≤ l) (le : l+1 ≤ L) (room : 192*((L:ℝ)+1) ≤ T M) :
    height M L (l+1) (R+b) c < height M L l R b := by
  have m : 0 < M := by have := h.before;omega
  have q : 0 < R := by have := h.wide;omega
  have y := radius_pos (L:=L) m p
  have v := mul_le_mul (stretch m p room) (show (R:ℝ) ≤ (↑(R+b):ℝ) by
    exact_mod_cast Nat.le_add_right _ _) (by positivity) (radius_pos m (by omega)).le
  have a := raw_large g (by omega : 1 ≤ l+1) le
  have w := mul_le_mul_of_nonneg_left v (show 0 ≤ rawHeight M L (l+1) (R+b) c by linarith)
  have u : 2*rawHeight M L (l+1) (R+b) c ≤ rawHeight M L l R b := by
    apply le_of_mul_le_mul_right _ (mul_pos y (by positivity : 0 < (R:ℝ)))
    linarith only [w,(raw_bounds g (by omega : 1 ≤ l+1) L).2,(raw_bounds h p L).1,
      Nat.cast_nonneg (α:=ℝ) M]
  have j := (abs_le.mp (rounded g (by omega) le).2).2
  have k := (abs_le.mp (rounded h p (by omega : l ≤ L)).2).1
  exact_mod_cast (show (height M L (l+1) (R+b) c:ℝ) < height M L l R b by
    linarith only [j,k,u,a])

end Saddle

namespace Saddle
variable {u n M R b l L : ℕ} {t : List ℕ}

theorem initial_step (h : threshold ≤ u) (S : Sampling (index u) n M) :
    ValidStep M (startBlock M) (second M) := by
  have g := first_room h S
  obtain ⟨a,w⟩ := step_small (initial h) S
  have q : 0 < startBlock M := by have := g.1;omega
  obtain ⟨d,e,_⟩ := odd_bounds (show 0 < step M * (startBlock M:ℝ) by positivity)
  have z : second M % 2 = 1 := d
  have v : (second M:ℝ)-1 < step M * (startBlock M:ℝ) := e
  refine ⟨g.1,(first_bounds (initial h) S).2.2,by omega,?_⟩
  have b : (400:ℝ) ≤ startBlock M := by exact_mod_cast g.1
  exact_mod_cast (show 100*(second M:ℝ) ≤ startBlock M by
    linarith only [v,b,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) (startBlock M))])

theorem following (p : 0 < step M) (s : step M ≤ 1/400)
    (big : 400 ≤ R) (pre : 25*R^2 < 16*M) :
    ValidStep M R ⌈step M*R⌉₊ := by
  have v : 0 < R := by omega
  have a : 0 < step M * R := by positivity
  have b : (400:ℝ) ≤ R := by exact_mod_cast big
  refine ⟨big,pre,Nat.ceil_pos.mpr a,?_⟩
  exact_mod_cast (show 100*(⌈step M*R⌉₊:ℝ) ≤ R by
    linarith only [b,Nat.ceil_lt_add_one a.le,mul_le_mul_of_nonneg_right s
      (Nat.cast_nonneg (α:=ℝ) R)])

theorem height_cap (h : threshold ≤ u) (S : Sampling (index u) n M) (p : 1 ≤ L) :
    2*(height M L 1 (startBlock M) (second M) + startBlock M) ≤ M*M.sqrt := by
  let H := rawHeight M L 1 (startBlock M) (second M)
  have st := initial_step h S
  have g : 8 ≤ H := raw_large st le_rfl p
  have v := mul_le_mul_of_nonneg_left (first_margin h S p) (by linarith : 0 ≤ H)
  have q := mul_le_mul_of_nonneg_right (raw_bounds st le_rfl L).2 (Real.sqrt_nonneg (M:ℝ))
  have w : 100*H ≤ M*√(M:ℝ) := by unfold H at *;linarith only [v,q]
  have big := big_M S
  have sm : 8 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
  have sl : √(M:ℝ) ≤ (M.sqrt:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have a := Nat.lt_succ_sqrt M
    rw [sq]
    exact_mod_cast a.le
  have rr : startBlock M ≤ M := by
    have v := Nat.le_self_pow (by decide : 2≠0) (startBlock M)
    have := st.before;omega
  have c := (abs_le.mp (rounded st le_rfl p).2).2
  have x : (8:ℝ) ≤ M.sqrt := by exact_mod_cast sm
  have y : (startBlock M:ℝ) ≤ M := by exact_mod_cast rr
  have m : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have a : 2*((height M L 1 (startBlock M) (second M):ℝ)+startBlock M) ≤ M*(M.sqrt:ℝ) := by
    unfold H at w
    linarith only [w,c,y,m,mul_le_mul_of_nonneg_left sl (Nat.cast_nonneg (α:=ℝ) M),
      mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) M)]
  exact_mod_cast a

end Saddle

namespace Saddle
open Layout
variable {u n M R b l L : ℕ} {t : List ℕ}

def heights (M L : ℕ) : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | _, _, [] => []
  | l, R, b::xs => (b, height M L l R b) :: heights M L (l+1) (R+b) xs

theorem counts_heights (M L : ℕ) (t : List ℕ) (l R : ℕ) :
    counts (heights M L l R t) = t := by
  induction t generalizing l R with
  | nil => rfl
  | cons b xs ih =>
    simp only [heights,counts,List.map_cons,Prod.fst]
    exact congrArg (List.cons b) (ih (l+1) (R+b))

theorem ladder (p : 0 < step M) (s : step M ≤ 1/400) (room : 192*((L:ℝ)+1) ≤ T M)
    (st : ValidStep M R b) (lo : 1 ≤ l) (top : l+t.length ≤ L)
    (g : Tail M (R+b) t) :
    (expand (heights M L (l+1) (R+b) t)).Pairwise (· ≥ ·) ∧
    ∀ i ∈ expand (heights M L (l+1) (R+b) t), 1 < i ∧ i < height M L l R b := by
  induction t generalizing R b l with
  | nil => simp [heights,expand]
  | cons c t ih =>
    cases g with
    | more _ _ before next =>
      rw [List.length_cons] at top
      have new := following p s (by have := st.wide;omega : 400 ≤ R+b) before
      obtain ⟨a,d⟩ := ih new (by omega : 1 ≤ l+1) (by omega) next
      have z := height_drop st new lo (by omega : l+1 ≤ L) room
      have e := (rounded new (by omega : 1 ≤ l+1) (by omega : l+1 ≤ L)).1
      rw [heights,expand]
      refine ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),a,?_⟩,?_⟩
      · intro i hi j hj
        rw [(List.mem_replicate.mp hi).2]
        exact (d j hj).2.le
      · intro i hi
        rcases List.mem_append.mp hi with w|w
        · rw [(List.mem_replicate.mp w).2];exact ⟨e,z⟩
        · exact ⟨(d i w).1,(d i w).2.trans z⟩

theorem room (h : threshold ≤ u) (S : Sampling (index u) n M) (g : Recipe M t) :
    192*((↑(t.length+1):ℝ)+1) ≤ T M := by
  push_cast
  linarith only [separation h S g]

def analyticHeights (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) : Heights M t :=
  let v := step_small (initial h) S
  let q := ladder v.1 v.2 (room h S g) (initial_step h S)
    (l:=1) le_rfl (show 1+t.length ≤ t.length+1 by omega) g.follows
  { H := height M (t.length+1) 1 (startBlock M) (second M)
    rest := heights M (t.length+1) 2 (startBlock M+second M) t
    shape := counts_heights _ _ _ _ _
    sorted := q.1
    next := (rounded (initial_step h S) le_rfl (by omega : 1 ≤ t.length+1)).1
    later := q.2
    high := height_cap h S (by omega) }

end Saddle

end OPAC038.Tilt

namespace OPAC038
open Tilt Tilt.Growth Tilt.Sweep Tilt.Saddle Singletons WindowLaw

/-- The unadjusted heights are the rounded analytic ones. The two leading
    heights are then adjusted by the binary construction from Layout. -/
theorem AnalyticHeights (B : ℕ) :
    ∃ u n M t, B ≤ n ∧ ∃ (h : Saddle.threshold ≤ u) (S : Joint (index u) n M)
      (g : Recipe M t), ∃ x y,
        let P := plan g (Saddle.analyticHeights h S.toSampling g)
        Tilt.Layout.Built n P x y ∧ 0 < rank (P.row x y) ∧
        200*(rank (P.row x y))^2 ≤ 129*M ∧
        534*p n ≤ 1000*((columns n).filter (eligible (index u) M)).length ∧
        ∀ f ∈ columns n, eligible (index u) M f = true → Regular (index u) M f := by
  obtain ⟨u,n,M,h,hu,b,S⟩ := cofinal_joint B Saddle.threshold
  obtain ⟨t,g⟩ := recipe (initial hu) S.toSampling
  obtain ⟨x,y,d,_,r,w⟩ := fitted S.toSampling g (Saddle.analyticHeights hu S.toSampling g)
  exact ⟨u,n,M,t,b,hu,S,g,x,y,d,r,w,eligible_mass S,
    fun f hf e => regular h S.toSampling ((mem_columns n f).mp hf) e⟩
end OPAC038
