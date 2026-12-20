import Chord

/-!
# An unconditional cofinal event

L = 2^(8d) is the geometric scale and M is the nearest integer to √n.
They are comparable here. The sharper identification L ~ M/α and the
contour estimates do not follow merely from comparability.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons
variable {N L : ℕ}

open Chord PartitionTail Reduction

def scale (d : ℕ) := 2^(8*d)
def width (d : ℕ) := 8*(scale d)^2
def lost (d : ℕ) := fails (scale d) (family (weights (scale d) (width d)))

theorem count_tests (h : 1 ≤ L) (size : N = 8*L^2) :
    8000*(Fintype.card (Index (Ix L) N)+1) ≤ 2^40*L^3 := by
  simp only [Index,Ix,Grid,Side,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_option,size]
  have a := Nat.le_self_pow (by decide : 2 ≠ 0) L
  have b := Nat.pow_le_pow_right (by omega : 0<L) (by decide : 2 ≤ 3)
  nlinarith only [h,a,b]

theorem log_bound {d : ℕ} (h : 0 < L) (size : N = 8*L^2) (e : L = scale d) :
    budget (Index (Ix L) N) ≤ 40+24*(d:ℝ) := by
  have a : (8000:ℝ)*(Fintype.card (Index (Ix L) N)+1:ℝ) ≤ 2^40*(L:ℝ)^3 :=
    by exact_mod_cast count_tests h size
  unfold budget
  apply le_trans (log_le_log (by positivity) a)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow,
      show (L:ℝ)=(2:ℝ)^(8*d) by rw [e,scale];norm_cast,log_pow]
  push_cast
  have b : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [b,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) d)]

theorem amp_floor : (1:ℝ)/1024 ≤ amp := by
  have e : exp 1 ≤ 3 := by
    have q := abs_le.mp (abs_exp_sub_one_sub_id_le (by norm_num : |(1:ℝ)|≤1))
    linarith
  have u := pow_le_pow_left₀ (exp_pos _).le e 4
  rw [← exp_nat_mul] at u
  norm_num at u
  unfold amp
  rw [exp_neg,← one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem adequate (d : ℕ) (h : 64 ≤ d) :
    (80+48*d)*1024^2 ≤ 2^d := by
  induction d,h using Nat.le_induction with
  | base => norm_num
  | succ d h ih => rw [pow_succ]; omega

theorem enough_scale {d s : ℕ} (h : 64 ≤ d) (hs : 2^d ≤ s) :
    2 * budget (Index (Ix (scale d)) (width d)) ≤ (s:ℝ)*amp^2 := by
  have a := (adequate d h).trans hs
  have v : (80+48*(d:ℝ))*1024^2 ≤ (s:ℝ) := by exact_mod_cast a
  have w := pow_le_pow_left₀ (by norm_num) amp_floor 2
  have b := log_bound (d:=d) (L:=scale d) (N:=width d) (by unfold scale;positivity) rfl rfl
  linarith only [b,v,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) s)]

theorem scale_big {d : ℕ} (h : 64 ≤ d) :
    16*threshold ≤ scale d ∧ d < scale d := by
  have a : 2^64 ≤ scale d := Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ 8*d)
  have b : 16*threshold ≤ 2^64 := by unfold threshold PartitionTail.slack; decide
  exact ⟨b.trans a,(Nat.lt_two_pow_self (n:=d)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : d≤8*d))⟩

theorem nearest (n : ℕ) : ∃ M : ℕ, M*M ≤ n+M ∧ n ≤ M*M+M := by
  let m := n.sqrt
  have a := Nat.sqrt_le n
  have b := Nat.lt_succ_sqrt n
  change m*m ≤ n at a
  change n < (m+1)*(m+1) at b
  rw [Nat.add_mul, Nat.mul_add,Nat.one_mul,Nat.mul_one] at b
  by_cases e : n ≤ m*m+m
  · exact ⟨m,by omega,e⟩
  · refine ⟨m+1,?_,?_⟩ <;>
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] <;> omega

theorem square_bounds {n M : ℕ} (big : 16*threshold ≤ L) (v : band L n)
    (a : M*M ≤ n+M) (b : n ≤ M*M+M) :
    threshold ≤ M ∧ L ≤ 5*M ∧ M ≤ 4*L := by
  have hL : 100 ≤ L := by unfold threshold PartitionTail.slack at big;omega
  obtain ⟨x,y⟩ := v
  have z : L ≤ 4*(M+1) := by
    by_contra! t
    nlinarith only [Nat.mul_self_le_mul_self t.le,x,b]
  have lo : L ≤ 5*M := by omega
  have hi : M ≤ 4*L := by
    by_contra! t
    have s : 0 ≤ M*(M-(4*L+1)) := Nat.zero_le _
    have e := Nat.mul_le_mul_right M (show 4*L+1 ≤ M by omega)
    have f := Nat.mul_le_mul_left (4*L) (show 4*L ≤ M by omega)
    nlinarith only [a,y,e,f,hL]
  exact ⟨by omega,lo,hi⟩

structure Sampling (d n M : ℕ) : Prop where
  big : 64 ≤ d
  banded : band (scale d) n
  scaleLower : scale d ≤ 5*M
  scaleUpper : M ≤ 4*scale d
  large : threshold ≤ M
  lowerSquare : M*M ≤ n+M
  upperSquare : n ≤ M*M+M
  scarce : 1000*((columns n).filter (lost d)).length ≤ p n

theorem sample (d : ℕ) (h : 64 ≤ d) :
    ∃ n M, Sampling d n M := by
  obtain ⟨a,b⟩ := scale_big h
  have z : 1000000 ≤ scale d := by unfold threshold PartitionTail.slack at a;omega
  have half : scale d = 2 * 2^(8*d-1) := by
    rw [scale,← pow_succ', Nat.sub_add_cancel (by omega : 1≤8*d)]
  obtain ⟨n,u,v⟩ := selected z half (show width d = 8*(scale d)^2 from rfl)
    _ weights_bound
  obtain ⟨M,f,g⟩ := nearest n
  obtain ⟨i,j,k⟩ := square_bounds a u f g
  exact ⟨n,M,h,u,j,k,i,f,g,v⟩

theorem arbitrarily_large (B : ℕ) : ∃ d n M, B ≤ n ∧ Sampling d n M := by
  obtain ⟨n,M,S⟩ := sample (64+16*B) (by omega)
  have v := S.banded.1
  have t := (scale_big S.big).2
  have z := Nat.le_self_pow (by decide : 2 ≠ 0) (scale (64+16*B))
  exact ⟨_,n,M,by omega,S⟩

def factor (d : ℕ) : ℝ := 81+48*(d:ℝ)

structure Estimates (d : ℕ) (f : ℕ → ℕ) : Prop where
  cap : ∀ k : ℕ, (k:ℝ)*f k ≤ (scale d:ℝ)*(1+factor d)
  absent : ∀ k : ℕ, (scale d:ℝ)*(1+factor d)<k → f k = 0
  abel : ∀ j : ℕ, 0 < j → j ≤ width d →
    |(weight j f : ℝ) - j*(scale d:ℝ)| ≤
      (scale d:ℝ)*√(j:ℝ)*factor d + (j:ℝ)^2
  exactCenter : ∀ j : ℕ, 0 < j → j ≤ width d →
    |(weight j f : ℝ) - scale d*partialMean (scale d) j| ≤
      (scale d:ℝ)*√(j:ℝ)*factor d
  angular : ∀ (z : Chord.Circle) (s : ℕ), 2^d ≤ s → s ≤ scale d →
    amp*scale d*(level s z.val)^2 ≤ 131072 *
      ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2

variable {d n M : ℕ}

theorem estimates (S : Sampling d n M) (f : ℕ → ℕ)
    (prof : Profile n f) (good : lost d f = false) : Estimates d f := by
  have pass := (no_fail (L:=scale d) (family (weights (scale d) (width d))) f).mp good
  have hL : 0 < scale d := by unfold scale; positivity
  have hn : n ≤ width d := S.banded.2
  have z : slack (Ix (scale d)) (width d) ≤ factor d := by
    unfold slack factor
    linarith only [log_bound (L:=scale d) (N:=width d) (d:=d) hL rfl rfl]
  have t : (scale d:ℝ)*(1+slack (Ix (scale d)) (width d)) ≤ (scale d:ℝ)*(1+factor d) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨fun k => (cycle_cap hL pass prof hn k).trans t,
    fun k hk => cap_support hL pass prof hn k (t.trans_lt hk),?_,?_,?_⟩
  · intro j p q
    exact (abel_pass hL pass p q).trans
      (add_le_add (mul_le_mul_of_nonneg_left z (by positivity)) le_rfl)
  · intro j p q
    exact (prefix_pass hL pass p q).trans (mul_le_mul_of_nonneg_left z (by positivity))
  · intro z' s hs hi
    have v : 4*scale d ≤ width d := by
      unfold width
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (scale d)
      omega
    exact Chord.angular hL v f pass z' s (lt_of_lt_of_le (by positivity) hs)
      hi (enough_scale S.big hs)

def retained (d M : ℕ) (f : ℕ → ℕ) := window (cut M) f && !lost d f

theorem retained_mass (S : Sampling d n M) :
    534*p n ≤ 1000*((columns n).filter (retained d M)).length := by
  have u := singleton_mass M n S.large S.lowerSquare S.upperSquare
  have v := Typical.union (columns n) (window (cut M)) (lost d)
    (retained d M) (by intro f _ w g; simp [retained,w,g])
  have t := S.scarce
  omega

theorem cofinal_estimates (B : ℕ) :
    ∃ d n M, B ≤ n ∧ Sampling d n M ∧
      534*p n ≤ 1000*((columns n).filter (retained d M)).length ∧
      ∀ f ∈ columns n, retained d M f = true →
        (1 ≤ f 1 ∧ f 1 ≤ cut M) ∧ Estimates d f := by
  obtain ⟨d,n,M,b,S⟩ := arbitrarily_large B
  refine ⟨d,n,M,b,S,retained_mass S,?_⟩
  intro f hf g
  simp only [retained,window,Bool.and_eq_true,Bool.not_eq_true', decide_eq_true_eq] at g
  exact ⟨g.1,estimates S f ((mem_columns n f).mp hf) g.2⟩

end OPAC038.Tilt
