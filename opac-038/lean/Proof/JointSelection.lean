import ArcComparison
import CofinalProfiles

/-!
A single exceptional set for the scale, coarse, and fine angular tests.
The gain bound holds simultaneously for all admissible radii, cutoffs and phases.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Sweep
open Arc Comparison

def index (u : ℕ) := 4096*u
def start (u : ℕ) := 2^u
def reach (d : ℕ) := 2^(6*d)
def lowerExp (d : ℕ) := 5*d+d/2
def radii (d : ℕ) (q : ℝ) : Prop :=
  1 ≤ (2:ℝ)^(lowerExp d)*(1-q) ∧ (2:ℝ)^(2*d)*(1-q) ≤ 1

variable {u d L N K : ℕ} {q : ℝ}

theorem count (h : 1 ≤ N) :
    8000*(Fintype.card (TestId N)+1) ≤ 2^52*N^7 := by
  simp only [TestId,Points,Chord.Grid,Chord.Side,mesh,Fintype.card_prod,Fintype.card_fin]
  have e := Nat.pow_le_pow_right (by omega : 0<N) (by decide : 4 ≤ 7)
  have a := Nat.le_self_pow (by decide : 7≠0) N
  nlinarith only [e,a,h]

theorem size_expr (d : ℕ) : width d = 2^(3+16*d) := by
  rw [width,scale,← pow_mul,show 8*d*2 = 16*d by ring,pow_add]
  rfl

theorem budget_le (d : ℕ) : budget (TestId (width d)) ≤ 73+112*(d:ℝ) := by
  have h : 1 ≤ width d := by rw [size_expr];exact Nat.pow_pos (by decide)
  have b : (8000:ℝ)*(Fintype.card (TestId (width d))+1:ℝ) ≤ 2^52*(width d:ℝ)^7 :=
    by exact_mod_cast count h
  unfold budget
  apply le_trans (log_le_log (by positivity) b)
  rw [size_expr]
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  have t : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [t,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) d)]

theorem budget_room (h : 64 ≤ u) : 8000000*(73+112*index u) ≤ start u := by
  unfold index start
  induction u,h using Nat.le_induction with
  | base => norm_num
  | succ u h ih => rw [pow_succ];omega

theorem sufficient (h : 64 ≤ u) :
    100000 ≤ start u ∧ 8000000*budget (TestId (width (index u))) ≤ (start u:ℝ) := by
  have e := budget_room h
  have c : (8000000:ℝ)*(73+112*index u) ≤ start u := by exact_mod_cast e
  exact ⟨by omega,by linarith only [c,budget_le (index u)]⟩

theorem pow_mono (a b : ℕ) (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem conditions (h : 64 ≤ u) (hq : radii (index u) q) (hk : reach (index u) ≤ K) :
    Comparison.window (start u) K q := by
  let d := index u
  have hd : 64 ≤ d := by unfold d index;omega
  obtain ⟨v,w⟩ := hq
  change 1 ≤ (2:ℝ)^(lowerExp d)*(1-q) at v
  change (2:ℝ)^(2*d)*(1-q) ≤ 1 at w
  have pos : 0 < 1-q := pos_of_mul_pos_right (zero_lt_one.trans_le v)
    (by positivity : 0 ≤ (2:ℝ)^(lowerExp d))
  have qh : 1/2 ≤ q := by
    have b := mul_le_mul_of_nonneg_right (pow_mono 1 (2*d) (by omega)) pos.le
    norm_num at b
    linarith only [b,w]
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have e : 6400*(2:ℝ)^(lowerExp d) ≤ K := by
      calc
        _ ≤ 2^13 * (2:ℝ)^(lowerExp d) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := (pow_add _ 13 (lowerExp d)).symm
        _ ≤ (2:ℝ)^(6*d) := pow_mono _ _ (by unfold lowerExp;omega)
        _ ≤ _ := by exact_mod_cast hk
    linarith only [v,mul_le_mul_of_nonneg_right e pos.le]
  · have y : 1 + 16*(start u:ℝ)^2 ≤ (2:ℝ)^(5+u*2) := by
      unfold start
      push_cast
      rw [pow_add,pow_mul]
      have e := one_le_pow₀ (n:=u) (by norm_num : (1:ℝ) ≤ 2)
      nlinarith only [e]
    have a : 2*(1+16*(start u:ℝ)^2)^400 ≤ ((2:ℝ)^(2*d))^2 := by
      calc
        _ ≤ 2*((2:ℝ)^(5+u*2))^400 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y 400) (by norm_num)
        _ = (2:ℝ)^(1+(5+u*2)*400) := by rw [pow_add _ 1,pow_one,pow_mul _ (5+u*2)]
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_mono _ _ (by unfold d index;omega)
    apply (le_div_iff₀ (by positivity : 0 < (1-q)^2)).mpr
    have b := pow_le_pow_left₀ (by positivity) w 2
    rw [mul_pow,one_pow] at b
    refine le_trans ?_ qh
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right a (sq_nonneg (1-q))).trans b

open Singletons
theorem wide2 (h : 1000000 ≤ L) (size : N = 8*L^2) :
    ((N:ℝ)+2)*exp (-(L:ℝ)/16) ≤ 1/4 := by
  have hh : (1000000:ℝ) ≤ L := by exact_mod_cast h
  have v : (N:ℝ)=8*(L:ℝ)^2 := by exact_mod_cast size
  have power : (L/64:ℝ)^4 ≤ exp ((L:ℝ)/16) := by
    have g := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ L/64)
      (show (L/64:ℝ) ≤ exp ((L:ℝ)/64) by linarith [add_one_le_exp ((L:ℝ)/64)]) 4
    rw [← exp_nat_mul] at g
    norm_num at g
    rwa [show (L:ℝ)/16=4*((L:ℝ)/64) by ring]
  have u := pow_le_pow_left₀ (by norm_num) hh 2
  have t := mul_le_mul_of_nonneg_right u (sq_nonneg (L:ℝ))
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [v,power,t,u]


theorem between2 {K : ℕ} (h : 2 ≤ L) (half : L = 2*K) (size : N = 8*L^2)
    (small : ((N:ℝ)+2)*exp (-(L:ℝ)/16) ≤ 1/4)
    (bad : (ℕ → ℕ) → Bool)
    (rare : (∑ x ∈ Finset.univ.filter (fun x : Box N => bad (decode x) = true),
      law L x) ≤ 1/2000) :
    ∃ n, band L n ∧ 1000*((columns n).filter bad).length ≤ p n := by
  have lo := disintegrate size (fun _ => true)
  simp only [List.filter_true, and_true] at lo
  have sp : 3/4 ≤ ∑ n ∈ degrees L, (p n : ℝ) * (Z L N * exp (-((n:ℝ)/L))) := by
    unfold p
    rw [lo]
    exact le_trans (by linarith only [small] :
      3/4 ≤ 1-((N:ℝ)+2)*exp (-(L:ℝ)/16)) (band_mass h half size)
  have up := disintegrate size bad
  by_contra! contra
  have c : (∑ n ∈ degrees L, (p n : ℝ) * (Z L N * exp (-((n:ℝ)/L)))) ≤
      1000 * (∑ n ∈ degrees L, (((columns n).filter bad).length:ℝ) *
        (Z L N * exp (-((n:ℝ)/L)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    simp only [degrees,mem_filter,mem_range] at hn
    have e := (contra n (show band L n by unfold band;omega)).le
    rw [← mul_assoc (1000:ℝ)]
    exact mul_le_mul_of_nonneg_right (show (p n:ℝ) ≤ 1000*(((columns n).filter bad).length:ℝ) by exact_mod_cast e)
      (mul_nonneg (Z_nonneg (by omega : 0<L) N) (exp_pos _).le)
  rw [up] at c
  have a := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.univ.filter (fun x : Box N => inRange L x = true ∧ bad (decode x) = true)) ⊆
      Finset.univ.filter (fun x : Box N => bad (decode x) = true) by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩)
    (fun x _ _ => law_nonneg (by omega : 0<L) x)
  linarith only [c,a,sp,rare]


def reject (d : ℕ) (f : ℕ → ℕ) :=
  lost d f || fails (scale d) (vector (width d)) f

theorem joint_tail (d : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Box (width d) => reject d (decode x) = true),
      law (scale d) x ≤ 1/2000 := by
  have hl : 0 < scale d := by unfold scale;positivity
  have a := multiple_tests hl (family (Chord.weights (scale d) (width d)))
    (legal _ Chord.weights_bound)
  have b := multiple_tests hl (vector (width d)) vector_bound
  refine le_trans ?_ ((add_le_add a b).trans (by norm_num : (1:ℝ)/4000+1/4000 ≤ 1/2000))
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have := law_nonneg hl x
  unfold reject lost
  split_ifs <;> first | linarith | simp_all

open PartitionTail Reduction

structure Joint (d n M : ℕ) : Prop extends Sampling d n M where
  both : 1000*((columns n).filter (reject d)).length ≤ p n

theorem sample_joint (d : ℕ) (h : 64 ≤ d) :
    ∃ n M, Joint d n M := by
  obtain ⟨a,b⟩ := scale_big h
  have z : 1000000 ≤ scale d := by unfold threshold PartitionTail.slack at a;omega
  have half : scale d = 2 * 2^(8*d-1) := by
    rw [scale,← pow_succ', Nat.sub_add_cancel (by omega : 1≤8*d)]
  have size : width d = 8*(scale d)^2 := rfl
  obtain ⟨n,u,v⟩ := between2 (by omega : 2 ≤ scale d) half size
    (wide2 z size) (reject d) (joint_tail d)
  obtain ⟨M,f,g⟩ := nearest n
  obtain ⟨i,j,k⟩ := square_bounds a u f g
  have m := Typical.filter_le (columns n) (lost d) (reject d)
    (by intro x _ t; simp [reject,t])
  exact ⟨n,M,⟨h,u,j,k,i,f,g,(Nat.mul_le_mul_left 1000 m).trans v⟩,v⟩

variable {n M : ℕ} {f : ℕ → ℕ}
def eligible (d M : ℕ) (f : ℕ → ℕ) := Singletons.window (cut M) f && !reject d f

theorem eligible_mass (S : Joint d n M) :
    534*p n ≤ 1000*((columns n).filter (eligible d M)).length := by
  have u := singleton_mass M n S.large S.lowerSquare S.upperSquare
  have v := Typical.union (columns n) (Singletons.window (cut M)) (reject d)
    (eligible d M) (by intro f _ w g; simp [eligible,w,g])
  have t := S.both
  omega

theorem cofinal_joint (B A : ℕ) :
    ∃ u n M, 64 ≤ u ∧ A ≤ u ∧ B ≤ n ∧ Joint (index u) n M := by
  let u := 64+A+B
  have e : 64 ≤ index u ∧ 16*B ≤ index u := by unfold index u; omega
  obtain ⟨n,M,S⟩ := sample_joint (index u) e.1
  have v := S.banded.1
  have t := (scale_big S.big).2
  have z := Nat.le_self_pow (by decide : 2 ≠ 0) (scale (index u))
  exact ⟨u,n,M,by unfold u;omega,by unfold u;omega,by omega,S⟩

theorem fit (h : 64 ≤ u) :
    start u ≤ reach (index u) ∧ 1000*reach (index u) ≤ scale (index u) := by
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by unfold index; omega : u ≤ 6*index u)
  · have e := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold index; omega : 10+6*index u ≤ 8*index u)
    rw [pow_add] at e
    unfold scale reach
    omega

theorem across (h : 64 ≤ u) (z : C) (hq : radii (index u) q)
    (hk : reach (index u) ≤ K) (hK : 1000*K ≤ scale (index u))
    (g : reject (index u) f = false) :
    98/100 * Kernel.gain z q * scale (index u) ≤ chargeSum z q f K := by
  have t := Nat.le_self_pow (by decide : 2 ≠ 0) (scale (index u))
  have hn : K ≤ width (index u) := by unfold width;omega
  obtain ⟨m,b⟩ := sufficient h
  simp only [reject,Bool.or_eq_false_iff] at g
  exact sharp z (by unfold scale;positivity) m ((fit h).1.trans hk) hn hK
    (conditions h hq hk) b ((no_fail _ _).mp g.2)

end Sweep

end OPAC038.Tilt
