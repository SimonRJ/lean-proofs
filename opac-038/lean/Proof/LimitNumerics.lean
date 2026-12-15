import Torus

/-! Certified interval arithmetic for the predicted density. -/
noncomputable section
open Real Finset
namespace OPAC038.Limit
namespace Enclosure

private theorem lift_pair {n : ℕ} {a b u v : ℝ}
    (h : a ≤ sqrtTwoAddSeries 0 n ∧ sqrtTwoAddSeries 0 n ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (lo : u^2 ≤ 2+a) (hi : 2+b ≤ v^2) :
    u ≤ sqrtTwoAddSeries 0 (n+1) ∧ sqrtTwoAddSeries 0 (n+1) ≤ v := by
  rw [sqrtTwoAddSeries]
  exact ⟨(Real.le_sqrt hu (add_nonneg (by norm_num) (sqrtTwoAddSeries_zero_nonneg _))).mpr
      (lo.trans (add_le_add_left h.1 _)),
    (Real.sqrt_le_left hv).mpr ((add_le_add_left h.2 _).trans hi)⟩

set_option maxHeartbeats 1200000 in
private theorem chord :
    3.14159265358 ≤ 1048576 * sin (π/1048576) ∧
    1048576 * sin (π/1048576) ≤ 3.14159265359 := by
  have h0 : (0:ℝ) ≤ sqrtTwoAddSeries 0 0 ∧ sqrtTwoAddSeries 0 0 ≤ 0 := by simp
  have h1 := lift_pair (u:=14142135623730950488016887242096980/10000000000000000000000000000000000) (v:=14142135623730950488016887242096981/10000000000000000000000000000000000) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := lift_pair (u:=18477590650225735122563663787935765/10000000000000000000000000000000000) (v:=18477590650225735122563663787935766/10000000000000000000000000000000000) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := lift_pair (u:=19615705608064608982523644722684780/10000000000000000000000000000000000) (v:=19615705608064608982523644722684781/10000000000000000000000000000000000) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := lift_pair (u:=19903694533443937724896739062189598/10000000000000000000000000000000000) (v:=19903694533443937724896739062189599/10000000000000000000000000000000000) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := lift_pair (u:=19975909124103447854295432095182013/10000000000000000000000000000000000) (v:=19975909124103447854295432095182015/10000000000000000000000000000000000) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := lift_pair (u:=19993976373924084402315312993323443/10000000000000000000000000000000000) (v:=19993976373924084402315312993323445/10000000000000000000000000000000000) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := lift_pair (u:=19998494036782890818432929823927664/10000000000000000000000000000000000) (v:=19998494036782890818432929823927665/10000000000000000000000000000000000) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := lift_pair (u:=19999623505652022853139808754571354/10000000000000000000000000000000000) (v:=19999623505652022853139808754571355/10000000000000000000000000000000000) h7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := lift_pair (u:=19999905876191523430231602514002397/10000000000000000000000000000000000) (v:=19999905876191523430231602514002399/10000000000000000000000000000000000) h8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := lift_pair (u:=19999976469034038198580514203430520/10000000000000000000000000000000000) (v:=19999976469034038198580514203430521/10000000000000000000000000000000000) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := lift_pair (u:=19999994117257644383204564354775313/10000000000000000000000000000000000) (v:=19999994117257644383204564354775314/10000000000000000000000000000000000) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := lift_pair (u:=19999998529314357022894629614147757/10000000000000000000000000000000000) (v:=19999998529314357022894629614147758/10000000000000000000000000000000000) h11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := lift_pair (u:=19999999632328585876166938308058194/10000000000000000000000000000000000) (v:=19999999632328585876166938308058195/10000000000000000000000000000000000) h12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 := lift_pair (u:=19999999908082146257819438662792122/10000000000000000000000000000000000) (v:=19999999908082146257819438662792124/10000000000000000000000000000000000) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := lift_pair (u:=19999999977020536551253466155891081/10000000000000000000000000000000000) (v:=19999999977020536551253466155891083/10000000000000000000000000000000000) h14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 := lift_pair (u:=19999999994255134136988279444372835/10000000000000000000000000000000000) (v:=19999999994255134136988279444372836/10000000000000000000000000000000000) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 := lift_pair (u:=19999999998563783534195501917677009/10000000000000000000000000000000000) (v:=19999999998563783534195501917677010/10000000000000000000000000000000000) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 := lift_pair (u:=19999999999640945883545652482955681/10000000000000000000000000000000000) (v:=19999999999640945883545652482955683/10000000000000000000000000000000000) h17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 := sin_pi_over_two_pow_succ 18
  rw [show (2:ℝ)^(18+2) = 1048576 by norm_num] at h19
  have low : 2*3.14159265358/1048576 ≤ √(2-sqrtTwoAddSeries 0 18) := by
    rw [Real.le_sqrt (by norm_num) (sub_nonneg.mpr (sqrtTwoAddSeries_lt_two _).le)]
    linarith only [h18.2]
  have hi : √(2-sqrtTwoAddSeries 0 18) ≤ 2*3.14159265359/1048576 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [h18.1]
  constructor <;> linarith only [low,hi,h19]

theorem pi_bounds : (3.14159265354:ℝ) < π ∧ π < 3.14159265363 := by
  have p : 0 ≤ π/1048576 := by positivity
  have u : π/1048576 ≤ 4/1048576 := by linarith only [Real.pi_le_four]
  have b := Real.sin_bound (x := π/1048576) (by rw [abs_of_nonneg p];linarith only [u])
  rw [abs_of_nonneg p] at b
  have t := pow_le_pow_left₀ p u 3
  have z := pow_le_pow_left₀ p u 4
  have m := pow_nonneg p 3
  constructor <;> linarith only [m,t,z,(abs_le.mp b).1,(abs_le.mp b).2,chord.1,chord.2]

theorem gamma_bounds :
    (0.8208318912:ℝ) < π / √6 * (16/25) ∧ π / √6 * (16/25) < 0.8208318914 := by
  have l : (2.44948974278:ℝ) < √6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h : √6 < (2.44948974279:ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [l,h,pi_bounds.1,pi_bounds.2]

set_option maxHeartbeats 1200000 in
private theorem exp_lower : (0.4400654155:ℝ) < exp (-0.8208318914) := by
  have a := (abs_le.mp (Real.exp_bound (x:=-0.8208318914) (by rw [abs_of_nonpos (by norm_num)]; norm_num)
    (n:=14) (by decide))).1
  rw [abs_of_nonpos (by norm_num)] at a
  norm_num [Finset.sum_range_succ,Nat.factorial] at a ⊢
  linarith only [a]

set_option maxHeartbeats 1200000 in
private theorem exp_upper : exp (-0.8208318912) < (0.4400654157:ℝ) := by
  have a := (abs_le.mp (Real.exp_bound (x:=-0.8208318912) (by rw [abs_of_nonpos (by norm_num)]; norm_num)
    (n:=14) (by decide))).2
  rw [abs_of_nonpos (by norm_num)] at a
  norm_num [Finset.sum_range_succ,Nat.factorial] at a ⊢
  linarith only [a]

theorem percentage :
    (55.99345843:ℝ) < 100*(1-exp (-(π / √6 * (16/25)))) ∧
    100*(1-exp (-(π / √6 * (16/25)))) < (55.99345845:ℝ) := by
  have a := exp_lower.trans (Real.exp_lt_exp.mpr (neg_lt_neg gamma_bounds.2))
  have b := (Real.exp_lt_exp.mpr (neg_lt_neg gamma_bounds.1)).trans exp_upper
  constructor <;> linarith only [a,b]

#print axioms pi_bounds
#print axioms gamma_bounds
#print axioms percentage
end Enclosure
end OPAC038.Limit
