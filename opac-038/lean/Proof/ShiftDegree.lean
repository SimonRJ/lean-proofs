import ShiftScale

/-!
# Paying for recentering on the fitted row

The high-band degree and the number of boxes in the leading block are
both close to n. This bounds what is left of the exponential rescaling
after multiplying by the Laurent monomial of that block.
-/
noncomputable section
open Real Finset
namespace OPAC038.Shift
open Tilt Tilt.Sweep Tilt.Moments Tilt.Growth Tilt.Layout Outlier
variable {d n M u x y : ℕ} {L : List ℕ} {f : ℕ → ℕ} {H : ℝ}

theorem degree_identity (S : Sampling d n M) (hf : Profile n f) (e : Estimates d f) :
    bandDegree d (standard M) f = (n:ℝ) - weight (standard M) f := by
  have full : weight (cutoff d) f = n := by
    have eq := hf.2.2
    unfold weight at *
    rcases le_total n (cutoff d) with hn|hn
    · rw [Divisor.extend _ hn (by intro i hi;rw [hf.2.1 i hi,mul_zero])]
      exact eq
    · rw [Divisor.extend _ hn (by intro i hi;rw [outside e i hi,mul_zero])] at eq
      exact eq
  have c : standard M ≤ cutoff d := by
    have := (cutoffs S (standard_range (big_M S))).2
    have := Outlier.room S.big
    omega
  rw [← full,weight_eq,weight_eq,bandDegree,Outlier.band,← Finset.sum_Ico_add',
    ← Finset.sum_Ico_eq_sub _ c]
  apply sum_congr rfl
  intro k _
  push_cast
  ring

theorem twelve (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) :
    Saddle.T M ^ 12 ≤ (M:ℝ)^((1:ℝ)/10) := by
  have m : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by have := big_M S;omega)
  have hl := Saddle.large h S
  have p : 0 < Saddle.T M := by linarith
  have w : Saddle.T M ≤ exp (Saddle.T M/120) := by
    have z := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ Saddle.T M/240)
      (show Saddle.T M/240 ≤ exp (Saddle.T M/240) by linarith [add_one_le_exp (Saddle.T M/240)]) 2
    rw [← exp_nat_mul] at z
    norm_num at z
    rw [show 2*(Saddle.T M/240) = Saddle.T M/120 by ring] at z
    linarith only [z,mul_le_mul_of_nonneg_right hl p.le,p]
  have v := pow_le_pow_left₀ p.le w 12
  rw [← exp_nat_mul] at v
  rw [rpow_def_of_pos m]
  rwa [show log (M:ℝ)*(1/10) = ↑(12:ℕ)*(Saddle.T M/120) by unfold Saddle.T;push_cast;ring]

theorem degree_low (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (e : Estimates (index u) f) :
    (weight (standard M) f:ℝ) ≤ (M:ℝ)^2/(Saddle.T M)^6 := by
  have m : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by have := big_M S;omega)
  have mp : 0 < (M:ℝ) := by linarith
  have hl := Saddle.large h S
  have p : 0 < Saddle.T M := by linarith
  obtain ⟨a,b⟩ := cutoffs S (standard_range (big_M S))
  have c : 2^(index u) ≤ standard M :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : index u ≤ 6*index u)).trans a
  have j : standard M ≤ cutoff (index u) := by have := Outlier.room S.big;omega
  have z := low_mass S.big e c (j.trans (range_cut S.big).2)
  have w : (weight (standard M) f:ℝ) ≤ 10*(M:ℝ)*standard M := by
    exact_mod_cast (z.trans (Nat.mul_le_mul_right _ (show 2*scale (index u) ≤ 10*M by
      have := S.scaleLower;omega)))
  have v : 10*(Saddle.T M)^6 ≤ (M:ℝ)^((1:ℝ)/10) := by
    apply le_trans _ (twelve h S)
    have c1 : 10 ≤ Saddle.T M^6 := (by norm_num : (10:ℝ) ≤ (10000^3)^6).trans
      (pow_le_pow_left₀ (by norm_num) hl 6)
    linarith only [mul_le_mul_of_nonneg_right c1 (pow_nonneg p.le 6)]
  have a1 : (standard M:ℝ) ≤ (M:ℝ)^((17:ℝ)/20) := Nat.floor_le (by positivity)
  have a2 := mul_le_mul a1 v (by positivity) (by positivity)
  rw [← Real.rpow_add mp] at a2
  have a3 : (standard M:ℝ) * (10*(Saddle.T M)^6) ≤ M := a2.trans
    ((Real.rpow_le_rpow_of_exponent_le m (by norm_num : (17:ℝ)/20 + 1/10 ≤ 1)).trans
      (Real.rpow_one _).le)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a3 mp.le,
    mul_le_mul_of_nonneg_right w (pow_nonneg p.le 6)]

/-- All blocks after the first have height at most H + 2^k, including
    the adjusted second height. The one extra box is counted explicitly. -/
theorem row_tail {P : Plan M} (B : Built n P x y) :
    0 ≤ (n:ℝ) - ((2^P.k:ℕ):ℝ)*x ∧
    (n:ℝ) - ((2^P.k:ℕ):ℝ)*x ≤ (P.H:ℝ)*√(M:ℝ) + M + 1 := by
  have eq := B.valid.1
  rw [Plan.row,Fit.shape,List.sum_append,Fit.join,Fit.join,List.sum_singleton] at eq
  have b : 2^P.k*x ≤ n := by omega
  have len : lengthOf P.k P.b P.rest ≤ M.sqrt := Nat.le_sqrt.mpr P.upper
  unfold lengthOf at len
  have l : P.b + (expand P.rest).length ≤ M.sqrt := by
    rw [Nat.add_assoc] at len
    exact (Nat.le_add_left _ _).trans len
  have z := Nat.mul_le_mul_right P.H l
  rw [Nat.add_mul] at z
  have yy := Nat.mul_le_mul_left P.b B.adjustment.2.le
  rw [Nat.mul_add] at yy
  have square := (Nat.mul_le_mul (show P.b ≤ M.sqrt by omega)
    (show 2^P.k ≤ M.sqrt by omega)).trans (Nat.sqrt_le M)
  have e : n ≤ 2^P.k*x + M.sqrt*P.H + M + 1 := by
    have := sum_cap _ _ P.later
    omega
  have v : (M.sqrt:ℝ) ≤ √(M:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le M
  refine ⟨sub_nonneg.mpr (by exact_mod_cast b),?_⟩
  have a : (n:ℝ) ≤ ((2^P.k:ℕ):ℝ)*x + (M.sqrt:ℝ)*P.H + M + 1 := by exact_mod_cast e
  linarith only [a,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) P.H)]

theorem raw_tail (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) {l : ℕ}
    (p : 1 ≤ l) :
    let z := Saddle.rawHeight M l 1 (Saddle.startBlock M) (second M)
    2*z*√(M:ℝ)*(Saddle.T M)^6 ≤ (M:ℝ)^2 := by
  intro z
  have m : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by have := big_M S;omega)
  have mp : 0 < (M:ℝ) := by linarith
  have hl := Saddle.large h S
  have tp : 0 < Saddle.T M := by linarith
  have st := Saddle.initial_step h S
  have pos : 8 ≤ z := Saddle.raw_large st le_rfl p
  have v : z * (Saddle.delta M l 1 * Saddle.startBlock M) ≤ (M:ℝ) :=
    (Saddle.raw_bounds st le_rfl l).2
  have a : 4*Saddle.T M^11 ≤ (M:ℝ)^((1:ℝ)/3) := by
    apply le_trans _ ((twelve h S).trans (Real.rpow_le_rpow_of_exponent_le m (by norm_num)))
    linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ Saddle.T M by linarith)
      (pow_nonneg tp.le 11)]
  have c := mul_le_mul_of_nonneg_right (Saddle.radii m le_rfl p).1 mp.le
  rw [← Real.rpow_add_one mp.ne',show -(2:ℝ)/3 + 1 = 1/3 by norm_num] at c
  have w := (Saddle.first_room h S).2.2
  have r := mul_le_mul_of_nonneg_left (a.trans c)
    (show 0 ≤ z * (Saddle.startBlock M:ℝ) by exact mul_nonneg (by linarith) (by positivity))
  linarith only [r,mul_le_mul_of_nonneg_right v mp.le,
    mul_le_mul_of_nonneg_left w (show 0 ≤ z*Saddle.T M^6 by
      exact mul_nonneg (by linarith) (by positivity))]

theorem degree_tail (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y) :
    0 ≤ (n:ℝ) - (Saddle.startBlock M:ℝ)*x ∧
    (n:ℝ) - (Saddle.startBlock M:ℝ)*x ≤ (M:ℝ)^2/(Saddle.T M)^6 := by
  have m : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by have := big_M S;omega)
  have mp : 0 < (M:ℝ) := by linarith
  have hl := Saddle.large h S
  have tp : 0 < Saddle.T M := by linarith
  have p : 1 ≤ L.length+1 := by omega
  have st := Saddle.initial_step h S
  have v := (abs_le.mp (Saddle.rounded st le_rfl p).2).2
  have w := raw_tail h S p
  have r := (row_tail B).2
  change (n:ℝ) - (Saddle.startBlock M:ℝ)*x ≤
    (Saddle.height M (L.length+1) 1 (Saddle.startBlock M) (second M):ℝ)*√(M:ℝ) + M + 1 at r
  have sm : √(M:ℝ) ≤ (M:ℝ) := by
    rw [sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le m (by norm_num : (1:ℝ)/2 ≤ 1)).trans (rpow_one _).le
  have small : 6*Saddle.T M^6 ≤ (M:ℝ) := by
    have z := (twelve h S).trans ((Real.rpow_le_rpow_of_exponent_le m
      (by norm_num : (1:ℝ)/10 ≤ 1)).trans (rpow_one _).le)
    have c : 6 ≤ Saddle.T M^6 := (by norm_num : (6:ℝ) ≤ (10000^3)^6).trans
      (pow_le_pow_left₀ (by norm_num) hl 6)
    linarith only [z,mul_le_mul_of_nonneg_right c (pow_nonneg tp.le 6)]
  have rr : (n:ℝ) - (Saddle.startBlock M:ℝ)*x ≤
      Saddle.rawHeight M (L.length+1) 1 (Saddle.startBlock M) (second M)*√(M:ℝ) + 3*M := by
    linarith only [r,sm,m,mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg (M:ℝ))]
  refine ⟨(row_tail B).1,?_⟩
  rw [le_div_iff₀ (by positivity)]
  dsimp only at w
  linarith only [w,mul_le_mul_of_nonneg_right rr (pow_nonneg tp.le 6),
    mul_le_mul_of_nonneg_right small mp.le]

theorem degree_error (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Estimates (index u) f) :
    |bandDegree (index u) (standard M) f - (Saddle.startBlock M:ℝ)*x| ≤
      (M:ℝ)^2/(Saddle.T M)^6 := by
  rw [degree_identity S hf e]
  obtain ⟨c,d⟩ := degree_tail h S g B
  exact abs_le.mpr ⟨by linarith only [c,degree_low h S e],
    by linarith only [d,Nat.cast_nonneg (α:=ℝ) (weight (standard M) f)]⟩

variable {I : Finset (Fin (Saddle.startBlock M))}
    {s t a b : Fin (Saddle.startBlock M) → ℝ}

theorem mean_payment (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (pos : 0 < H) (move : Moves I (2*π*radius M H) s t a b) :
    (M:ℝ)*√(M:ℝ) * |avg s - avg t| ≤ (Iᶜ.card:ℝ)*H := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by have := big_M S;omega)
  have pn : 0 < Saddle.startBlock M := by have := (Saddle.first_room h S).1;omega
  have np : 0 < (Saddle.startBlock M:ℝ) := by exact_mod_cast pn
  have z := avg_change pn move.actualRad move.refRad move.keepRad
  apply le_of_mul_le_mul_left _ np
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (M:ℝ)*√(M:ℝ))).trans
  calc
    _ = 4*π/1000000 * ((Saddle.startBlock M:ℝ) * (Iᶜ.card*H)) := by
      unfold radius
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith only [Real.pi_le_four])

theorem degree_payment (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Estimates (index u) f)
    (pos : 0 < H) (move : Moves I (2*π*radius M H) s t a b) :
    |bandDegree (index u) (standard M) f - (Saddle.startBlock M:ℝ)*x| * |avg s - avg t| ≤
      (Iᶜ.card:ℝ) * Saddle.startBlock M * H := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by have := big_M S;omega)
  have hl := Saddle.large h S
  have tp : 0 < Saddle.T M := by linarith
  have z := mean_payment h S pos move
  have w : √(M:ℝ) ≤ (Saddle.startBlock M:ℝ)*Saddle.T M^6 := by
    apply (Saddle.first_room h S).2.2.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ Saddle.T M by linarith)
      (pow_nonneg tp.le 5)]
  apply (mul_le_mul_of_nonneg_right (degree_error h S g B hf e) (abs_nonneg _)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have c := mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg (M:ℝ))
  have eq : √(M:ℝ)*((M:ℝ)*√(M:ℝ)*|avg s - avg t|) = (M:ℝ)^2*|avg s - avg t| := by
    rw [← mul_assoc,mul_left_comm,Real.mul_self_sqrt mp.le,sq]
  rw [eq] at c
  linarith only [c,mul_le_mul_of_nonneg_right w (show 0 ≤ (Iᶜ.card:ℝ)*H by positivity)]

end OPAC038.Shift
