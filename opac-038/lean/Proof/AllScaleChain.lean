import AllScaleDefinition
/-! First crossing, deterministic overshoot, and rank limit for all degrees. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}


theorem finish {R : ℕ} (h : Ready γ n) (p : 0 < R) : ∃ t, Chain γ n R t := by
  by_cases a : goal γ n ≤ (R:ℝ)
  · exact ⟨[],.stop _ a⟩
  let j := ⌈v n*R⌉₊
  have jpos : 0 < j := Nat.ceil_pos.mpr (mul_pos h.step_pos (by positivity))
  have b : R < ⌈goal γ n⌉₊ := Nat.lt_ceil.mpr (lt_of_not_ge a)
  obtain ⟨t,u⟩ := finish (R:=R+j) h (show 0 < R+j by omega)
  exact ⟨j :: t,.more _ _ (lt_of_not_ge a) u⟩
termination_by ⌈goal γ n⌉₊ - R
decreasing_by omega

theorem B_bounds (h : Ready γ n) :
    B n % 2 = 1 ∧ (B n:ℝ) - 1 < v n * N n ∧ v n * N n ≤ (B n:ℝ)+1 :=
  odd_bounds (mul_pos h.step_pos (by unfold N;positivity : 0 < (N n:ℝ)))

theorem enough (h : Ready γ n) (wide : N n ≤ R) : 2 ≤ v n * R := by
  have k : 2 * U n ≤ (R:ℝ) := h.N_big.trans (by exact_mod_cast wide)
  have z := mul_le_mul_of_nonneg_left k h.step_pos.le
  linarith only [z,h.scale]

theorem jump (h : Ready γ n) (wide : N n ≤ R) (pre : (R:ℝ) < goal γ n)
    (round : (b:ℝ)-1 < v n*R) :
    (↑(R+b):ℝ) ≤ (1+2*v n)*goal γ n := by
  rw [Nat.cast_add]
  have a := mul_le_mul_of_nonneg_left pre.le h.step_pos.le
  linarith only [enough h wide,round,a,pre]

theorem Chain.bound (h : Ready γ n) (q : Chain γ n R t)
    (lo : N n ≤ R) (hi : (R:ℝ) ≤ (1+2*v n)*goal γ n) :
    goal γ n ≤ (↑(R+t.sum):ℝ) ∧ (↑(R+t.sum):ℝ) ≤ (1+2*v n)*goal γ n := by
  induction q with
  | stop p e => simpa using And.intro e hi
  | more p t pre rest ih =>
    have a := h.step_pos
    have j := jump (b:=⌈v n*p⌉₊) h lo pre
      (by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ v n * p)])
    rw [List.sum_cons,← Nat.add_assoc]
    exact ih (by omega) j

theorem rank_bounds (h : Ready γ n) (p : Chain γ n (N n+B n) t) :
    goal γ n ≤ (↑(N n+B n+t.sum):ℝ) ∧
    (↑(N n+B n+t.sum):ℝ) ≤ (1+2*v n)*goal γ n :=
  p.bound h (by omega) (jump h le_rfl h.start (B_bounds h).2.1)

theorem upper_root (h : Ready γ n) (p : Chain γ n (N n+B n) t) :
    (↑(N n+B n+t.sum):ℝ) ≤ √(M n) := by
  have le := mul_le_mul_of_nonneg_left (c_lt h.small).le h.step_pos.le
  have w : (1+2*v n)*c γ ≤ 1 := by linarith only [h.below,le]
  refine (rank_bounds h p).2.trans ?_
  rw [goal,← mul_assoc]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) w

theorem chain_rank {x y : ℕ} :
    rank (Fit.shape (N n) (B n) x y (expand (rest n t))) = N n+B n+t.sum := by
  simp only [rank,Fit.shape,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,rest_length]
  omega

theorem fitted_rank {row : List ℕ} (h : Ready γ n) (q : Constructed γ n row) :
    γ/alpha ≤ (rank row:ℝ)^2 / M n ∧
    (rank row:ℝ)^2 / M n ≤ (1+2*v n)^2 * (γ/alpha) := by
  obtain ⟨_,t,p,x,y,_,_,rfl,_⟩ := q
  rw [chain_rank,le_div_iff₀ h.mass,div_le_iff₀ h.mass]
  have u : goal γ n ^ 2 = γ/alpha * M n := by
    rw [goal,mul_pow,c,sq_sqrt (div_nonneg h.pos.le (by linarith only [alpha_bounds.1])),
      sq_sqrt h.mass.le]
  obtain ⟨l,r⟩ := rank_bounds h p
  rw [mul_assoc,← u,← mul_pow]
  exact ⟨pow_le_pow_left₀ (mul_pos (c_pos h.pos) (Real.sqrt_pos.2 h.mass)).le l _,
    pow_le_pow_left₀ (by positivity) r _⟩

theorem rank_asymptotic {row : ℕ → List ℕ} (hγ : 0 < γ) (h1 : γ < 1)
    (h : ∀ᶠ n in atTop, Constructed γ n (row n)) :
    Tendsto (fun n => (rank (row n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ/alpha)) := by
  have y : Tendsto (fun n => (1+2*v n)^2 * (γ/alpha)) atTop (𝓝 (γ/alpha)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ)) |>.add
      (tendsto_const_nhds (x:=(2:ℝ)) |>.mul v_small)).pow 2).mul
      (tendsto_const_nhds (x:=γ/alpha))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
  · filter_upwards [ready hγ h1,h] with n a b
    exact (fitted_rank a b).1
  · filter_upwards [ready hγ h1,h] with n a b
    exact (fitted_rank a b).2

#print axioms finish
#print axioms rank_asymptotic
end OPAC038.AllScale
