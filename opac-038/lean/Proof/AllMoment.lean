import AllMomentBase
/-! Uniform high-frequency moments from the prefix tests and the
support test alone. The integer scale is independent of the degree. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.AllMoment
open Singletons Moments
variable {ι : Type} [Fintype ι] {L N n K : ℕ} {a : ι → Fin N → ℝ} {f : ℕ → ℕ}

theorem upper (pass : passes L (family a) f) (prof : Profile n f)
    (hn : n ≤ N) (size : (2+slack ι N)^9 ≤ (L:ℝ)) {m : ℕ} (hm : m ≤ 3) :
    empirical m n f ≤ (8*12^m+2)*(L:ℝ)^(m+2) := by
  have hL : 0 < L := by have := (enough size).1; omega
  have p : 0 < (L:ℝ) := by positivity
  have h := slack_one ι N
  let T := ⌈(L:ℝ)*(1+slack ι N)⌉₊
  let j := min n T
  have wt : empirical m n f = empirical m j f := by
    symm
    apply sum_subset (range_mono (min_le_left _ _))
    intro i hi hne
    have b := mem_range.mp hi
    have c := mt mem_range.mpr hne
    have y : T < i+1 := by unfold j at c;omega
    have z := (Nat.le_ceil ((L:ℝ)*(1+slack ι N))).trans_lt
      (show (T:ℝ) < ↑(i+1) by exact_mod_cast y)
    rw [cap_support hL pass prof hn _ z]
    simp
  have jp : (j:ℝ) ≤ L * (2+slack ι N) := calc
    _ ≤ (T:ℝ) := by exact_mod_cast (min_le_right n T)
    _ ≤ L * (2+slack ι N) := by
      have k : (T:ℝ) < L*(1+slack ι N)+1 :=
        Nat.ceil_lt_add_one (by have := zero_le_one.trans h; positivity)
      linarith only [k,show 1 ≤ (L:ℝ) by exact_mod_cast hL]
  rw [wt]
  by_cases hs : j = 0
  · rw [hs,empirical,sum_range_zero];positivity
  have e := (empirical_error pass hL (by omega : 0 < j) ((min_le_left n T).trans hn) m).trans
    (absorb size jp hm)
  linarith only [(abs_le.mp e).2,expected_upper j hL hm]

theorem low (pass : passes L (family a) f) (size : (2+slack ι N)^9 ≤ (L:ℝ))
    (hn : L/128 ≤ N) : 64*weight (L/128) f ≤ L^2 := by
  let r := L/128
  obtain ⟨h,s⟩ := enough size
  have hL : 0 < L := by omega
  have e := (abs_le.mp (prefix_pass hL pass (by unfold r; omega : 0 < r) hn)).2
  have a : slack ι N ≤ √(r:ℝ) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt s))
  have m : partialMean L r ≤ (r:ℝ) := by
    unfold partialMean
    refine le_trans ?_ (show ∑ _ ∈ range r, (1:ℝ) ≤ r by simp)
    exact sum_le_sum fun i _ => (center_bounds (by positivity)).2
  have b := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ L*√(r:ℝ) by positivity)
  rw [mul_assoc (L:ℝ) (√(r:ℝ)) (√(r:ℝ)),Real.mul_self_sqrt (by positivity)] at b
  have u : weight r f ≤ 2*L*r := by
    have w : (weight r f:ℝ) ≤ 2*L*r := by
      linarith only [e,b,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) L)]
    exact_mod_cast w
  have l : 128*r ≤ L := Nat.mul_div_le _ _
  change 64 * weight r f ≤ _
  nlinarith only [Nat.mul_le_mul_left L l,u]

/-- A fixed fraction of the degree stays above L/128. -/
theorem floor (pass : passes L (family a) f) (prof : Profile n f)
    (hn : n ≤ N) (hl : L^2 ≤ 16*n) (size : (2+slack ι N)^9 ≤ (L:ℝ)) (hk : 128*K ≤ L) :
    (L:ℝ)^3 ≤ 4096*(empirical 1 n f - empirical 1 K f) := by
  let r := L/128
  have hL := (enough size).1
  have rn : r ≤ n := by
    have : L ≤ L^2 := by nlinarith
    unfold r
    omega
  have h := low pass size (rn.trans hn)
  have hq : L^2 + 32*weight r f ≤ 32*weight n f := by
    rw [prof.2.2]
    unfold r
    omega
  have q : (L:ℝ)^2 + 32*weight r f ≤ (32:ℝ)*weight n f := by exact_mod_cast hq
  have v : (L:ℝ)*(weight n f - (weight r f:ℝ)) ≤
      128*(empirical 1 n f - empirical 1 r f) := by
    rw [weight_eq,weight_eq]
    unfold empirical
    rw [← sum_range_add_sum_Ico _ rn,add_sub_cancel_left,
        ← sum_range_add_sum_Ico (fun i : ℕ => ((i:ℝ)+1)^(1+1)*f (i+1)) rn,
        add_sub_cancel_left,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have a : (L:ℝ) ≤ 128*((i:ℝ)+1) := by
      have b := (mem_Ico.mp hi).1
      have e : L < (i+1)*128 := (Nat.div_lt_iff_lt_mul (by decide : 0<128)).mp
        (show r < i+1 by omega)
      exact_mod_cast (show L ≤ 128*(i+1) by omega)
    rw [show (1:ℕ)+1=2 by decide,pow_two]
    linarith only [mul_le_mul_of_nonneg_right a (by positivity :
      (0:ℝ) ≤ ((i:ℝ)+1)*f (i+1))]
  have b : empirical 1 K f ≤ empirical 1 r f := by
    have w : K ≤ r := (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr (by omega)
    exact sum_le_sum_of_subset_of_nonneg (range_mono w) (by intros; positivity)
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) L),v,b]

theorem bounds (pass : passes L (family a) f) (prof : Profile n f) (hn : n ≤ N)
    (hl : L^2 ≤ 16*n) (size : (2+slack ι N)^9 ≤ (L:ℝ)) (hk : 128*K ≤ L) :
    (L:ℝ)^3 ≤ 4096*(empirical 1 n f - empirical 1 K f) ∧
    empirical 1 n f - empirical 1 K f ≤ 98*(L:ℝ)^3 ∧
    empirical 3 n f - empirical 3 K f ≤ 13826*(L:ℝ)^5 := by
  have h₂ := upper pass prof hn size (show 1 ≤ 3 by decide)
  have h₄ := upper pass prof hn size (show 3 ≤ 3 by decide)
  norm_num at h₂ h₄
  exact ⟨floor pass prof hn hl size hk,
    (sub_le_self _ (show 0 ≤ empirical 1 K f from sum_nonneg fun _ _ => by positivity)).trans h₂,
    (sub_le_self _ (show 0 ≤ empirical 3 K f from sum_nonneg fun _ _ => by positivity)).trans h₄⟩

#print axioms upper
#print axioms floor
#print axioms bounds
end OPAC038.Tilt.AllMoment
