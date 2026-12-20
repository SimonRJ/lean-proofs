import LimitRatio

/-! The two-sided transition window. All counts give each conjugacy class
    weight one, including classes where the row vanishes. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction

def pct (n v : ℕ) := (v:ℝ) / p n

def negShare (e : ℕ → List ℕ) (n : ℕ) := pct n (negCount n (e n))
def zeroShare (e : ℕ → List ℕ) (n : ℕ) := pct n (zeros n (e n))
def badShare (bad : ℕ → P → Bool) (n : ℕ) := pct n ((columns n).filter (bad n)).length

theorem window_limit (hcum : CumLaw) {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun n => (k n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => pct n ((columns n).filter (window (k n))).length)
      atTop (𝓝 (predicted x)) := by
  have a : Tendsto (fun n : ℕ => ((1:ℕ):ℝ)/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have b : Tendsto (fun n => ((k n+1:ℕ):ℝ)/√n) atTop (𝓝 x) := by
    simpa only [Nat.cast_add,add_div,add_zero] using hk.add a
  have low := moving_ratio hcum (j:=fun _ => 1) a
  rw [mul_zero,neg_zero,exp_zero] at low
  apply (low.sub (moving_ratio hcum (j:=fun n => k n+1) b)).congr'
  filter_upwards [(shift_growth hk).2.1] with n h
  have u := congrArg (fun t : ℕ => (t:ℝ)) (window_mass n (k n) h)
  dsimp only at u
  rw [Nat.cast_add] at u
  unfold pct
  rw [← sub_div,← u, add_sub_cancel_right]

theorem squeeze (hcum : CumLaw)
    {e : ℕ → List ℕ} {bad : ℕ → P → Bool} {l u : ℕ → ℕ} {x : ℝ}
    (hl : Tendsto (fun n => (l n:ℝ)/√n) atTop (𝓝 x))
    (hu : Tendsto (fun n => (u n:ℝ)/√n) atTop (𝓝 x))
    (hb : Tendsto (badShare bad) atTop (𝓝 0))
    (hg : ∀ᶠ n in atTop, (e n).getLast?=some 1 ∧
       ∀ f, Profile n f → bad n f = false → good n (e n) (l n) (u n) f) :
    Tendsto (negShare e) atTop (𝓝 (predicted x)) ∧
    Tendsto (zeroShare e) atTop (𝓝 0) := by
  let win := fun (k : ℕ → ℕ) n => pct n ((columns n).filter (window (k n))).length
  have b : ∀ᶠ n in atTop,
      win l n - badShare bad n ≤ negShare e n ∧
      negShare e n + zeroShare e n ≤ badShare bad n + win u n := by
    filter_upwards [(shift_growth hl).2.1,(shift_growth hu).2.1,hg] with n hn hm h
    obtain ⟨a,c⟩ := WindowLaw.bounds n (e n) (l n) (u n) (bad n) h.1 hn hm h.2
    have a' : ((columns n).filter (window (l n))).length ≤
        ((columns n).filter (bad n)).length + negCount n (e n) := by
      rw [window_count n (l n) hn]
      exact a
    have c' : negCount n (e n) + zeros n (e n) ≤
        ((columns n).filter (bad n)).length + ((columns n).filter (window (u n))).length := by
      rw [window_count n (u n) hm]
      exact c
    unfold win badShare negShare zeroShare pct
    constructor
    · rw [sub_le_iff_le_add',← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast a') (by positivity)
    · rw [← add_div,← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast c') (by positivity)
  have left := (window_limit hcum hl).sub hb
  rw [sub_zero] at left
  have right := hb.add (window_limit hcum hu)
  rw [zero_add] at right
  have pos (n) : 0 ≤ zeroShare e n := by unfold zeroShare pct; positivity
  have neg : Tendsto (negShare e) atTop (𝓝 (predicted x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
     (b.mono fun _ h => h.1) (b.mono fun n h => (le_add_of_nonneg_right (pos n)).trans h.2)
  have t := right.sub neg
  rw [sub_self] at t
  exact ⟨neg,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall pos) (b.mono fun _ h => le_sub_iff_add_le'.mpr h.2)⟩



/-- The lower endpoint is strictly below the comparison value. A width
    below one is allowed. -/
def lower (y : ℝ) : ℕ := ⌊y⌋₊-1
def upper (y : ℝ) : ℕ := ⌈y⌉₊

theorem lower_bounds {y : ℝ} (hy : 1 ≤ y) :
    y-2 ≤ lower y ∧ (lower y:ℝ) < y := by
  have b := Nat.floor_pos.mpr hy
  rw [lower,Nat.cast_sub b,Nat.cast_one]
  constructor <;> linarith only [Nat.lt_floor_add_one y,Nat.floor_le (show 0≤y by linarith)]

theorem upper_bounds {y : ℝ} (hy : 1 ≤ y) :
    y ≤ upper y ∧ (upper y:ℝ) ≤ y+2 := by
  refine ⟨Nat.le_ceil y,?_⟩
  unfold upper
  linarith only [Nat.ceil_lt_add_one (show 0≤y by linarith)]

theorem rounding {y : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hy : Tendsto (fun n => y n / √(n:ℝ)) atTop (𝓝 x)) :
    (∀ᶠ n in atTop, 1 ≤ y n) ∧
    Tendsto (fun n => (lower (y n):ℝ) / √(n:ℝ)) atTop (𝓝 x) ∧
    Tendsto (fun n => (upper (y n):ℝ) / √(n:ℝ)) atTop (𝓝 x) := by
  have z : Tendsto (fun n : ℕ => (2:ℝ)/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have ys : ∀ᶠ n in atTop, 1 ≤ y n := by
    filter_upwards [z.eventually_lt hy hx,eventually_gt_atTop 0] with n hn hn0
    have h : 2 < y n := (div_lt_div_iff_of_pos_right (show 0<√(n:ℝ) by positivity)).mp hn
    linarith
  have l := hy.sub z
  have u := hy.add z
  rw [sub_zero] at l
  rw [add_zero] at u
  refine ⟨ys,tendsto_of_tendsto_of_tendsto_of_le_of_le' l hy ?_ ?_,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hy u ?_ ?_⟩
  · filter_upwards [ys] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (lower_bounds hn).1 (by positivity)
  · filter_upwards [ys] with n hn
    exact div_le_div_of_nonneg_right (lower_bounds hn).2.le (by positivity)
  · filter_upwards [ys] with n hn
    exact div_le_div_of_nonneg_right (upper_bounds hn).1 (by positivity)
  · filter_upwards [ys] with n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (upper_bounds hn).2 (by positivity)

def square (e : ℕ → List ℕ) (n : ℕ) : ℝ := (rank (e n):ℝ)^2

/-- Uniform coefficient accuracy on all but a negligible set, plus
    convergence of the rank. No assertion on signs is an input. -/
structure Estimate (e : ℕ → List ℕ) (bad : ℕ → P → Bool) (δ : ℕ → ℝ) (x : ℝ) : Prop where
  valid : ∀ᶠ n in atTop, Valid n (e n)
  last : ∀ᶠ n in atTop, (e n).getLast? = some 1
  rk : Tendsto (fun n => square e n / √(n:ℝ)) atTop (𝓝 x)
  thin : Tendsto (badShare bad) atTop (𝓝 0)
  error : Tendsto (fun n => δ n / √(n:ℝ)) atTop (𝓝 0)
  coeff : ∀ᶠ n in atTop, ∀ f, Profile n f → bad n f = false →
    1 ≤ f 1 ∧ 0 < A n (e n) f ∧
    |(B n (e n) f:ℝ) - square e n * (A n (e n) f:ℝ)| ≤ δ n * (A n (e n) f:ℝ)

theorem estimated_limit (hcum : CumLaw)
    {e : ℕ → List ℕ} {bad : ℕ → P → Bool} {δ : ℕ → ℝ} {x : ℝ}
    (hx : 0 < x) (h : Estimate e bad δ x) :
    Tendsto (negShare e) atTop (𝓝 (predicted x)) ∧
    Tendsto (zeroShare e) atTop (𝓝 0) := by
  have l : Tendsto (fun n => (square e n-δ n)/√(n:ℝ)) atTop (𝓝 x) := by
    simpa only [sub_div,sub_zero] using h.rk.sub h.error
  have u : Tendsto (fun n => (square e n+δ n)/√(n:ℝ)) atTop (𝓝 x) := by
    simpa only [add_div,add_zero] using h.rk.add h.error
  obtain ⟨hl,ltend,_⟩ := rounding (y:=fun n => square e n-δ n) hx l
  obtain ⟨hu,_,utend⟩ := rounding (y:=fun n => square e n+δ n) hx u
  refine squeeze hcum (l:=fun n => lower (square e n-δ n))
    (u:=fun n => upper (square e n+δ n)) ltend utend h.thin ?_
  filter_upwards [hl,hu,h.last,h.coeff] with n lo hi last cert
  refine ⟨last,?_⟩
  intro f hf clean
  obtain ⟨one,ha,b⟩ := cert f hf clean
  have pos : 0 < (A n (e n) f:ℝ) := by exact_mod_cast ha
  have x1 := mul_lt_mul_of_pos_right (lower_bounds lo).2 pos
  have x2 := mul_le_mul_of_nonneg_right (upper_bounds hi).1 pos.le
  obtain ⟨left,right⟩ := abs_le.mp b
  refine ⟨one,ha,?_,?_⟩
  · have g : (lower (square e n-δ n):ℝ) * A n (e n) f < B n (e n) f :=
      by linarith only [left,x1]
    exact_mod_cast g
  · have g : (B n (e n) f:ℝ) ≤ (upper (square e n+δ n):ℝ) * A n (e n) f :=
      by linarith only [right,x2]
    exact_mod_cast g

#print axioms window_limit
#print axioms squeeze
#print axioms rounding
#print axioms estimated_limit
end OPAC038.Limit
