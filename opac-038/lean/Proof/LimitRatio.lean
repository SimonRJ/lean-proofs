import Torus
import SignCharacter

noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction

def alpha := π / √6
def predicted (x : ℝ) := 1 - exp (-(alpha*x))

/-- A local ratio of the partition count to its discrete primitive. -/
def CumLaw : Prop :=
  Tendsto (fun n : ℕ => √(n:ℝ) * (p n:ℝ) / (Moment.cum n:ℝ)) atTop (𝓝 alpha)

theorem grow_sqrt : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have ev : ∀ᶠ n : ℕ in atTop, b^2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ev] with n hn
  exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hn)

theorem shift_growth {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun n => (j n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => ((n-j n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) ∧
    (∀ᶠ n in atTop, j n < n) ∧ Tendsto (fun n => n-j n) atTop atTop := by
  have q : Tendsto (fun n => (j n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    apply (hj.div_atTop grow_sqrt).congr'
    filter_upwards with n
    rw [div_div,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have c : ∀ᶠ n in atTop, j n < n := by
    filter_upwards [q.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      eventually_gt_atTop (0:ℕ)] with n hn hp
    have pos : 0 < (n:ℝ) := by exact_mod_cast hp
    have u : (j n:ℝ) < n := by simpa using (div_lt_iff₀ pos).mp hn
    exact_mod_cast u
  have a : Tendsto (fun n => ((n-j n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have t := (tendsto_const_nhds (x:=(1:ℝ))).sub q
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [c] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Nat.cast_sub hn.le,sub_div,div_self pos.ne']
  refine ⟨a,c,?_⟩
  apply tendsto_atTop.2
  intro b
  filter_upwards [a.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_ge_atTop (2*b), c] with n hn hbn hjn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have t := (lt_div_iff₀ pos).mp hn
  have u : (b:ℝ) ≤ n - j n := by
    have u' : 2*(b:ℝ) ≤ n := by exact_mod_cast hbn
    rw [Nat.cast_sub hjn.le] at t
    linarith only [t,u']
  rw [← Nat.cast_sub hjn.le] at u
  exact_mod_cast u


open Moment

theorem alpha_pos : 0 < alpha := by unfold alpha; positivity

theorem positive_p (n : ℕ) : 0 < (p n:ℝ) := by
  have p0 : 0 < p 0 := by decide
  exact_mod_cast lt_of_lt_of_le p0 (p_mono (Nat.zero_le n))

theorem positive_cum (n : ℕ) : 0 < (cum n:ℝ) := by
  unfold cum
  rw [Nat.cast_add]
  exact add_pos_of_pos_of_nonneg (positive_p n) (Nat.cast_nonneg _)

def step (n : ℕ) : ℝ := log (cum n:ℝ) - log (cum (n-1):ℝ)
def slope (n : ℕ) : ℝ := √(n:ℝ) * step n

theorem cum_step_real {n : ℕ} (hn : 0 < n) : (cum n:ℝ) = p n + (cum (n-1):ℝ) := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.succ_sub_one,cum_step,Nat.cast_add]

theorem step_bounds {n : ℕ} (hn : 0 < n) :
    (p n:ℝ) / (cum n:ℝ) ≤ step n ∧ step n ≤ (p n:ℝ) / (cum (n-1):ℝ) := by
  have a := positive_cum n
  have b := positive_cum (n-1)
  have l := log_le_sub_one_of_pos (div_pos b a)
  have u := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div b.ne' a.ne'] at l
  rw [log_div a.ne' b.ne'] at u
  have e : (p n:ℝ) = (cum n:ℝ) - (cum (n-1):ℝ) := by linarith only [cum_step_real hn]
  rw [step,e,sub_div,sub_div,div_self a.ne',div_self b.ne']
  exact ⟨by linarith only [l],u⟩

theorem slope_limit (h : CumLaw) : Tendsto slope atTop (𝓝 alpha) := by
  unfold CumLaw at h
  have zero : Tendsto (fun n => (p n:ℝ) / cum n) atTop (𝓝 0) := by
    apply (h.div_atTop grow_sqrt).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a := positive_cum n
    have b : 0 < √(n:ℝ) := by positivity
    field_simp
    ring
  have t : Tendsto (fun n => (cum (n-1):ℝ)/cum n) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x:=(1:ℝ))).sub zero
    rw [sub_zero] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a := positive_cum n
    rw [← div_self a.ne',← sub_div]
    congr 1
    linarith only [cum_step_real hn]
  have hi := h.div t one_ne_zero
  rw [div_one] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [slope,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (step_bounds hn).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply,div_div_div_cancel_right₀ (positive_cum n).ne',slope,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (step_bounds hn).2 (by positivity)

theorem slope_nonneg (n : ℕ) : 0 ≤ slope n := by
  by_cases hn : 0 < n
  · exact mul_nonneg (by positivity) ((div_pos (positive_p n) (positive_cum n)).le.trans
      (step_bounds hn).1)
  · simp [slope,show n=0 by omega]

/-- Extreme slopes on [n−j,n]. The proof uses a telescoping sum with
    j terms. Endpoints are selected for each n before passing to a limit. -/
theorem extreme_slopes (n j : ℕ) :
    ∃ l u : ℕ, n-j ≤ l ∧ n-j ≤ u ∧ (j < n →
      (j:ℝ) / √(n:ℝ) * slope l ≤ log (cum n:ℝ) - log (cum (n-j):ℝ) ∧
      log (cum n:ℝ) - log (cum (n-j):ℝ) ≤ (j:ℝ) / √((n-j:ℕ):ℝ) * slope u) := by
  let I := Finset.Icc (n-j) n
  have hm : I.Nonempty := ⟨n,Finset.mem_Icc.mpr ⟨Nat.sub_le _ _,le_rfl⟩⟩
  obtain ⟨l,hl,bl⟩ := Finset.exists_min_image I slope hm
  obtain ⟨u,hu,bu⟩ := Finset.exists_max_image I slope hm
  refine ⟨l,u,(mem_Icc.mp hl).1,(mem_Icc.mp hu).1,?_⟩
  intro hj
  have p : 0 < ((n-j:ℕ):ℝ) := by exact_mod_cast (show 0<n-j by omega)
  have r := Real.sqrt_pos_of_pos p
  let f := fun i : ℕ => log (cum (n-j+i):ℝ)
  have single (i : ℕ) (hi : i ∈ Finset.range j) :
      slope l / √(n:ℝ) ≤ f (i+1)-f i ∧
      f (i+1)-f i ≤ slope u / √((n-j:ℕ):ℝ) := by
    let k := n-j+i+1
    have iv := mem_range.mp hi
    have band : k ∈ I := mem_Icc.mpr (by unfold k; omega)
    have kp : 0 < (k:ℝ) := by positivity
    have eq : f (i+1)-f i = slope k / √(k:ℝ) := by
      rw [slope,mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos kp).ne']
      unfold step k f
      rw [Nat.add_sub_cancel_right,Nat.add_assoc]
    rw [eq]
    exact ⟨div_le_div₀ (slope_nonneg k) (bl k band) (Real.sqrt_pos_of_pos kp)
      (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp band).2)),
      div_le_div₀ (slope_nonneg u) (bu k band) r
      (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp band).1))⟩
  have lo := sum_le_sum fun i hi => (single i hi).1
  have up := sum_le_sum fun i hi => (single i hi).2
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at lo up
  have eq : f j - f 0 = log (cum n:ℝ)-log (cum (n-j):ℝ) := by
    unfold f
    rw [Nat.sub_add_cancel hj.le,Nat.add_zero]
  rw [eq] at lo up
  constructor
  · convert lo using 1
    ring
  · convert up using 1
    ring

theorem cum_ratio (h : CumLaw) {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun n => (j n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => (cum (n-j n):ℝ) / cum n) atTop (𝓝 (exp (-(alpha*x)))) := by
  obtain ⟨a,c,top⟩ := shift_growth hj
  choose l u hl hu hw using fun n => extreme_slopes n (j n)
  have tl := (slope_limit h).comp (tendsto_atTop_mono hl top)
  have tu := (slope_limit h).comp (tendsto_atTop_mono hu top)
  have asq := a.sqrt
  rw [Real.sqrt_one] at asq
  have up : Tendsto (fun n => (j n:ℝ)/√((n-j n:ℕ):ℝ)) atTop (𝓝 x) := by
    have z := hj.div asq one_ne_zero
    rw [div_one] at z
    apply z.congr'
    filter_upwards [c] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Pi.div_apply,Real.sqrt_div (by positivity),div_div_div_cancel_right₀ (Real.sqrt_pos_of_pos hp).ne']
  have logs : Tendsto (fun n => log (cum n:ℝ) - log (cum (n-j n):ℝ)) atTop (𝓝 (x*alpha)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hj.mul tl) (up.mul tu)
      (c.mono fun n hn => (hw n hn).1) (c.mono fun n hn => (hw n hn).2)
  rw [mul_comm alpha x]
  apply logs.neg.rexp.congr'
  filter_upwards with n
  rw [neg_sub,exp_sub,exp_log (positive_cum _),exp_log (positive_cum _)]

/-- The singleton tail ratio from one local estimate for the discrete
    primitive, without a Hardy–Ramanujan hypothesis. -/
theorem moving_ratio (h : CumLaw) {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun n => (j n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => (p (n-j n):ℝ) / p n) atTop (𝓝 (exp (-(alpha*x)))) := by
  obtain ⟨a,c,top⟩ := shift_growth hj
  have mass := cum_ratio h hj
  unfold CumLaw at h
  have v := (h.comp top).div h alpha_pos.ne'
  have r := a.sqrt
  rw [Real.sqrt_one] at r
  rw [div_self alpha_pos.ne'] at v
  have t := (v.div r one_ne_zero).mul mass
  rw [div_one,one_mul] at t
  apply t.congr'
  filter_upwards [c] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have mp : 0 < ((n-j n:ℕ):ℝ) := by exact_mod_cast (show 0<n-j n by omega)
  have a' := positive_cum n
  have b' := positive_cum (n-j n)
  have p' := positive_p n
  simp only [Pi.div_apply,Function.comp_apply,Real.sqrt_div mp.le]
  field_simp
  ring

#print axioms slope_limit
#print axioms extreme_slopes
#print axioms cum_ratio
#print axioms moving_ratio
end OPAC038.Limit
