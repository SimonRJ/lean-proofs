import Degree

/-!
# Simultaneous concentration on a selected degree

For any finite array of real tests with entries in [-1/2,1/2], we select
a degree in the quadratic band, losing at most one profile per thousand.
All coordinate and prefix tests can be included at logarithmic cost.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons
variable {N L : ℕ}

theorem wide (h : 1000000 ≤ L) (size : N = 8*L^2) :
    ((N:ℝ)+2)*exp (-(L:ℝ)/16) ≤ 1/2 := by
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

def test (L : ℕ) (a : Fin N → ℝ) (f : ℕ → ℕ) :=
  ∑ i, a i * fluct (freq L i) (f (part i))

def charge (L : ℕ) (a : Fin N → ℝ) (x : Box N) :=
  law L x * exp (score L a x - variance a)

theorem charge_pos (h : 0 < L) (a : Fin N → ℝ) (x : Box N) :
    0 ≤ charge L a x := mul_nonneg (law_nonneg h _) (exp_pos _).le

theorem charge_total (h : 0 < L) (a : Fin N → ℝ) (ha : ∀ i, |a i| ≤ 1/2) :
    ∑ x, charge L a x ≤ 1 := by
  simp only [charge,exp_sub,← mul_div_assoc,← Finset.sum_div]
  exact (div_le_one (exp_pos _)).mpr (transform h a ha)

variable {ι : Type} [Fintype ι]

def budget (ι : Type) [Fintype ι] : ℝ := log (8000*((Fintype.card ι:ℝ)+1))

def passes (L : ℕ) (a : ι → Fin N → ℝ) (f : ℕ → ℕ) : Prop :=
  ∀ j, |test L (a j) f| ≤ variance (a j) + budget ι

open scoped Classical in
def fails (L : ℕ) (a : ι → Fin N → ℝ) (f : ℕ → ℕ) : Bool :=
  decide (¬passes L a f)

theorem no_fail (a : ι → Fin N → ℝ) (f : ℕ → ℕ) :
    fails L a f = false ↔ passes L a f := by simp [fails]

theorem multiple_tests (h : 0 < L) (a : ι → Fin N → ℝ)
    (ha : ∀ j i, |a j i| ≤ 1/2) :
    (∑ x ∈ Finset.univ.filter (fun x : Box N => fails L a (decode x) = true),
      law L x) ≤ 1/4000 := by
  classical
  let F := fun (x : Box N) j => charge L (a j) x + charge L (-(a j)) x
  let s := Finset.univ.filter (fun x : Box N => fails L a (decode x) = true)
  have pos (x : Box N) (j : ι) : 0 ≤ F x j :=
    add_nonneg (charge_pos h _ _) (charge_pos h _ _)
  have c (b : Fin N → ℝ) (x : Box N) (hb : variance b + budget ι < score L b x) :
      law L x * exp (budget ι) ≤ charge L b x :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (law_nonneg h x)
  have p (x : Box N) (hx : x ∈ s) : law L x * exp (budget ι) ≤ ∑ j, F x j := by
    have e := (mem_filter.mp hx).2
    simp only [fails,decide_eq_true_eq,passes, test,decode_part] at e
    push_neg at e
    obtain ⟨j,hj⟩ := e
    apply le_trans _ (Finset.single_le_sum (fun i _ => pos x i) (Finset.mem_univ j))
    change variance (a j) + budget ι < |score L (a j) x| at hj
    rcases lt_abs.mp hj with left | right
    · exact (c _ x left).trans (le_add_of_nonneg_right (charge_pos h _ _))
    · have u : variance (-a j) = variance (a j) := by simp [variance]
      have v : score L (-a j) x = -score L (a j) x := by
        simp [score,Finset.sum_neg_distrib]
      exact (c (-a j) x (by rw [u,v];linarith)).trans
        (le_add_of_nonneg_left (charge_pos h _ _))
  have b : (∑ x ∈ s, law L x) * exp (budget ι) ≤ ∑ _ : ι, (1+1:ℝ) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum p).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro j _
    refine (sum_le_univ_sum_of_nonneg (s:=s) (fun x => pos x j)).trans ?_
    unfold F
    rw [Finset.sum_add_distrib]
    exact add_le_add (charge_total h _ (ha j))
      (charge_total h _ (by intro i; simpa using ha j i))
  apply le_of_mul_le_mul_right _ (exp_pos (budget ι))
  refine b.trans ?_
  rw [budget,exp_log (by positivity)]
  simp only [Finset.sum_const, card_univ,nsmul_eq_mul]
  linarith

theorem select_degree {K : ℕ} (h : 1000000 ≤ L) (half : L = 2*K)
    (size : N = 8*L^2) (a : ι → Fin N → ℝ) (ha : ∀ j i, |a j i| ≤ 1/2) :
    ∃ n, band L n ∧ 1000*((columns n).filter (fails L a)).length ≤ p n :=
  between (by omega) half size (wide h size) _ (multiple_tests (by omega) a ha)

/-- The fluctuation accumulated over the first j cycle sizes. -/
def partialMean (L j : ℕ) := ∑ k ∈ Finset.range j, center (((k:ℝ)+1)/L)

def initial (j : ℕ) (i : Fin N) : ℝ :=
  if i.val < j then 1/(2*√(j:ℝ)) else 0

def spike (j i : Fin N) : ℝ := if i=j then 1/2 else 0

abbrev Index (ι : Type) (N : ℕ) := (Fin N ⊕ Fin N) ⊕ ι

def family (a : ι → Fin N → ℝ) : Index ι N → Fin N → ℝ
  | .inl (.inl j) => spike j
  | .inl (.inr j) => initial (part j)
  | .inr j => a j

omit [Fintype ι] in
theorem legal (a : ι → Fin N → ℝ) (ha : ∀ j i, |a j i| ≤ 1/2) :
    ∀ j i, |family a j i| ≤ 1/2 := by
  rintro ((j|j)|j) i
  · simp only [family,spike];split <;> norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  · have v : 1 ≤ √(part j:ℝ) := Real.one_le_sqrt.mpr (by unfold part; norm_cast;omega)
    simp only [family,initial]
    split
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    · norm_num
  · exact ha j i

theorem cut_sum {j : ℕ} (hj : j ≤ N) (F : ℕ → ℝ) :
    (∑ i : Fin N, if i.val < j then F i.val else 0) = ∑ i ∈ Finset.range j, F i := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ k _ e; exact Fin.ext e
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,hi'⟩,rfl⟩
  · intro i _; rfl

theorem prefix_variance {j : ℕ} (pos : 0 < j) (hj : j ≤ N) :
    variance (initial (N:=N) j) = 1/2 := by
  have e : (0:ℝ)<j := by positivity
  unfold variance initial
  simp only [ite_pow,zero_pow (by decide : 2≠0), mul_ite,mul_zero]
  rw [cut_sum hj (fun _ => 2*(1/(2*√(j:ℝ)))^2)]
  simp only [sum_const,card_range,nsmul_eq_mul,div_pow,mul_pow,sq_sqrt e.le]
  field_simp
  ring

theorem weight_eq (f : ℕ → ℕ) (j : ℕ) :
    (weight j f : ℝ) = ∑ k ∈ Finset.range j, ((k:ℝ)+1)*f (k+1) := by
  induction j with
  | zero => simp [weight,OPAC038.total]
  | succ j ih =>
    change ((weight j f + (j+1)*f (j+1) : ℕ):ℝ) = _
    rw [sum_range_succ]
    push_cast
    rw [ih]

theorem prefix_test (L : ℕ) (f : ℕ → ℕ) {j : ℕ} (hj : j ≤ N) :
    test L (initial (N:=N) j) f =
      1/(2*√(j:ℝ)) * ((weight j f : ℝ)/L - partialMean L j) := by
  unfold test initial
  simp only [ite_mul,zero_mul]
  unfold freq part
  push_cast
  rw [cut_sum hj (fun k => 1/(2*√(j:ℝ)) * fluct (((k:ℝ)+1)/L) (f (k+1)))]
  rw [← Finset.mul_sum,weight_eq,Finset.sum_div]
  simp only [fluct,div_mul_eq_mul_div,Finset.sum_sub_distrib,partialMean]

theorem center_lower {u : ℝ} (hu : 0 < u) : 1-u ≤ center u := by
  have e := exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  unfold center
  apply (le_div_iff₀ (by linarith : 0 < 1-exp (-u))).mpr
  linarith only [add_one_le_exp (-u)]

theorem mean_rect {j : ℕ} (h : 0 < L) :
    |(L:ℝ)*partialMean L j - (j:ℝ)*L| ≤ (j:ℝ)^2 := by
  have e : (0:ℝ)<L := by positivity
  unfold partialMean
  rw [Finset.mul_sum,show (j:ℝ)*L = ∑ _ ∈ Finset.range j,(L:ℝ) by simp]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range j, (j:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have p : 0 < ((i:ℝ)+1)/L := by positivity
      have u := mul_le_mul_of_nonneg_left (center_bounds p).2 e.le
      have b := mul_le_mul_of_nonneg_left (center_lower p) e.le
      rw [mul_sub,mul_one,mul_div_cancel₀ _ e.ne'] at b
      have z : (i:ℝ)+1 ≤ j := by exact_mod_cast (Finset.mem_range.mp hi : i+1≤j)
      rw [abs_le]; constructor <;> linarith
    _ = _ := by simp [pow_two]

def slack (ι : Type) [Fintype ι] (N : ℕ) := 1 + 2*budget (Index ι N)

variable {a : ι → Fin N → ℝ} {f : ℕ → ℕ}

theorem spike_pass (h : passes L (family a) f) (i : Fin N) :
    |fluct (freq L i) (f (part i))| ≤ slack ι N := by
  have v : variance (spike i) = 1/2 := by
    unfold variance spike
    simp only [ite_pow,zero_pow (by decide : 2≠0),mul_ite,mul_zero]
    rw [Finset.sum_ite_eq' _ i (fun _ => 2 * (1/2:ℝ)^2), if_pos (mem_univ i)]
    norm_num
  have e := h (.inl (.inl i))
  simp only [family,v,test,spike,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,
    if_true,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at e
  unfold slack
  linarith only [e]

theorem prefix_pass (hL : 0 < L) (h : passes L (family a) f) {j : ℕ}
    (pos : 0 < j) (hj : j ≤ N) :
    |(weight j f : ℝ) - L*partialMean L j| ≤ (L:ℝ)*√(j:ℝ)*slack ι N := by
  let i : Fin N := ⟨j-1,by omega⟩
  have e := h (.inl (.inr i))
  rw [family,show part i = j by unfold part i; simp;omega,
    prefix_test _ _ hj,prefix_variance pos hj, abs_mul, abs_of_pos (by positivity)] at e
  have u : 0 < (2:ℝ)*√(j:ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ u] at e
  have z : (0:ℝ)<L := by positivity
  rw [show (weight j f:ℝ) - L*partialMean L j =
    L*((weight j f:ℝ)/L - partialMean L j) by rw [mul_sub,mul_div_cancel₀ _ z.ne'],
    abs_mul, abs_of_pos z]
  unfold slack
  linarith only [mul_le_mul_of_nonneg_left e z.le]

theorem abel_pass (hL : 0 < L) (h : passes L (family a) f) {j : ℕ}
    (pos : 0 < j) (hj : j ≤ N) :
    |(weight j f : ℝ) - j*(L:ℝ)| ≤ (L:ℝ)*√(j:ℝ)*slack ι N + (j:ℝ)^2 :=
  (abs_sub_le _ ((L:ℝ)*partialMean L j) _).trans
    (add_le_add (prefix_pass hL h pos hj) (mean_rect hL))

theorem cycle_cap (hL : 0 < L) (h : passes L (family a) f) {n : ℕ}
    (prof : Profile n f) (hn : n ≤ N) (k : ℕ) :
    (k:ℝ)*f k ≤ (L:ℝ)*(1+slack ι N) := by
  have e : (0:ℝ)<L := by positivity
  by_cases t : 0 < k ∧ k ≤ N
  · let i : Fin N := ⟨k-1,by omega⟩
    have hi : part i = k := by unfold part i; simp;omega
    have b := (abs_le.mp (spike_pass h i)).2
    unfold fluct at b
    have v : freq L i * f (part i) ≤ 1 + slack ι N := by
      linarith only [b,(center_bounds (freq_pos hL i)).2]
    rw [freq,hi,div_mul_eq_mul_div,div_le_iff₀ e,mul_comm (1+slack ι N)] at v
    exact v
  have z : 0 ≤ budget (Index ι N) := log_nonneg (by
    have : (0:ℝ) ≤ Fintype.card (Index ι N) := by positivity
    linarith)
  have u : (k:ℝ)*f k=0 := by
    by_cases hk : k=0
    · simp [hk]
    · simp [prof.2.1 k (by omega)]
  rw [u]
  unfold slack
  positivity

theorem cap_support (hL : 0 < L) (h : passes L (family a) f) {n : ℕ}
    (prof : Profile n f) (hn : n ≤ N) (k : ℕ)
    (hk : (L:ℝ)*(1+slack ι N)<k) : f k = 0 := by
  have t := cycle_cap hL h prof hn k
  by_contra b
  have v : (1:ℝ) ≤ f k := by exact_mod_cast (show 1 ≤ f k by omega)
  exact (not_le.mpr hk) ((le_mul_of_one_le_right (by positivity) v).trans t)

theorem selected {K : ℕ} (h : 1000000 ≤ L) (half : L = 2*K)
    (size : N = 8*L^2) (a : ι → Fin N → ℝ) (ha : ∀ j i, |a j i| ≤ 1/2) :
    ∃ n, band L n ∧ 1000*((columns n).filter (fails L (family a))).length ≤ p n :=
  select_degree h half size _ (legal a ha)

end OPAC038.Tilt
