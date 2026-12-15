import ReferenceMoments

/-! Bivariate Cauchy estimates and rectangular summation on the clipped square.
    Taylor coefficients are constructed from the derivative, and the analytic
    dependence of each coefficient on the other variable is proved below. -/
noncomputable section
open MeasureTheory Metric
open scoped NNReal
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries

variable {L D : ℝ} {F : ℂ × ℂ → ℂ}

def disk (r : ℝ) : Set (ℂ × ℂ) := closedBall 0 r ×ˢ closedBall 0 r

structure Disk (L D : ℝ) (F : ℂ × ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F (disk (4*L))
  bound : ∀ z ∈ disk (4*L), ‖F z‖ ≤ D

def coef (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem cauchy {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (h : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ D) (n : ℕ) :
    ‖coef f n‖ ≤ D / r^n := by
  let p : ℝ≥0 := ⟨r,hr.le⟩
  have hp : 0 < p := hr
  have e := (hf.hasFPowerSeriesOnBall (R:=p) hp).factorial_smul 1 n
  have ca : coef f n = cauchyPowerSeries f 0 r n (fun _ => 1) := by
    unfold coef
    rw [iteratedDeriv_eq_iteratedFDeriv,← e,nsmul_eq_mul,inv_mul_cancel_left₀
      (by exact_mod_cast n.factorial_ne_zero)]
    rfl
  rw [ca]
  have hn := (cauchyPowerSeries f 0 r n).le_opNorm (fun _ => 1)
  simp only [norm_one,Finset.prod_const_one,mul_one] at hn
  refine hn.trans ((norm_cauchyPowerSeries_le f 0 r n).trans ?_)
  have b : (∫ θ in (0:ℝ)..2*Real.pi, ‖f (circleMap 0 r θ)‖) ≤ D*(2*Real.pi) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    have a := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=2*Real.pi)
      (f:=fun θ => ‖f (circleMap 0 r θ)‖) (C:=D) (fun θ _ => by
        rw [norm_norm]
        exact h _ (sphere_subset_closedBall (circleMap_mem_sphere _ hr.le θ)))
    simpa only [sub_zero,abs_of_pos Real.two_pi_pos] using a
  rw [abs_of_pos hr,inv_pow,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq
    (by rw [mul_comm D,inv_mul_cancel_left₀ Real.two_pi_pos.ne'])

theorem expand {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n => coef f n * z^n) (f z) := by
  let p : ℝ≥0 := ⟨r,(norm_nonneg _).trans hz.le⟩
  have hp : 0 < p := (norm_nonneg _).trans_lt hz
  have hz' : z ∈ EMetric.ball (0:ℂ) p := by
    rw [Metric.emetric_ball_nnreal]
    exact mem_ball_zero_iff.mpr hz
  have h := (hf.hasFPowerSeriesOnBall (R:=p) hp).hasSum_iteratedFDeriv hz'
  rw [zero_add] at h
  apply h.congr_fun
  intro n
  have b := (iteratedFDeriv ℂ n f 0).map_smul_univ (fun _ => z) (fun _ => 1)
  simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_fin] at b
  rw [coef,iteratedDeriv_eq_iteratedFDeriv,b,smul_eq_mul]
  ring

def dx (F : ℂ × ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  iteratedDeriv n (fun z => F (z,p.2)) p.1

theorem dx_analytic {p : ℂ × ℂ} (h : AnalyticAt ℂ F p) (n : ℕ) :
    AnalyticAt ℂ (dx F n) p := by
  induction n with
  | zero => simpa only [dx,iteratedDeriv_zero,Prod.mk.eta] using h
  | succ n ih =>
    let E := ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)
    refine ((E.analyticAt _).comp ih.fderiv).congr ?_
    filter_upwards [ih.eventually_analyticAt] with y hy
    have step : HasDerivAt (fun z : ℂ => (z,y.2)) (1,0) y.1 :=
      (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
    have b := hy.differentiableAt.hasFDerivAt.comp_hasDerivAt y.1 step
    change fderiv ℂ (dx F n) y (1,0) = iteratedDeriv (n+1) (fun z => F (z,y.2)) y.1
    rw [iteratedDeriv_succ]
    exact b.deriv.symm

def firstCoef (F : ℂ × ℂ → ℂ) (m : ℕ) (y : ℂ) :=
  coef (fun x => F (x,y)) m

def coeff (F : ℂ × ℂ → ℂ) (m n : ℕ) := coef (firstCoef F m) n

theorem Disk.first (h : Disk L D F) {y : ℂ} (hy : y ∈ closedBall (0:ℂ) (4*L)) :
    DifferentiableOn ℂ (fun x => F (x,y)) (closedBall 0 (4*L)) :=
  fun x hx => (h.analytic (x,y) ⟨hx,hy⟩).curry_left.differentiableAt.differentiableWithinAt

theorem Disk.second (h : Disk L D F) (hl : 0 < L) (m : ℕ) :
    DifferentiableOn ℂ (firstCoef F m) (closedBall 0 (4*L)) := by
  intro y hy
  have h0 : (0:ℂ) ∈ closedBall 0 (4*L) := mem_closedBall_self (by positivity)
  have b := (dx_analytic (h.analytic (0,y) ⟨h0,hy⟩) m).curry_right
  exact (analyticAt_const (v:=(m.factorial : ℂ)⁻¹) |>.mul b).differentiableAt.differentiableWithinAt

theorem Disk.coeff_le (h : Disk L D F) (hl : 0 < L) (m n : ℕ) :
    ‖coeff F m n‖ ≤ D / (4*L)^(m+n) := by
  have b (y : ℂ) (hy : y ∈ closedBall (0:ℂ) (4*L)) : ‖firstCoef F m y‖ ≤ D/(4*L)^m :=
    cauchy (by positivity) (h.first hy) (fun x hx => h.bound (x,y) ⟨hx,hy⟩) m
  rw [pow_add, ← div_div]
  exact cauchy (by positivity) (h.second hl m) b n

theorem Disk.series (h : Disk L D F) (hl : 0 < L) :
    ∃ c : ℕ → ℕ → ℂ, (∀ m n, ‖c m n‖ ≤ D/(4*L)^(m+n)) ∧
    KernelPair.Represents L (fun x y => F (x,y)) c := by
  refine ⟨coeff F,h.coeff_le hl,?_⟩
  intro x y hx hy
  have hx' : ‖(x:ℂ)‖ ≤ L := by simpa using hx
  have hy' : ‖(y:ℂ)‖ ≤ L := by simpa using hy
  have hz : (0:ℂ) ∈ closedBall 0 (4*L) := mem_closedBall_self (by positivity)
  have hd : 0 ≤ D := (norm_nonneg _).trans (h.bound (0,0) ⟨hz,hz⟩)
  have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  let term := fun p : ℕ × ℕ => coeff F p.1 p.2 * (x:ℂ)^p.1 * (y:ℂ)^p.2
  have a : Summable term := by
    have b := (g.mul_of_nonneg g (fun _ => by positivity) (fun _ => by positivity)).mul_left D
    apply Summable.of_norm_bounded _ b
    rintro ⟨i,j⟩
    simp only [term,norm_mul,norm_pow]
    refine (mul_le_mul (mul_le_mul (h.coeff_le hl i j)
      (pow_le_pow_left₀ (norm_nonneg _) hx' i) (by positivity) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hy' j) (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add, mul_pow, mul_pow,div_pow,div_pow]
    field_simp
    ring
  have yb : (y:ℂ) ∈ closedBall 0 (4*L) := mem_closedBall_zero_iff.mpr (by linarith)
  have xsum := expand (h.first yb) (show ‖(x:ℂ)‖ < 4*L by linarith)
  have ys (i : ℕ) : HasSum (fun j => term (i,j)) (firstCoef F i y * (x:ℂ)^i) := by
    apply ((expand (h.second hl i) (show ‖(y:ℂ)‖ < 4*L by linarith)).mul_right
      ((x:ℂ)^i)).congr_fun
    intro j
    exact mul_right_comm _ _ _
  have o : ∑' p, term p = F (x,y) := by
    rw [a.tsum_prod]
    simp_rw [(fun i => (ys i).tsum_eq)]
    exact xsum.tsum_eq
  change HasSum term (F (x,y))
  rw [← o]
  exact a.hasSum

#print axioms cauchy
#print axioms dx_analytic
#print axioms Disk.series
end OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries

