import QuantMixedDiagonal

/-! Separate analyticity across a collision is enough for the bivariate
power series. A Cauchy estimate on the difference of two slices makes
the first Taylor coefficient function continuous at the exceptional
point. The removable singularity theorem then supplies analyticity. -/
noncomputable section
open MeasureTheory Metric Filter Topology
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries
open Shift TransportFix
variable {L D : ℝ} {F : ℂ × ℂ → ℂ} {a : Sample}

structure CollisionDisk (L D : ℝ) (F : ℂ × ℂ → ℂ) : Prop where
  left : ∀ x y, ‖x‖ ≤ 4*L → ‖y‖ ≤ 4*L → AnalyticAt ℂ (fun z => F (z,y)) x
  right : ∀ x y, ‖x‖ ≤ 4*L → ‖y‖ ≤ 4*L → AnalyticAt ℂ (fun z => F (x,z)) y
  off : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 4*L → ‖p.2‖ ≤ 4*L → p.1 ≠ p.2 → AnalyticAt ℂ F p
  bound : ∀ z ∈ disk (4*L), ‖F z‖ ≤ D

theorem CollisionDisk.first (h : CollisionDisk L D F) {y : ℂ} (hy : y ∈ closedBall (0:ℂ) (4*L)) :
    DifferentiableOn ℂ (fun x => F (x,y)) (closedBall 0 (4*L)) :=
  fun x hx => (h.left x y (mem_closedBall_zero_iff.mp hx)
    (mem_closedBall_zero_iff.mp hy)).differentiableAt.differentiableWithinAt

theorem CollisionDisk.change (h : CollisionDisk L D F) (hl : 0 < L) (m : ℕ)
    {y : ℂ} (hy : ‖y‖ ≤ 4*L) :
    ‖firstCoef F m y - firstCoef F m 0‖ ≤ ‖y‖ * (2*D/(4*L-0))/(4*L)^m := by
  have zp : ‖(0:ℂ)‖ ≤ 4*L := by rw [norm_zero]; positivity
  have b (x : ℂ) (hx : x ∈ closedBall (0:ℂ) (4*L)) :
      ‖F (x,y) - F (x,0)‖ ≤ ‖y‖ * (2*D/(4*L-0)) := by
    let g := fun t => F (x,t)
    have diff : DifferentiableOn ℂ g (closedBall 0 (4*L)) :=
      fun z hz => (h.right x z (mem_closedBall_zero_iff.mp hx)
        (mem_closedBall_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
    have ddg := dd_disk (show (0:ℝ) < 4*L by positivity) le_rfl (u:=g)
      (DiffContOnCl.mk_ball (diff.mono ball_subset_closedBall) diff.continuousOn)
      (fun z hz => h.bound (x,z) ⟨hx,mem_closedBall_zero_iff.mpr hz⟩)
      (show ‖(0:ℂ)‖ ≤ 0 by simp) hy
    change ‖g y - g 0‖ ≤ _
    rw [←recover,sub_zero,norm_mul]
    exact mul_le_mul_of_nonneg_left ddg (norm_nonneg _)
  let f := fun x => F (x,y)
  let g := fun x => F (x,0)
  have df : DifferentiableOn ℂ f (closedBall 0 (4*L)) := h.first (mem_closedBall_zero_iff.mpr hy)
  have dg : DifferentiableOn ℂ g (closedBall 0 (4*L)) := h.first (mem_closedBall_zero_iff.mpr zp)
  have c := cauchy (by positivity : 0 < 4*L) (df.sub dg) b m
  change ‖coef (f-g) m‖ ≤ _ at c
  unfold coef at c
  rw [iteratedDeriv_sub (n:=m) (f:=f) (g:=g) ((h.left _ _ zp hy).contDiffAt)
    ((h.left _ _ zp zp).contDiffAt),mul_sub] at c
  exact c

theorem CollisionDisk.second (h : CollisionDisk L D F) (hl : 0 < L) (m : ℕ) :
    DifferentiableOn ℂ (firstCoef F m) (closedBall 0 (4*L)) := by
  have diff (y : ℂ) (hy : ‖y‖ ≤ 4*L) (ne : y ≠ 0) : DifferentiableAt ℂ (firstCoef F m) y := by
    have b := (dx_analytic (h.off (0,y) (by simp; positivity) hy ne.symm) m).curry_right
    exact (analyticAt_const (v:=(m.factorial:ℂ)⁻¹) |>.mul b).differentiableAt
  intro y hy
  by_cases ne : y = 0
  · subst y
    have b : ∀ᶠ y : ℂ in 𝓝 0, ‖y‖ ≤ 4*L := by
      filter_upwards [closedBall_mem_nhds (0:ℂ) (by positivity : 0 < 4*L)] with t ht
      exact mem_closedBall_zero_iff.mp ht
    have hd : ∀ᶠ y in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ (firstCoef F m) y := by
      filter_upwards [b.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
      exact diff z hz hn
    have hc : ContinuousAt (firstCoef F m) 0 := by
      rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (b.mono fun _ hy => h.change hl m hy) ?_
      simpa using ((tendsto_id (α:=ℂ) (x:=𝓝 0)).norm.mul_const (2*D/(4*L-0))).div_const ((4*L)^m)
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hd hc).differentiableAt.differentiableWithinAt
  exact (diff y (mem_closedBall_zero_iff.mp hy) ne).differentiableWithinAt

theorem CollisionDisk.coeff_le (h : CollisionDisk L D F) (hl : 0 < L) (m n : ℕ) :
    ‖coeff F m n‖ ≤ D / (4*L)^(m+n) := by
  have b (y : ℂ) (hy : y ∈ closedBall (0:ℂ) (4*L)) : ‖firstCoef F m y‖ ≤ D/(4*L)^m :=
    cauchy (by positivity) (h.first hy) (fun x hx => h.bound (x,y) ⟨hx,hy⟩) m
  rw [pow_add, ← div_div]
  exact cauchy (by positivity) (h.second hl m) b n

theorem CollisionDisk.series (h : CollisionDisk L D F) (hl : 0 < L) :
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


theorem CollisionDisk.represented {K : ℝ} (h : CollisionDisk L (4*K) F) (hL : 1 ≤ L)
    (i j : Empirical.Block a) (x : Coord a i) (y : Coord a j) :
    Empirical.Represented L K i j x y (pairing L F i j x y) := by
  have hz : (0:ℂ) ∈ Metric.closedBall 0 (4*L) := Metric.mem_closedBall_self (by linarith)
  have hd : 0 ≤ 4*K := (norm_nonneg _).trans (h.bound (0,0) ⟨hz,hz⟩)
  obtain ⟨c,hc,hf⟩ := h.series (by linarith)
  have b := bilinear_sum hL hd (full i x).positive (full j y).positive hf hc
    (full i x).points (full j y).points
  rw [full_fluct,full_fluct] at b
  exact ⟨c,fun p q _ _ => hc p q,b.tsum_eq.symm⟩


#print axioms CollisionDisk.second
#print axioms CollisionDisk.represented
end OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries

namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
variable {a : Sample} {f : ℕ → ℕ} {R K : ℝ}

theorem missing_represented (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R))
    (h : ∀ z ∈ QuantSeries.disk (4*R), ‖logDisk f U i z‖ ≤ 4*K) (x : Coord a i) :
    Empirical.Represented R K i i x x (QuantSeries.pairing R (logDisk f U i) i i x x) := by
  have d' : QuantSeries.CollisionDisk R (4*K) (logDisk f U i) :=
    ⟨fun _ _ => log_analytic_left hR U i d,fun _ _ => log_analytic_right hR U i d,
      fun _ => log_analytic_off hR U i d,h⟩
  exact d'.represented (by linarith) i i x x

theorem fitted_missing_represented (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (U : Fields a R) (i : Index a) (x : Coord a i),
        Empirical.Represented R (1/128) i i x x
          (QuantSeries.pairing R (logDisk f U i) i i x x) := by
  obtain ⟨m,hm⟩ := fitted_domain (1000*R) (by linarith)
  refine ⟨m,?_⟩
  intro a am bd f hf reg U i x
  have d := hm a am bd f hf reg
  refine missing_represented hR U i d ?_ x
  intro z hz
  exact (log_disk_bound hR U i d (mem_closedBall_zero_iff.mp hz.1)
    (mem_closedBall_zero_iff.mp hz.2)).trans (by norm_num)

#print axioms missing_represented
#print axioms fitted_missing_represented
end OPAC038.Torus.Iterated.Fitted.Outside
