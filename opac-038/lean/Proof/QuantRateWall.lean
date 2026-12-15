import QuantMixedCollision
import QuantLogTopBound

/-! A rate for the two pieces of the removable within-block logarithm.
The width term is controlled for every block by the depth separation.
The displacement term uses the norm of the individual block, including
the diagonal where the divided difference is a derivative. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled TransportFix
variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

theorem wall_width_rate (hR : 10^6 ≤ R) (d : (fittedSource a f).Domain (1000*R))
    (gap : ∀ i, Saddle.T a.M * (fittedSource a f).depth i ≤ 1) (i : Index a) :
    (fittedSource a f).width i * (40*R) ≤ step a.M^2 := by
  let s := fittedSource a f
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have cp : 1 ≤ Saddle.cube a.M := by linarith only [hc]
  have sq : (Saddle.cube a.M)^2 ≤ Saddle.T a.M := by
    rw [← he]
    exact pow_le_pow_right₀ cp (by decide)
  have later (j : Index a) (hj : j ≠ s.top) : s.width j * (40*R) ≤ step a.M^2 := by
    have wp : 0 < s.width j := d.ht.trans_le (d.ord j)
    have dp : s.width j * (40*R) ≤ s.depth j := by
      linarith only [d.later j hj,wp,mul_pos wp (show 0 < R by linarith)]
    have hp : 0 < s.depth j := lt_of_lt_of_le (by positivity) dp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (Saddle.cube a.M)^2)
    rw [← mul_pow,hw,one_pow]
    exact (mul_le_mul dp sq (sq_nonneg _) hp.le).trans
      (by rw [mul_comm]; exact gap j)
  by_cases hi : i = s.top
  · subst i
    have h : a.tail = second a.M :: a.L := by
      simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
    let j : Fin a.tail.length := ⟨0,by rw [h];simp⟩
    exact (mul_le_mul_of_nonneg_right (d.ord j.succ) (by linarith : 0 ≤ 40*R)).trans
      (later j.succ (Fin.succ_ne_zero j))
  exact later i hi

theorem wall_sine_rate (hR : 10^6 ≤ R) (d : (fittedSource a f).Domain (1000*R))
    (i : Index a) (hw : (fittedSource a f).width i * (40*R) ≤ step a.M^2)
    {x y : ℂ} (hx : ‖x‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) :
    ‖(fittedSource a f).sineLog i x y‖ ≤ 2 * step a.M^2 := by
  let t := ((fittedSource a f).width i : ℂ) * (x-y) / 2
  change ‖if t = 0 then (0:ℂ) else Complex.log (Complex.sin t / t)‖ ≤ _
  by_cases h : t = 0
  · rw [if_pos h,norm_zero]; positivity
  rw [if_neg h]
  have wp := d.ht.trans_le (d.ord i)
  have ht : ‖t‖ ≤ 1/100 := d.sine_small i
    (hx.trans (by linarith only [hR])) (hy.trans (by linarith only [hR]))
  have e : ‖t‖ ≤ step a.M^2 := by
    unfold t
    rw [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
    have m := mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans (add_le_add hx hy)) wp.le
    linarith only [m,hw]
  have hc := FiniteSource.sine_ratio_close ht h
  have hl := Complex.norm_log_one_add_half_le_self
    (hc.trans (ht.trans (by norm_num : (1:ℝ)/100 ≤ 1/2)))
  rw [add_sub_cancel] at hl
  linarith only [hl,hc,e,sq_nonneg (step a.M)]

theorem wall_dd_rate (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) {x y : ℂ}
    (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    ‖dd (Coupled.ext (U.u i)) x y‖ ≤ ‖U.u i‖ / 2 := by
  have b := dd_disk (R:=4*R) (b:=16*R) (D:=‖U.u i‖)
    (by linarith) (by linarith) (U.holo i)
    (fun z _ => Coupled.ext_norm _ z) hy (hx.trans (by linarith))
  refine b.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 16*R-4*R)]
  linarith only [mul_le_mul_of_nonneg_left hR (norm_nonneg (U.u i)),norm_nonneg (U.u i)]

theorem wall_log_rate (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R))
    (hw : (fittedSource a f).width i * (40*R) ≤ step a.M^2)
    {z : ℂ × ℂ} (hz : z ∈ QuantSeries.disk (4*R)) :
    ‖logDisk f U i z‖ ≤ ‖U.u i‖ + 2 * step a.M^2 := by
  have hx := mem_closedBall_zero_iff.mp hz.1
  have hy := mem_closedBall_zero_iff.mp hz.2
  have h := Complex.norm_log_one_add_half_le_self
    ((dd_short hR U i hx hy).trans (by norm_num : (1:ℝ)/100 ≤ 1/2))
  have b := wall_sine_rate hR d i hw (transformed_bound hR U i hz.1)
    (transformed_bound hR U i hz.2)
  unfold logDisk missingLog
  refine (norm_add_le _ _).trans (add_le_add ?_ b)
  linarith only [h,wall_dd_rate hR U i hx hy,norm_nonneg (U.u i)]

theorem wall_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (i : Index a) (K : ℝ), ‖U.u i‖ + step a.M^2 ≤ K → ∀ x : Coord a i,
        Empirical.Represented R K i i x x
          (QuantSeries.pairing R (logDisk f U i) i i x x) := by
  obtain ⟨m,hm⟩ := fitted_domain (1000*R) (by linarith)
  obtain ⟨n,hn⟩ := gap_depth (by norm_num : (0:ℝ) < 1) 1
  refine ⟨m+n,?_⟩
  intro a am bd f hf reg U i K hk x
  have d := hm a (by omega) bd f hf reg
  have g := hn a (by omega) f
  simp only [one_mul,pow_one] at g
  refine missing_represented hR U i d ?_ x
  intro z hz
  exact (wall_log_rate hR U i d (wall_width_rate hR d g i) hz).trans
    (by linarith only [hk,sq_nonneg (step a.M),norm_nonneg (U.u i)])

theorem top_wall_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (C : ℝ), ‖U.u (first a)‖ ≤ C * step a.M^2 →
      ∀ x : Coord a (first a),
        Empirical.Represented R ((C+1)*step a.M^2) (first a) (first a) x x
          (QuantSeries.pairing R (logDisk f U (first a)) (first a) (first a) x x) := by
  obtain ⟨m,hm⟩ := wall_uniform R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg U C hu
  exact hm a am bd f hf reg U (first a) _ (by linarith only [hu])

theorem top_deriv_rate (hR : 10^6 ≤ R) (U : Fields a R)
    (hu : ‖U.u (first a)‖ ≤ C * step a.M^2) {x : ℂ} (hx : ‖x‖ ≤ 4*R) :
    ‖deriv (Coupled.ext (U.u (first a))) x‖ ≤ C * step a.M^2 / 2 := by
  have b := wall_dd_rate hR U (first a) hx hx
  rw [dd,if_pos rfl] at b
  exact b.trans (div_le_div_of_nonneg_right hu (by norm_num))

#print axioms top_wall_uniform
#print axioms wall_uniform
#print axioms top_deriv_rate
end OPAC038.Torus.Iterated.Fitted.Outside
