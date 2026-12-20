import QuantMixedPair


/-! The original off-diagonal pair interactions, centred only to
estimate their analytic norms. Centring has no effect on the contrast
of empirical measures. -/
noncomputable section
open MeasureTheory Finset Real Metric

namespace OPAC038.Coupled.FiniteSource
variable {ι κ E : Type} [LinearOrder ι] {s : FiniteSource ι κ} {R : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : E → ℂ} {w : E}

theorem analytic_clog_at {z : ℂ} (m : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.isOpen_slitPlane.eventually_mem m] with z hz
  exact differentiableAt_id.clog hz

theorem Domain.analytic_cross (d : s.Domain R) {i j : ι} (lt : i < j)
    (dx : AnalyticAt ℂ X w) (dy : AnalyticAt ℂ Y w)
    (hx : ‖X w‖ ≤ 40*R) (hy : ‖Y w‖ ≤ 40*R) :
    AnalyticAt ℂ (fun z => s.crossLog i j (X z) (Y z)) w := by
  let h := (s.depth i:ℂ) - (s.depth j:ℂ)
  let t := fun z => h + Complex.I * ((s.width j:ℂ)*Y z - (s.width i:ℂ)*X z)
  have at' : AnalyticAt ℂ t w := (analyticAt_const (v:=h)).add
    ((analyticAt_const (v:=Complex.I)).mul (((analyticAt_const (v:=(s.width j:ℂ))).mul dy).sub
      ((analyticAt_const (v:=(s.width i:ℂ))).mul dx)))
  have ea : AnalyticAt ℂ (fun z => Complex.exp (t z)) w :=
    (Complex.differentiable_exp.analyticAt _).comp' at'
  have e : AnalyticAt ℂ (fun z => (1 - Complex.exp (t z))/(1 - Complex.exp h)) w := by
    simp only [div_eq_mul_inv]
    exact ((analyticAt_const (v:=(1:ℂ))).sub ea).mul (analyticAt_const (v:=(1 - Complex.exp h)⁻¹))
  let g := fun z => (1 - Complex.exp (t z))/(1 - Complex.exp h)
  have a : AnalyticAt ℂ Complex.log (g w) := analytic_clog_at (d.cross_pos lt hx hy)
  exact a.comp' e

theorem Domain.analytic_oriented (d : s.Domain R) {i j : ι} (ne : i ≠ j)
    (dx : AnalyticAt ℂ X w) (dy : AnalyticAt ℂ Y w)
    (hx : ‖X w‖ ≤ 40*R) (hy : ‖Y w‖ ≤ 40*R) :
    AnalyticAt ℂ (fun z => s.oriented i j (X z) (Y z)) w := by
  rcases lt_or_gt_of_ne ne with h|h
  · simp only [oriented,if_pos h]
    exact d.analytic_cross h dx dy hx hy
  · simp only [oriented,if_neg (not_lt_of_ge h.le)]
    exact d.analytic_cross h dy dx hy hx

theorem Domain.analytic_mixedPair (d : s.Domain R) {i j : ι} (ne : i ≠ j)
    (dx : AnalyticAt ℂ X w) (dy : AnalyticAt ℂ Y w)
    (hx : ‖X w‖ ≤ 40*R) (hy : ‖Y w‖ ≤ 40*R) :
    AnalyticAt ℂ (fun z => s.mixedPair i j (X z) (Y z)) w := by
  have h0 : ‖(0:ℂ)‖ ≤ 40*R := by rw [norm_zero]; exact (norm_nonneg _).trans hx
  have dz : AnalyticAt ℂ (fun _ : E => (0:ℂ)) w := analyticAt_const
  exact ((d.analytic_oriented ne dx dy hx hy).sub (d.analytic_oriented ne dz dy h0 hy)).sub
    ((d.analytic_oriented ne dx dz hx h0).sub (d.analytic_oriented ne dz dz h0 h0))

end OPAC038.Coupled.FiniteSource

namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def rawInteraction (f : ℕ → ℕ) (U : Fields a R) (i j : Index a) (z : ℂ × ℂ) :=
  (fittedSource a f).oriented i j (FiniteSource.node U.u i z.1) (FiniteSource.node U.u j z.2)

def pairInteraction (f : ℕ → ℕ) (U : Fields a R) (i j : Index a) (z : ℂ × ℂ) :=
  (fittedSource a f).mixedPair i j (FiniteSource.node U.u i z.1) (FiniteSource.node U.u j z.2)

theorem pairing_interaction_eq (f : ℕ → ℕ) (U : Fields a R) (i j : Index a)
    (x : Coord a i) (y : Coord a j) :
    QuantSeries.pairing R (rawInteraction f U i j) i j x y =
    QuantSeries.pairing R (pairInteraction f U i j) i j x y := by
  unfold QuantSeries.pairing QuantSeries.bilinear
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  apply integral_congr_ae
  filter_upwards with z
  simp only [KernelPair.sample,KernelPair.contrast,pairInteraction,rawInteraction,FiniteSource.mixedPair]
  ring

theorem fitted_pair_disk (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (U : Fields a R) (i j : Index a), i ≠ j →
        QuantSeries.Disk R (step a.M ^ 2 / (32*(blocks a:ℝ))) (pairInteraction f U i j) := by
  obtain ⟨m,h⟩ := fitted_cross_decay 3 R hR
  obtain ⟨n,hn⟩ := fitted_domain R hR
  refine ⟨m+n,?_⟩
  intro a am bd f hf reg U i j ne
  constructor
  · intro z hz
    have hx : AnalyticAt ℂ (fun w : ℂ × ℂ => FiniteSource.node U.u i w.1) z :=
      (transformed_analytic hR U i hz.1).comp' analyticAt_fst
    have hy : AnalyticAt ℂ (fun w : ℂ × ℂ => FiniteSource.node U.u j w.2) z :=
      (transformed_analytic hR U j hz.2).comp' analyticAt_snd
    exact (hn a (by omega) bd f hf reg).analytic_mixedPair ne hx hy
      (transformed_bound hR U i hz.1) (transformed_bound hR U j hz.2)
  · intro z hz
    refine (FiniteSource.mixedPair_bound ne (transformed_bound hR U i hz.1)
      (transformed_bound hR U j hz.2) (h a (by omega) bd f hf reg)).trans ?_
    rw [mul_comm (32:ℝ)]
    have eq : 4 * (1/(128*(Saddle.T a.M)^3)) = (1/(Saddle.T a.M)^3)/32 := by
      rw [div_mul_eq_div_div]
      ring
    rw [eq, ←div_div (step a.M^2)]
    exact div_le_div_of_nonneg_right (abs_step_decay a) (by norm_num)

theorem fitted_pair_paired (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (U : Fields a R) (i j : Index a), i ≠ j → ∀ (x : Coord a i) (y : Coord a j),
        Paired R (step a.M ^ 2 / (128*(blocks a:ℝ))) i j x y
          (QuantSeries.pairing R (rawInteraction f U i j) i j x y) := by
  obtain ⟨m,h⟩ := fitted_pair_disk R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg U i j ne x y
  refine ⟨pairInteraction f U i j, ?_,pairing_interaction_eq f U i j x y⟩
  rw [show 4 * (step a.M ^ 2 / (128*(blocks a:ℝ))) = step a.M ^ 2 / (32*(blocks a:ℝ)) by
      rw [div_mul_eq_div_div,div_mul_eq_div_div]; ring]
  exact h a am bd f hf reg U i j ne

#print axioms pairing_interaction_eq
#print axioms fitted_pair_disk
#print axioms fitted_pair_paired
end OPAC038.Torus.Iterated.Fitted.Outside
