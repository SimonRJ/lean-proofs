import TwoStage
import TransferCompact

/-!
# One weighted exterior for the two-stage contour

The combined exterior has one sum over all nonempty subsets of labels.
The same integrable density and the same scale occur in the central
formula and the exterior. The final theorem still needs a construction
of these analytic inputs. No hypothesis about any sign is used.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated
open Tilt Tilt.Sweep Tilt.Growth Shift WindowLaw Reduction Singletons PartitionTail
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

abbrev Deleted (a : Sample) := Finset (Labels.Label a.fittedPlan.ks)
def price {a : Sample} (J : Deleted a) : ℝ :=
  ∑ j ∈ J, (Labels.size a.fittedPlan.ks j : ℝ)

variable {Ω : Type} [MeasureSpace Ω] {a : Sample} {F Q : Ω → ℂ}
  {C : Set Ω} {X : ℝ}

/-- V includes the changed coordinates and volume factors after
    substitution. An additional unit of price is available for them. -/
structure Exterior (a : Sample) (F : Ω → ℂ) (C : Set Ω) (X : ℝ) where
  V : Deleted a → Ω → ℝ
  nn : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), ∀ x, 0 ≤ V J x
  finite : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), Integrable (V J)
  outside : ∀ᵐ x, x ∈ Cᶜ → ∃ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks),
    ‖F x‖ ≤ exp (-6 * price J) * V J x
  compact : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks),
    ∃ D B, CompactComparison a (price J) D B ∧
      (∫ x, V J x) ≤ exp (price J) * D ∧ B ≤ X

theorem Exterior.one (h : Exterior a F C X) (J : Deleted a)
    (hj : J ∈ Labels.choices (Labels.Label a.fittedPlan.ks)) :
    (∫ x, exp (-6 * price J) * h.V J x) ≤
      Labels.penalty (Labels.size a.fittedPlan.ks) J * X := by
  obtain ⟨D,B,comp,t,m⟩ := h.compact J hj
  have bd := comp.estimate.2.2.trans (mul_le_mul_of_nonneg_left m (exp_pos _).le)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (t.trans (mul_le_mul_of_nonneg_left bd (exp_pos _).le)) (exp_pos _).le).trans ?_
  rw [← mul_assoc _ _ X, ← exp_add, ← mul_assoc, ← exp_add,
      show -6*price J + (price J + 4*price J) = -(price J) by ring]
  exact le_rfl

theorem Exterior.bound (h : Exterior a F C X) (mC : MeasurableSet C) (hf : Integrable F)
    (hx : 0 ≤ X) :
    (∫ x in Cᶜ, ‖F x‖) ≤ 2 / (a.M:ℝ)^2 * X := by
  let s := Labels.choices (Labels.Label a.fittedPlan.ks)
  let V (J : Deleted a) (x : Ω) := exp (-6 * price J) * h.V J x
  have hi (J) (hj : J ∈ s) : Integrable (V J) := (h.finite J hj).const_mul _
  have pos (x) (J) (hj : J ∈ s) : 0 ≤ V J x := mul_nonneg (exp_pos _).le (h.nn J hj x)
  have b : (∫ x in Cᶜ, ‖F x‖) ≤ ∫ x, ∑ J ∈ s, V J x := by
    rw [← integral_indicator mC.compl]
    apply integral_mono_ae (hf.norm.indicator mC.compl) (integrable_finset_sum s hi)
    filter_upwards [h.outside] with x ho
    by_cases e : x ∈ Cᶜ
    · obtain ⟨J,hj,point⟩ := ho e
      rw [Set.indicator_of_mem e]
      exact point.trans (single_le_sum (pos x) hj)
    · rw [Set.indicator_of_not_mem e]
      exact sum_nonneg (pos x)
  rw [integral_finset_sum _ hi] at b
  refine b.trans ((sum_le_sum (fun J hj => h.one J hj)).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (Labels.fitted_total a.h a.S.toSampling a.g
    (Saddle.analyticHeights a.h a.S.toSampling a.g)) hx

theorem Exterior.tail (h : Exterior a F C X) (mC : MeasurableSet C) (hf : Integrable F)
    (hx : 0 ≤ X) : 2000 * (∫ x in Cᶜ, ‖F x‖) ≤ X := by
  have hm : (64:ℝ) ≤ a.M := by
    have g := big_M a.S.toSampling
    exact_mod_cast (by omega : 64 ≤ a.M)
  have e : (2000:ℝ) * (2 / (a.M:ℝ)^2) ≤ 1 := by
    have ma : 0 < (a.M:ℝ) := by linarith
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hm]
  calc
    _ ≤ 2000 * (2 / (a.M:ℝ)^2 * X) :=
      mul_le_mul_of_nonneg_left (h.bound mC hf hx) (by norm_num)
    _ ≤ X := by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right e hx).trans_eq (one_mul X)

/-- A change of variables needs the complex and absolute integral on the
    same probability law. No upper or lower bound on either is postulated. -/
structure Central (F : Ω → ℂ) (C : Set Ω) (X : ℝ) where
  Y : Type
  space : MeasurableSpace Y
  ν : @Measure Y space
  probability : @IsProbabilityMeasure Y space ν
  Z : Y → ℂ
  finite : letI := space
           Integrable (fun y => Complex.exp (Z y)) ν
  finiteExp : letI := space
              Integrable (fun y => Real.exp (100001*‖Z y‖)) ν
  moment : letI := space
           (∫ y, Real.exp (100001*‖Z y‖) ∂ν) ≤ 10
  complex_eq : letI := space
               (∫ x in C, F x).re = X * (∫ y, Complex.exp (Z y) ∂ν).re
  norm_eq : letI := space
            (∫ x in C, ‖F x‖) = X * (∫ y, ‖Complex.exp (Z y)‖ ∂ν)

theorem Central.bounds (h : Central F C X) (hx : 0 ≤ X) :
    1999 * X ≤ 2000 * (∫ x in C, F x).re ∧ (∫ x in C, ‖F x‖) ≤ 2 * X := by
  letI := h.space
  letI := h.probability
  have p := integrated_phase h.ν h.Z h.finite h.finiteExp h.moment
  rw [h.complex_eq,h.norm_eq]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p.1 hx]
  · linarith only [mul_le_mul_of_nonneg_left p.2 hx]

section geometry
open Spread
variable {r : ℕ}

/-- A bound uniform in the common rotation. -/
theorem probe_global (ρ : Radii) (x : T r)
    (hn : ∀ i : Fin r, ‖wave ρ i (-1) x‖ ≤ 5/4)
    (hp : ∀ i : Fin r, ‖wave ρ i 1 x‖ ≤ 5/4) :
    ‖probe ρ x - (((r:ℝ)^2:ℝ):ℂ)‖ ≤ 3*(r:ℝ)^2 := by
  have b (k : ℤ) (h : ∀ i : Fin r, ‖wave ρ i k x‖ ≤ 5/4) :
      ‖S ρ k x‖ ≤ (r:ℝ)*(5/4) := by
    rw [sum_form]
    apply (norm_sum_le _ _).trans
    have eq := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => h i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using eq
  apply (norm_sub_le _ _).trans
  rw [probe,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have hc := mul_le_mul (b _ hn) (b _ hp) (norm_nonneg _) (by positivity)
  linarith only [hc,sq_nonneg (r:ℝ)]

theorem probe_central (ρ : Radii) (x : T r)
    (hn : ∀ i : Fin r, ‖wave ρ i (-1) x‖ ≤ 5/4)
    (hc : ∃ z : ℂ, ∀ i : Fin r, ‖wave ρ i 1 x - z‖ ≤ 1/100) :
    ‖probe ρ x - (((r:ℝ)^2:ℝ):ℂ)‖ ≤ (r:ℝ)^2/1000 := by
  obtain ⟨z,c⟩ := hc
  let D := Chart.plain r ρ
  have h : Near D x (1/500) := by
    intro i j
    have d : ‖entry D 1 x j - entry D 1 x i‖ ≤ 1/50 := by
      have u := norm_sub_le_norm_sub_add_norm_sub (wave ρ j 1 x) z (wave ρ i 1 x)
      rw [norm_sub_rev z] at u
      change ‖wave ρ j 1 x - wave ρ i 1 x‖ ≤ _
      linarith only [u,c i,c j]
    have eq : entry D (-1) x i - entry D (-1) x j =
        entry D (-1) x i * entry D (-1) x j * (entry D 1 x j - entry D 1 x i) := by
      rw [mul_sub,mul_assoc,Spread.inverse,mul_one,mul_comm (entry D (-1) x i),
        mul_assoc,Spread.inverse,mul_one]
    rw [eq,norm_mul,norm_mul]
    have m (i) : ‖entry D (-1) x i‖ ≤ 5/4 := hn i
    exact (mul_le_mul (mul_le_mul (mul_le_mul (m i) (m j) (norm_nonneg _)
      (by norm_num)) d (norm_nonneg _) (by norm_num)) d (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  have q := quantitative D x h
  push_cast
  change ‖Chart.pair D x - (r:ℂ)^2‖ ≤ _
  linarith only [q]
end geometry

/-- Central and exterior inputs on a common deformed torus. The density
    is fixed by the stage rather than an arbitrary pair of functions. -/
structure Analytic (a : Sample) (f : ℕ → ℕ) where
  i : ℕ
  j : ℕ
  D : Stage.Param (T i × T j) (rank a.row)
  C : Set (T i × T j)
  mC : MeasurableSet C
  X : ℝ
  pos : 0 < X
  inv : ∀ x, ∀ k : Fin (rank a.row), ‖wave (D.radius x) k (-1) (D.angle x)‖ ≤ 5/4
  direct : ∀ x, ∀ k : Fin (rank a.row), ‖wave (D.radius x) k 1 (D.angle x)‖ ≤ 5/4
  cluster : ∀ x ∈ C, ∃ z : ℂ, ∀ k : Fin (rank a.row),
    ‖wave (D.radius x) k 1 (D.angle x) - z‖ ≤ 1/100
  core : Central (Stage.density a.n f a.row a.ks D) C X
  exterior : Exterior a (Stage.density a.n f a.row a.ks D) C X

theorem Analytic.comparison {f : ℕ → ℕ} (h : Analytic a f) :
    Comparison a.n a.row a.ks f := by
  have t := Stage.moments_AB a.n f a.row a.ks h.D a.len a.same
  obtain ⟨c,b⟩ := h.core.bounds h.pos.le
  apply compare_of_stage h.D a.len a.same (X:=h.X) (C:=h.C)
  exact ⟨h.pos,sq_nonneg _,h.mC,t.1,t.2.1,c,b,h.exterior.tail h.mC t.1 h.pos.le,
    fun x hx => probe_central _ _ (h.inv x) (h.cluster x hx),
    fun x => probe_global _ _ (h.inv x) (h.direct x)⟩

/-- Quantify only over sampled profiles satisfying the proved simultaneous
    estimates. The row, angular rank bound and exception allowance are fixed. -/
def LocalTask (a : Sample) : Prop :=
  ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f → Nonempty (Analytic a f)

theorem fitted_coverage (h : LocalTask a) :
    Coverage a.n a.M a.row a.ks (reject (index a.u)) := by
  refine ⟨a.S.large,a.S.lowerSquare,a.S.upperSquare,a.fit.valid,a.fit.last,
    a.fit.lower,a.fit.upper,?_,?_⟩
  · have := a.S.both
    omega
  · intro f prof w g
    have b : 64 ≤ a.u := by have q := a.h; unfold Saddle.threshold at q; omega
    obtain ⟨c⟩ := h f prof (regular b a.S.toSampling prof (by simp [eligible,w,g]))
    exact c.comparison

theorem cofinal_task (h : ∀ B, ∃ a : Sample, B ≤ a.n ∧ LocalTask a) :
    CofinalComparison := by
  intro B
  obtain ⟨b,hb,q⟩ := h B
  exact ⟨b.n,b.M,b.row,b.ks,reject (index b.u),hb,fitted_coverage q⟩

theorem disproof_of_local (h : ∀ B, ∃ a : Sample, B ≤ a.n ∧ LocalTask a) :
    ¬EventualMaximum := consequence (cofinal_task h)

theorem disproof_of_uniform (h : ∀ a, LocalTask a) : ¬EventualMaximum := by
  apply disproof_of_local
  intro B
  obtain ⟨b,hb⟩ := Sample.unbounded B
  exact ⟨b,hb,h b⟩

end OPAC038.Torus.Iterated
