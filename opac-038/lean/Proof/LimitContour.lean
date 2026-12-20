import LimitIntegrals
import TwoStage

/-!
# Varying-error estimates for the actual Laurent coefficient integrals

Only the relative tail and the variation of Q on the core need to
vanish. The real and absolute central margins remain fixed. -/
noncomputable section
open Topology Filter MeasureTheory Real UnitAddTorus
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction SignCharacter
open Torus Torus.Iterated EqualBlock Reflection
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

section Mass
variable {Ω : Type} [MeasureSpace Ω] {F Q : Ω → ℂ} {C : Set Ω} {X q η : ℝ}

/-- A quantitative comparison that allows the degree to vary. -/
structure Relative (F Q : Ω → ℂ) (C : Set Ω) (X q η : ℝ) : Prop where
  positive : 0 < X
  measurable : MeasurableSet C
  core : 1999 * X ≤ 2000 * (∫ z in C, F z).re
  absolute : (∫ z in C, ‖F z‖) ≤ 2 * X
  tail : (∫ z in Cᶜ, ‖F z‖) ≤ η * X
  near : ∀ z ∈ C, ‖Q z - (q : ℂ)‖ ≤ η * q
  broad : ∀ z, ‖Q z - (q : ℂ)‖ ≤ 3 * q

theorem relative_mass (h : Relative F Q C X q η) (hq : 0 ≤ q)
    (lo : 0 ≤ η) (hi : η ≤ 1/2000)
    (hf : Integrable F) (hg : Integrable (fun z => Q z * F z)) :
    X ≤ 2*(∫ z, F z).re ∧
    ‖(∫ z, Q z * F z) - (q : ℂ) * (∫ z, F z)‖ ≤ 5*η*q*X := by
  have s : MainMass F Q C X q :=
    ⟨h.positive,hq,h.measurable,hf,hg,h.core,h.absolute,
      by linarith only [h.tail,mul_le_mul_of_nonneg_right hi h.positive.le],
      fun z hz => (h.near z hz).trans (by linarith only [mul_le_mul_of_nonneg_right hi hq,hq]),
      h.broad⟩
  refine ⟨by linarith only [s.positive_real,h.positive],?_⟩
  have diff : Integrable (fun z => ‖Q z * F z - (q : ℂ) * F z‖) :=
    (hg.sub (hf.const_mul (q : ℂ))).norm
  have b := norm_integral_le_integral_norm (μ := volume)
    (fun z => Q z * F z - (q : ℂ) * F z)
  rw [integral_sub hg (hf.const_mul (q : ℂ)),integral_const_mul,
    ← integral_add_compl h.measurable diff] at b
  have d := (s.bound_piece C h.measurable (η*q) h.near).trans
    (mul_le_mul_of_nonneg_left h.absolute (mul_nonneg lo hq))
  have g := (s.bound_piece Cᶜ h.measurable.compl (3*q) (fun z _ => h.broad z)).trans
    (mul_le_mul_of_nonneg_left h.tail (by positivity))
  linarith only [b,d,g]

theorem stage_ratios {n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}
    (D : Stage.Param Ω (rank row)) (len : ks.sum = rank row)
    (same : matchesAt (target row) 0 ks)
    (h : Relative (Stage.density n f row ks D) (Stage.pair D) C X ((rank row:ℝ)^2) η)
    (lo : 0 ≤ η) (hi : η ≤ 1/2000) :
    Ratios (A n row f) (B n row f) ((rank row:ℝ)^2) (5*η*(rank row:ℝ)^2) := by
  obtain ⟨hf,hg,fa,fb⟩ := Stage.moments_AB n f row ks D len same
  obtain ⟨a,b⟩ := relative_mass h (by positivity) lo hi hf hg
  rw [fa] at a
  rw [fa,fb] at b
  have eq (m : ℕ) (j : ℤ) : (m:ℂ)*(j:ℂ)=((m:ℝ)*(j:ℝ):ℝ) := by push_cast; rfl
  rw [eq,Complex.ofReal_re] at a
  rw [eq,eq,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at b
  exact ⟨mass ks,X,by exact_mod_cast EqualBlock.positive ks,h.positive,a,b⟩
end Mass

/-- One integer row in each degree. The chart and central mass may depend
    on the column. The error bound applies uniformly to retained columns. -/
structure Charts (e : ℕ → List ℕ) (x : ℝ) : Prop where
  valid : ∀ᶠ n in atTop, Valid n (e n)
  last : ∀ᶠ n in atTop, (e n).getLast? = some 1
  rk : Tendsto (fun n => square e n / √(n:ℝ)) atTop (𝓝 x)
  controls : ∃ (bad : ℕ → P → Bool) (η : ℕ → ℝ),
    Tendsto (badShare bad) atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ f, Profile n f → bad n f = false →
      1 ≤ f 1 ∧ ∃ (ks : List ℕ) (i j : ℕ) (D : Stage.Param (T i × T j) (rank (e n)))
        (C : Set (T i × T j)) (X : ℝ),
        ks.sum = rank (e n) ∧ matchesAt (target (e n)) 0 ks ∧
        Relative (Stage.density n f (e n) ks D) (Stage.pair D) C X (square e n) |η n|

theorem Charts.asymptotic {e : ℕ → List ℕ} {x : ℝ} (h : Charts e x) : Asymptotic e x := by
  obtain ⟨bad,η,hb,he,hc⟩ := h.controls
  refine ⟨h.valid,h.last,h.rk,bad,fun n => 5 * |η n| * (square e n / √(n:ℝ)),hb,?_,?_⟩
  · simpa only [abs_zero,mul_zero,zero_mul] using (he.abs.const_mul 5).mul h.rk
  · have ne := he.abs
    rw [abs_zero] at ne
    filter_upwards [hc,eventually_gt_atTop 0,ne.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/2000 by norm_num))] with n hn np hi
    intro f pf ok
    obtain ⟨one,ks,i,j,D,C,X,len,same,g⟩ := hn f pf ok
    have z : 0 < √(n:ℝ) := by positivity
    have q : 0 ≤ square e n := sq_nonneg _
    have w : |5 * |η n| * (square e n / √(n:ℝ))| * √(n:ℝ) = 5 * |η n| * square e n := by
      rw [abs_of_nonneg (by positivity),mul_assoc (5 * |η n|), div_mul_cancel₀ _ z.ne']
    rw [w]
    exact ⟨one,stage_ratios D len same g (abs_nonneg _) hi.le⟩

theorem Charts.limits (hcum : CumLaw) {e : ℕ → List ℕ} {x : ℝ}
    (hx : 0 < x) (h : Charts e x) :
    Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 (predicted x)) ∧
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) :=
  h.asymptotic.limits hcum hx

theorem Charts.disproof (hcum : CumLaw) {e : ℕ → List ℕ}
    (h : Charts e (16/25)) : ¬ EventualMaximum :=
  h.asymptotic.disproof hcum

#print axioms relative_mass
#print axioms stage_ratios
#print axioms Charts.asymptotic
#print axioms Charts.limits
#print axioms Charts.disproof
end OPAC038.Limit
