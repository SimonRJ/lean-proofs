import QuantAverageCore

/-! The self-interaction in the denominator correction decays with step. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace LaterAbel

theorem avg_single {ι κ : Type} [Fintype ι] [LinearOrder ι] {s : FiniteSource ι κ}
    {R : ℝ} {μ : ι → Measure ℂ} [∀ i, IsProbabilityMeasure (μ i)]
    (h : s.Hierarchy (40*R)) (u : ι → Disk R) (k : κ)
    (hu : 1/2 ≤ ‖s.P μ u k‖) (i : ι) (hi : i ≠ s.top) (hs : 0 < s.size i)
    {z : ℂ} (hz : ‖z‖ ≤ 40*R) (hy : ∀ᵐ y ∂μ i, ‖y‖ ≤ 40*R) :
    ‖s.priced μ u k i z i‖ ≤
      4*(40*R+1)^2*(s.width i)^2/(s.previous i)^2 *
        ((s.multiplicity k:ℝ)*((s.frequency k:ℝ)^2 * exp (-(s.frequency k:ℝ)*s.depth i/2))) := by
  have n : 0 < (s.size i:ℝ) := by exact_mod_cast hs
  have d := h.before i hi
  have x := h.A_later k i hi hz
  have y := s.avgA_le μ k i hy (fun y hy => h.A_later k i hi hy)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s.size i:ℝ)^2)
  refine (s.priced_term μ u k i z i n hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul x y (norm_nonneg _) ((norm_nonneg _).trans x))
    (by positivity : (0:ℝ) ≤ 4*(s.multiplicity k:ℝ))).trans_eq ?_
  rw [show exp (-(s.frequency k:ℝ)*s.depth i/2) = exp (-(s.frequency k:ℝ)*s.depth i/4)^2 by
    rw [sq,← Real.exp_add]; congr 1; ring]
  rw [← sq_abs (s.width i)]
  generalize |s.width i| = t
  field_simp
  <;> ring

end LaterAbel

theorem average_step {a : Sample} {f : ℕ → ℕ} {R : ℝ}
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (reg : Sweep.Regular (index a.u) a.M f)
    (h : Safe a f R) (h40 : (fittedSource a f).Hierarchy (40*R))
    (u : Index a → Disk R) (hu : ‖u‖ ≤ 1/8)
    (i : Fin a.tail.length) {z : ℂ} (hz : ‖z‖ ≤ 40*R) :
    let s := fittedSource a f
    ‖∑ k, s.priced (laws a R) u k i.succ z i.succ‖ ≤
      80000*(40*R+1)^2 * step a.M := by
  let s := fittedSource a f
  have sn : i.succ ≠ s.top := Fin.succ_ne_zero i
  have ss : 0 < s.size i.succ := by
    have eq : s.size i.succ = laterDim a i := (suffix_size a i).symm
    rw [eq]; exact (laterRank a i).2.1
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a h.widths.one
  have lb := h.hierarchy.lower (laws a R) (support a h.widths.one)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ =>
      LaterAbel.avg_single h40 u k (lb u hu k) i.succ sn ss hz
        ((support a h.widths.one i.succ).mono fun y h => h.trans (by linarith only [h40.nonneg]))).trans ?_)
  rw [← Finset.mul_sum, width_later, depth_later]
  have eq : (fittedSource a f).previous i.succ = (laterBefore a i:ℝ) := fitted_previous a i
  rw [eq]
  exact (mul_le_mul_of_nonneg_left (LaterAbel.second reg i) (by positivity)).trans
    (LaterAbel.absorb (later_pos a i) (by exact_mod_cast (laterRank a i).1)
      (LaterAbel.sigma_over_prefix a i bd))

theorem average_diagonal (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (u : Index a → Disk R), ‖u‖ ≤ 1/8 →
          ∀ i : Index a, i ≠ first a → ∀ z : ℂ, ‖z‖ ≤ 40*R →
            ‖∑ k, s.priced (laws a R) u k i z i‖ ≤ 1/64 := by
  obtain ⟨m₁,h₁⟩ := fitted_safe R hR
  obtain ⟨m₂,h₂⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨m₃,h₃⟩ := later_step_small (64*80000*(40*R+1)^2)
  refine ⟨m₁+m₂+m₃,?_⟩
  intro a hm bd f hf reg
  dsimp only
  intro u hu i hi z hz
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ i =>
    have hl := average_step bd reg (h₁ a (by omega) bd f hf reg)
      (h₂ a (by omega) bd f hf reg) u hu i hz
    exact hl.trans (by linarith only [h₃ a (by omega)])


#print axioms LaterAbel.avg_single
#print axioms average_diagonal
end OPAC038.Torus.Iterated.Fitted.Outside

