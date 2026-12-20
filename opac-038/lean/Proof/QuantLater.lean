import QuantLaterAbel
import FittedSafe
import QuantCrossA

/-! The diagonal power part of the exact secant at every later index.
Both fields and both spatial arguments may be chosen independently.
The coefficient is O_R(step), with a uniform threshold for all regular
profiles on the fitted samples. -/
noncomputable section
open Finset Real MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

namespace LaterAbel

private theorem scalar {x y b u v A B d k t H : ℝ}
    (hb : 0 ≤ b) (ha : 0 < A) (hB : 0 < B)
    (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) (h0 : 0 ≤ x) (h1 : 0 ≤ y)
    (hx : x ≤ B/A * H * |t| * k * exp (-k*d/4))
    (hy : y ≤ B/A * H * |t| * k * exp (-k*d/4)) :
    b*x/B^2/(u*v)*y ≤ 4*H^2*t^2/A^2 * (b*(k^2*exp (-k*d/2))) := by
  let W := B/A * H * |t| * k * exp (-k*d/4)
  have hw : 0 ≤ W := h0.trans hx
  have uv : 1/4 ≤ u*v := by
    have u0 : 0 ≤ u := by linarith only [hu]
    exact le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2*(1/2)) (mul_le_mul hu hv (by norm_num) u0)
  have q : b*x/B^2/(u*v) ≤ b*W/B^2/(1/4) := by
    have n := div_le_div_of_nonneg_left (by positivity : 0 ≤ b*x/B^2)
      (by norm_num) uv
    exact n.trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hb) (by positivity)) (by norm_num))
  refine (mul_le_mul q hy h1 (by positivity)).trans_eq ?_
  have ex : exp (-k*d/2) = exp (-k*d/4)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [ex]
  calc
    _ = 4*H^2*|t|^2/A^2 * (b*(k^2*exp (-k*d/4)^2)) := by
      unfold W
      generalize |t| = tw
      field_simp
      <;> ring
    _ = _ := by rw [sq_abs]

theorem single {ι κ : Type} [Fintype ι] [LinearOrder ι] {s : FiniteSource ι κ}
    {R : ℝ} {μ : ι → Measure ℂ}
    (h : s.Hierarchy (40*R)) (u v : ι → Disk R) (k : κ)
    (hu : 1/2 ≤ ‖s.P μ u k‖) (hv : 1/2 ≤ ‖s.P μ v k‖)
    (i : ι) (hi : i ≠ s.top) (hs : 0 < s.size i)
    {z y : ℂ} (hz : ‖z‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) :
    ‖s.coeff μ u v k i z * s.A k i y‖ ≤
      4*(40*R+1)^2*(s.width i)^2/(s.previous i)^2 *
        ((s.multiplicity k:ℝ)*((s.frequency k:ℝ)^2 * exp (-(s.frequency k:ℝ)*s.depth i/2))) := by
  simp only [FiniteSource.coeff, FiniteSource.num, norm_mul, norm_neg, norm_div,
    norm_pow, Complex.norm_natCast]
  exact scalar (Nat.cast_nonneg _) (h.before i hi) (by exact_mod_cast hs)
    hu hv (norm_nonneg _) (norm_nonneg _) (h.A_later k i hi hz) (h.A_later k i hi hy)

theorem sigma_over_prefix (a : Sample) (i : Fin a.tail.length)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M) :
    (laterSigma a widthJ i)^2 * a.M ≤ 100*step a.M * (laterBefore a i:ℝ)^2 := by
  have mp : 0 < (a.M:ℝ) := by
    exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  obtain ⟨_,_,hi,_⟩ := laterSigma_bounds a i widthJ widthJ_bounds bd
  have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have bp : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have rat := (div_le_iff₀ ap).mp (laterRatio_bounds a i).2
  have v := (step_small (Saddle.initial a.h) a.S.toSampling).2
  have b : (laterBefore a i:ℝ) + laterDim a i ≤ 2 * laterBefore a i := by
    linarith only [ap,rat,mul_le_mul_of_nonneg_right v ap.le]
  refine ((le_div_iff₀ mp).mp hi).trans ?_
  linarith only [mul_le_mul_of_nonneg_right rat (show 0 ≤ 2*(laterBefore a i:ℝ) by positivity),
    mul_le_mul_of_nonneg_left b bp.le]

theorem absorb {d t H A M v : ℝ} (hd : 0 < d) (ha : 0 < A)
    (h : t^2*M ≤ 100*v*A^2) :
    4 * H^2 * (d*t)^2/A^2 * (200 * M/d^2) ≤ 80000 * H^2 * v := by
  calc
    _ = 800 * H^2/A^2 * (t^2*M) := by field_simp; ring
    _ ≤ 800 * H^2/A^2 * (100*v*A^2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring

end LaterAbel

theorem later_power_step {a : Sample} {f : ℕ → ℕ} {R : ℝ}
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (reg : Sweep.Regular (index a.u) a.M f)
    (h : Safe a f R) (h40 : (fittedSource a f).Hierarchy (40*R))
    (u v : Index a → Disk R) (hu : ‖u‖ ≤ 1/8) (hv : ‖v‖ ≤ 1/8)
    (i : Fin a.tail.length) {z y : ℂ} (hz : ‖z‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) :
    let s := fittedSource a f
    ‖∑ k, s.coeff (laws a R) u v k i.succ z * s.A k i.succ y‖ ≤
      80000*(40*R+1)^2 * step a.M := by
  let s := fittedSource a f
  have sn : i.succ ≠ s.top := Fin.succ_ne_zero i
  have ss : 0 < s.size i.succ := by
    have eq : s.size i.succ = laterDim a i := (suffix_size a i).symm
    rw [eq]; exact (laterRank a i).2.1
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a h.widths.one
  have lb := h.hierarchy.lower (laws a R) (support a h.widths.one)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ =>
      LaterAbel.single h40 u v k (lb u hu k) (lb v hv k) i.succ sn ss hz hy).trans ?_)
  rw [← Finset.mul_sum, width_later, depth_later]
  have eq : (fittedSource a f).previous i.succ = (laterBefore a i:ℝ) := fitted_previous a i
  rw [eq]
  exact (mul_le_mul_of_nonneg_left (LaterAbel.second reg i) (by positivity)).trans
    (LaterAbel.absorb (later_pos a i) (by exact_mod_cast (laterRank a i).1)
      (LaterAbel.sigma_over_prefix a i bd))

theorem later_power_bound (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (u v : Index a → Disk R), ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
          ∀ i : Index a, i ≠ first a → ∀ z y : ℂ, ‖z‖ ≤ 40*R → ‖y‖ ≤ 40*R →
            ‖∑ k, s.coeff (laws a R) u v k i z * s.A k i y‖ ≤ 1/16 := by
  obtain ⟨m₁,h₁⟩ := fitted_safe R hR
  obtain ⟨m₂,h₂⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨m₃,h₃⟩ := later_step_small (16*80000*(40*R+1)^2)
  refine ⟨m₁+m₂+m₃,?_⟩
  intro a hm bd f hf reg
  dsimp only
  intro u v hu hv i hi z y hz hy
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ i =>
    have hl := later_power_step bd reg (h₁ a (by omega) bd f hf reg)
      (h₂ a (by omega) bd f hf reg) u v hu hv i hz hy
    exact hl.trans (by linarith only [h₃ a (by omega)])

#print axioms LaterAbel.single
#print axioms later_power_step
#print axioms later_power_bound
end OPAC038.Torus.Iterated.Fitted.Outside

