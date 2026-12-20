import Dominance
import Deformation

/-!
# Limits of exact contours and quantitative geometric bounds

The convergence and domination fields of Limit.Data must be established
for a concrete approximation. They do not mention the character values.
-/
noncomputable section
open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate
namespace OPAC038.Torus
open Character Reflection EqualBlock WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r : ℕ}

namespace Limit
open Filter Topology Chart

/-- Approximation of a contour by exact charts. The majorant bounds only
    the Jacobians. No bound on a character integral is assumed. -/
structure Data (r : ℕ) where
  seq : ℕ → Param r
  R : T r → Radii
  J : T r → ℂ
  major : T r → ℝ
  C : Fin r → ℤ → ℝ
  cont : ∀ i, Continuous (fun x => (R x i : ℂ))
  ji : Integrable J
  mi : Integrable major
  bound : ∀ n, ∀ᵐ x, ‖(seq n).jac x‖ ≤ major x
  waveBound : ∀ n x (i : Fin r) k, ‖wave ((seq n).radius x) i k x‖ ≤ C i k
  radii : ∀ᵐ x, ∀ i : Fin r, Tendsto (fun n => ((seq n).radius x i : ℂ))
    atTop (𝓝 (R x i : ℂ))
  jacobians : ∀ᵐ x, Tendsto (fun n => (seq n).jac x) atTop (𝓝 (J x))

variable (L : Data r)

theorem cont (i : ℕ) (k : ℤ) : Continuous (fun x => wave (L.R x) i k x) := by
  by_cases h : i < r
  · simp only [wave,dif_pos h]
    exact ((L.cont i).zpow₀ k (fun x => Or.inl (Units.ne_zero _))).mul
      ((fourier k).continuous.comp (continuous_apply _))
  · simp only [wave,dif_neg h]; exact continuous_const

def prodBound (e : Exp) := ∏ i : Fin r, L.C i (-(e i))

theorem bound_prod (e : Exp) (n : ℕ) (x : T r) :
    ‖kern (L.seq n) e x‖ ≤ prodBound L e := by
  unfold kern mon prodBound
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => L.waveBound n x i _)

theorem converge (e : Exp) :
    ∀ᵐ x, Tendsto (fun n => kern (L.seq n) e x * (L.seq n).jac x) atTop
      (𝓝 (mon (L.R x) e x * L.J x)) := by
  filter_upwards [L.radii,L.jacobians] with x hx jx
  refine Tendsto.mul ?_ jx
  unfold kern mon
  apply tendsto_finset_prod
  intro i _
  simp only [wave,dif_pos i.isLt]
  exact ((hx i).zpow₀ _ (Or.inl (Units.ne_zero _))).mul tendsto_const_nhds

theorem moments (e : Exp) :
    (∫ x, mon (L.R x) e x * L.J x) = (delta r e : ℂ) := by
  have a := tendsto_integral_of_dominated_convergence
    (F := fun n x => kern (L.seq n) e x * (L.seq n).jac x)
    (fun x => prodBound L e * L.major x)
    (fun n => (times (kc (L.seq n) e) (L.seq n).intJac).aestronglyMeasurable)
    (L.mi.const_mul _) (fun n => ?_) (converge L e)
  · have b (n : ℕ) : (∫ x, kern (L.seq n) e x * (L.seq n).jac x) =
        (delta r e : ℂ) := (L.seq n).moments e
    simp only [b] at a
    exact tendsto_nhds_unique a tendsto_const_nhds
  · filter_upwards [L.bound n] with x hx
    rw [norm_mul]
    have g := bound_prod L e n x
    exact mul_le_mul g hx (norm_nonneg _) ((norm_nonneg _).trans g)

def param : Param r where
  radius := L.R
  jac := L.J
  cont := cont L
  intJac := L.ji
  moments := moments L

end Limit

namespace Cluster
open Spread Chart

/-- Uniform bounds for the nodes and their inverses cost at most 9 in
    the global pair estimate. -/
theorem global_bound (D : Param r) (x : T r)
    (hb : ∀ i : Fin r, ‖entry D 1 x i‖ ≤ 3/2)
    (hi : ∀ i : Fin r, ‖entry D (-1) x i‖ ≤ 3/2) : Near D x 9 := by
  intro i j
  have a := (norm_sub_le _ _).trans (add_le_add (hi i) (hi j))
  have b := (norm_sub_le _ _).trans (add_le_add (hb j) (hb i))
  exact (mul_le_mul a b (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- The centre can move with x. Only the forward nodes need to cluster. -/
theorem local_bound (D : Param r) (x : T r) (z : ℂ)
    (hi : ∀ i : Fin r, ‖entry D (-1) x i‖ ≤ 3/2)
    (hc : ∀ i : Fin r, ‖entry D 1 x i - z‖ ≤ 1/60) : Near D x (1/400) := by
  intro i j
  have t : ‖entry D 1 x j - entry D 1 x i‖ ≤ 1/30 := by
    have a := norm_sub_le (entry D 1 x j - z) (entry D 1 x i - z)
    rw [sub_sub_sub_cancel_right] at a
    linarith only [a,hc i,hc j]
  have a : entry D (-1) x i - entry D (-1) x j =
      entry D (-1) x i * entry D (-1) x j * (entry D 1 x j - entry D 1 x i) := by
    rw [mul_sub,mul_assoc,inverse,mul_one,mul_comm (entry D (-1) x i),
      mul_assoc,inverse,mul_one]
  rw [a,norm_mul,norm_mul]
  have u := mul_le_mul (hi i) (hi j) (norm_nonneg _) (by norm_num)
  have v := mul_le_mul u t (norm_nonneg _) (by norm_num)
  exact (mul_le_mul v t (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Cluster

namespace Limit
open Dominance Deformation Chart Spread

/-- Smooth approximants yield exact charts even if the limiting
    displacement is not twice differentiable. -/
theorem sufficient {n : ℕ} {row ks : List ℕ} {μ : ℕ → ℕ}
    (L : Data (rank row)) (k : ℕ) (U V : T (rank row) → ℝ)
    (w : Fin k → ℝ) (Y : Fin k → T (rank row) → ℝ)
    (h : Model (Limit.param L) (density n μ row ks (Limit.param L)) U V w Y) :
    Controlled n row ks μ :=
  ⟨Limit.param L,U,V,k,w,Y,h⟩

/-- Smooth version of the torus character formula. -/
theorem smooth_character (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (D : Smooth (rank row)) (ρ : Radii)
    (last : row.getLast? = some 1) (hm : 1 ≤ μ 1)
    (lim : ks.sum = rank row) (same : matchesAt (target row) 0 ks) :
    let P := Deformation.param D ρ
    (∫ x, ((μ 1 : ℂ) - pair P x) * density n μ row ks P x) =
      (mass ks : ℂ) * (Character.value n row μ : ℂ) := by
  intro P
  obtain ⟨hf,hp,fa,fb⟩ := moments_AB n μ row ks P lim same
  simp_rw [sub_mul]
  rw [integral_sub (hf.const_mul (μ 1:ℂ)) hp,integral_const_mul,fa,fb,
    WindowLaw.identity n row μ last hm]
  push_cast
  ring

/-- Character formula on the limiting contour. -/
theorem limit_character (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (L : Data (rank row))
    (last : row.getLast? = some 1) (hm : 1 ≤ μ 1)
    (lim : ks.sum = rank row) (same : matchesAt (target row) 0 ks) :
    let P := Limit.param L
    (∫ x, ((μ 1 : ℂ) - pair P x) * density n μ row ks P x) =
      (mass ks : ℂ) * (Character.value n row μ : ℂ) := by
  intro P
  obtain ⟨hf,hp,fa,fb⟩ := moments_AB n μ row ks P lim same
  simp_rw [sub_mul]
  rw [integral_sub (hf.const_mul (μ 1:ℂ)) hp,integral_const_mul,fa,fb,
    WindowLaw.identity n row μ last hm]
  push_cast
  ring

end Limit

end OPAC038.Torus
