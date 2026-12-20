import Damping

/-!
# Integrating the bound and constructing a model from a narrow sector

For any measurable separated region we get a direct estimate of absolute
mass. A sufficient, still open comparison between the resulting bound,
a residual integral and a core integral is given by Sector.controlled.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons
open Chord
variable {d n M : ℕ} {f : ℕ → ℕ}

open MeasureTheory Torus Torus.Chart Torus.Spread Torus.Dominance WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

namespace Sector
open Damping

variable {r : ℕ}

theorem disc_cont (P : Param r) (ps : List Reflection.Pair) :
    Continuous (fun x => discriminant (P.radius x) ps x) := by
  exact continuous_list_prod (f:=fun p x => weyl (P.radius x) p x) ps
    (fun p _ => continuous_const.sub ((P.cont p.1 _).mul (P.cont p.2 _)))

theorem size_cont (P : Param r) (k : ℤ) :
    Continuous (fun x => Torus.S (P.radius x) k x) := by
  simp_rw [Spread.sum_form]
  exact continuous_finset_sum _ (fun i _ => P.cont i _)

theorem radial_cont (P : Param r) (k : ℕ) :
    Continuous (fun x => radial (P.radius x) x k) :=
  continuous_finset_sum _ (fun i _ => (P.cont i 1).norm.pow k)

theorem raw_cont (P : Param r) (n : ℕ) (f : ℕ → ℕ) :
    Continuous (fun x => raw (P.radius x) x n f) :=
  continuous_finset_prod _ (fun k _ => ((radial_cont P k).pow 2).pow (f k))

variable {row ks : List ℕ}
theorem root_int (n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) (P : Param (rank row)) :
    Integrable (fun x => √(major n f row ks P x)) := by
  let base := fun x =>
    ‖kern P (Character.target row) x‖^2 *
    (‖discriminant (P.radius x) (EqualBlock.reverseAll 0 ks) x‖^2 *
      ((‖Torus.S (P.radius x) 1 x‖^2)^(f 1-1) * raw (P.radius x) x n f *
        ‖discriminant (P.radius x) (Reflection.roots (rank row)) x‖^2))
  have cb : Continuous base :=
    ((kc P _).norm.pow 2).mul (((disc_cont P _).norm.pow 2).mul
      (((((size_cont P _).norm.pow 2).pow _).mul (raw_cont P _ _)).mul
        ((disc_cont P _).norm.pow 2)))
  have eq (x) : √(major n f row ks P x) = √(base x) * ‖P.jac x‖ := by
    change √(base x * ‖P.jac x‖^2) = _
    rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  simp_rw [eq]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cb.sqrt.continuousOn
  exact P.intJac.norm.bdd_mul cb.sqrt.aestronglyMeasurable
    ⟨C,fun x => hC x (Set.mem_univ _)⟩

def cost (d : ℕ) (ρ : Radii) (x : T r) (s : ℕ) :=
  amp*scale d*separation (floorShare ρ x s) (directions ρ x) s / 524288

theorem pointwise (S : Sampling d n M) (g : Estimates d f)
    (hr : 0 < rank row) (P : Param (rank row)) (x : T (rank row))
    (s : ℕ) (lo : 2^d ≤ s) (hi : s ≤ scale d) :
    ‖density n f row ks P x‖ ≤
      exp (-(cost d (P.radius x) x s)) * √(major n f row ks P x) := by
  have b := Real.sqrt_le_sqrt (density_bound S g row ks hr P x s lo hi)
  have a : gain d (P.radius x) x s = exp (-(cost d (P.radius x) x s))^2 := by
    unfold gain cost
    rw [pow_two,← exp_add]
    congr 1
    ring
  rw [Real.sqrt_sq (norm_nonneg _),a,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (exp_pos _).le] at b
  exact b

theorem integral_bound (S : Sampling d n M) (g : Estimates d f)
    (hr : 0 < rank row) (P : Param (rank row))
    (lim : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (A : Set (T (rank row))) (ha : MeasurableSet A) (h : ℝ)
    (sep : ∀ x ∈ A, ∃ s, 2^d ≤ s ∧ s ≤ scale d ∧ h ≤ cost d (P.radius x) x s) :
    (∫ x in A, ‖density n f row ks P x‖) ≤ exp (-h) *
      (∫ x in A, √(major n f row ks P x)) := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on (moments_AB n f row ks P lim same).1.norm.integrableOn
    ((root_int n f row ks P).const_mul _).integrableOn ha
  intro x hx
  obtain ⟨s,u,v,w⟩ := sep x hx
  exact (pointwise S g hr P x s u v).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg w)) (Real.sqrt_nonneg _))

/-- A narrow sector on a cluster is enough. The reference density is the
    actual modulus on the cluster, and there is just one constant test. -/
theorem core_model {P : Param r} {F : T r → ℂ} (hi : Integrable F)
    {C : Set (T r)} (hc : MeasurableSet C)
    (pos : 0 < ∫ x in C, ‖F x‖)
    (small : 10000*(∫ x in Cᶜ, ‖F x‖) ≤ ∫ x in C, ‖F x‖)
    (glob : ∀ x, Near P x 9)
    (clust : ∀ x ∈ C, Near P x (1/400))
    (arg : ∀ x ∈ C, 100001*|(F x).arg| ≤ 1) :
    Model P F (C.indicator (fun x => ‖F x‖)) (Cᶜ.indicator (fun x => ‖F x‖))
      (fun _ : Fin 1 => 1) (fun _ _ => 1) := by
  have ui := hi.norm.indicator hc
  have inside (x) (hx : 0 < C.indicator (fun y => ‖F y‖) x) : x ∈ C := by
    by_contra b
    simp [Set.indicator_of_not_mem b] at hx
  refine ⟨ui,Set.indicator_nonneg (fun _ _ => norm_nonneg _),
    by rw [integral_indicator hc];exact pos,hi.norm.indicator hc.compl,
    Set.indicator_nonneg (fun _ _ => norm_nonneg _),?_,by simp,by simp,
    fun _ => ui.const_mul (exp 1),?_,fun x hx => clust x (inside x hx),glob,?_,?_⟩
  · rw [integral_indicator hc,integral_indicator hc.compl]
    exact small
  · intro i
    rw [integral_const_mul,integral_indicator hc]
    have a := abs_le.mp (abs_exp_sub_one_sub_id_le (by norm_num : |(1:ℝ)|≤1))
    exact mul_le_mul_of_nonneg_right (by linarith only [a.2]) pos.le
  · intro x hx
    by_cases b : x ∈ C
    · rw [Set.indicator_of_mem b] at hx
      rw [hx]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    · rw [Set.indicator_of_mem (show x ∈ Cᶜ from b)]
  · intro x hx
    have b := inside x hx
    refine ⟨((F x).arg:ℂ)*Complex.I,?_,?_⟩
    · rw [Set.indicator_of_mem b,mul_comm,Complex.norm_mul_exp_arg_mul_I]
    · simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        Fin.sum_univ_one] using arg x b

/-- The complement of C is split into a separated region A and a remainder B.
    The estimate on A is supplied by the band inequality. -/
theorem controlled (S : Sampling d n M) (g : Estimates d f)
    (hr : 0 < rank row) (P : Param (rank row))
    (lim : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (C A B : Set (T (rank row))) (hc : MeasurableSet C)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (parts : Cᶜ = A ∪ B) (dis : Disjoint A B) (h : ℝ)
    (sep : ∀ x ∈ A, ∃ s, 2^d ≤ s ∧ s ≤ scale d ∧ h ≤ cost d (P.radius x) x s)
    (glob : ∀ x, Near P x 9) (clust : ∀ x ∈ C, Near P x (1/400))
    (arg : ∀ x ∈ C, 100001*|(density n f row ks P x).arg| ≤ 1)
    (pos : 0 < ∫ x in C, ‖density n f row ks P x‖)
    (tail : 10000 * (exp (-h)*(∫ x in A, √(major n f row ks P x)) +
        (∫ x in B, ‖density n f row ks P x‖)) ≤ ∫ x in C, ‖density n f row ks P x‖) :
    Controlled n row ks f := by
  have hi := (moments_AB n f row ks P lim same).1
  have v := integral_bound S g hr P lim same A ha h sep
  have small : 10000*(∫ x in Cᶜ, ‖density n f row ks P x‖) ≤
      ∫ x in C, ‖density n f row ks P x‖ := by
    rw [parts,setIntegral_union dis hb hi.norm.integrableOn hi.norm.integrableOn]
    linarith only [v,tail]
  exact ⟨P,_,_,1,_,_,core_model hi hc pos small glob clust arg⟩

end Sector

end OPAC038.Tilt
