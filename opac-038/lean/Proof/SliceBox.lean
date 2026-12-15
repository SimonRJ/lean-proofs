import SliceDelete

/-!
Full boxes for later blocks. This includes the boundary case in which
all the coordinates of a block are removed.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Slice
open Powers
variable {N p m : ℕ} {R a : ℝ}

theorem rank_probability (pn : 1 ≤ N) (hr : 1 ≤ R) (pos : 0 < p) :
    IsProbabilityMeasure (law (gaussian N (3*R)) p) := by
  cases p with
  | zero => omega
  | succ p =>
    exact law_probability (gaussian_ne_zero pn (by linarith : 1 ≤ 3*R))
      (by linarith) (gaussian_support _ _) _

theorem retained_moment (pn : 1 ≤ N) (hr : 1 ≤ R) (p : ℕ) :
    IntegrableOn (fun x => weight N x * moment N p R x) (cube p (3*R)) ∧
    (∫ x in cube p (3*R), weight N x * moment N p R x) ≤
      30 * Z (gaussian N (3*R)) p := by
  cases p with
  | zero =>
    have e (x : Fin 0 → ℝ) : moment N 0 R x = 1 := by
      simp [moment,clipped,S,Powers.average]
    simp_rw [e,mul_one]
    have i := (weight_cont (p:=0) N).continuousOn.integrableOn_compact
      (μ:=volume) (cube_compact 0 (3*R))
    have t := integral_pm_gaussian N 0 (3*R) (fun x => delta x ^ 2)
    change Z (gaussian N (3*R)) 0 = ∫ x in cube 0 (3*R), weight N x at t
    rw [← t, Z_zero]
    exact ⟨i,by norm_num⟩
  | succ d =>
    have i := ((weight_cont N).mul (moment_cont pn hr d)).continuousOn.integrableOn_compact
      (μ:=volume) (cube_compact (d+1) (3*R))
    have z := gaussian_pos pn (by linarith : 1 ≤ 3*R) (d+1)
    have q := clipped_moment (gaussian_ne_zero pn (by linarith : 1 ≤ 3*R))
      (by linarith : 0 < R) (gaussian_support _ _) d
    refine ⟨i,?_⟩
    rw [← div_le_iff₀ z,← volume_law z (moment N (d+1) R)]
    apply le_trans _ q.2
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) q.1
    filter_upwards with x
    rw [exp_le_exp]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)

theorem deleted_box (pn : 1 ≤ N) (eq : p+m = N) (hr : 1 ≤ R)
    (lo : 0 ≤ a) (hi : a ≤ 1/2304) :
    let F := fun x : Fin p → ℝ => weight N x * exp (a * (padded N m R x)^2)
    IntegrableOn F (cube p R) ∧
      (∫ x in cube p R, F x) ≤
        30 * exp (3*(N:ℝ)*m + 18*a*(m:ℝ)^2) * Z (gaussian N (3*R)) N := by
  intro F
  let μ := gaussian N (3*R)
  haveI : IsProbabilityMeasure (law μ (p+m)) :=
    rank_probability pn hr (by omega)
  have z : 0 < Z μ (p+m) := gaussian_pos pn (by linarith) _
  have cf : Continuous F := (weight_cont N).mul (continuous_const.mul
    (((clipped_cont z (by linarith : 0 < R)).comp (pad_cont p m)).pow 2)).rexp
  have i := cf.continuousOn.integrableOn_compact (μ:=volume) (cube_compact p R)
  refine ⟨i,?_⟩
  let C := exp (18*a*(m:ℝ)^2)
  let G := fun x : Fin p → ℝ => weight N x * moment N p R x
  have pt (x : Fin p → ℝ) : F x ≤ C * G x := by
    have h := pad_bound (gaussian_ne_zero pn (by linarith : 1 ≤ 3*R))
      (by linarith) (gaussian_support _ _) (by linarith : 0 < R) m x
    have w := h.trans (add_le_add_left (show (m:ℝ) ≤ 3*m by
      linarith [Nat.cast_nonneg (α:=ℝ) m]) _)
    unfold F G
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (padded_exponent (padded_nonneg N m R x hr) w lo hi)
      (weight_nonneg _ _)
  have t := retained_moment pn hr p
  have sub : cube p R ⊆ cube p (3*R) :=
    fun _ hx => cube_iff.mpr fun i => (cube_iff.mp hx i).trans (by linarith)
  have b : (∫ x in cube p R, G x) ≤ 30 * Z μ p :=
    (setIntegral_mono_set t.1 (ae_of_all _ fun x =>
      mul_nonneg (weight_nonneg _ _) (exp_pos _).le) (ae_of_all _ fun _ hx => sub hx)).trans t.2
  have v : (∫ x in cube p R, F x) ≤ C * ∫ x in cube p R, G x := by
    rw [← integral_const_mul]
    exact integral_mono i ((t.1.mono_set sub).const_mul C) pt
  have cost := sharp_deletion_ratio pn (by linarith : 1 ≤ 3*R) eq.le
  rw [eq,div_le_iff₀ (gaussian_pos pn (by linarith : 1 ≤ 3*R) _)] at cost
  apply v.trans
  apply (mul_le_mul_of_nonneg_left (b.trans
    (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 30))) (show 0 ≤ C from (exp_pos _).le)).trans
  unfold C
  rw [exp_add]
  exact le_of_eq (by ring)

end OPAC038.Compact.Slice
