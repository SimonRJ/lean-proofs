import Torus

/-!
# Smooth complex deformations of the normalized torus

We prove equality on every Laurent monomial. In particular, the moment
field needed by Chart.Param is derived here for any periodic displacement
with continuous symmetric second derivatives in the sense of Smooth.
The argument integrates an exact row of a determinant and cancels mixed
partials by a permutation involution. It does not assume that an arbitrary
Lipschitz displacement has this regularity.
-/
noncomputable section
open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate
namespace OPAC038.Torus
open Character
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r : ℕ}

namespace Deformation
open Matrix Equiv
local instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
variable {v : Fin r → ℝ → T r}

def Along (v : Fin r → ℝ → T r) (i : Fin r) (f g : T r → ℂ) : Prop :=
  ∀ x t, HasDerivAt (fun b => f (x + v i b)) (g (x + v i t)) t

/-- Integrating a periodic derivative. Fubini and translation invariance
    avoid choosing angular representatives at the cut. -/
theorem zero_mean {i : Fin r} {f g : T r → ℂ} (hv : Continuous (v i))
    (cf : Continuous f) (cg : Continuous g) (h : Along v i f g) :
    (∫ x, g x) = 0 := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let H := fun (x : T r) (t : ℝ) => g (x + v i t)
  have hc : Continuous (Function.uncurry H) :=
    cg.comp (continuous_fst.add (hv.comp continuous_snd))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  have hi : Integrable (Function.uncurry H) (volume.prod μ) :=
    (integrable_const C).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC _ (Set.mem_univ (p.1 + v i p.2)))
  have a (x : T r) : (∫ t, H x t ∂μ) = f (x+v i 1) - f (x+v i 0) := by
    rw [show (∫ t, H x t ∂μ) = ∫ t in (0:ℝ)..1, H x t from
      (intervalIntegral.integral_of_le zero_le_one).symm]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h x t)
      ((cg.comp (continuous_const.add hv)).intervalIntegrable _ _)
  have b (t : ℝ) : (∫ x, H x t) = ∫ x, g x := integral_add_right_eq_self g _
  have c := integral_integral_swap (f:=H) hi
  simp only [a,b] at c
  have d (t : ℝ) : Integrable (fun x => f (x + v i t)) :=
    (cf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (d 1) (d 0),integral_add_right_eq_self,integral_add_right_eq_self,
    sub_self,integral_const] at c
  simpa [μ,Measure.real] using c.symm

abbrev Hess (r : ℕ) := Fin r → Fin r → Fin r → ℂ
def parity (σ : Perm (Fin r)) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

def extra (M : Mat r) (H : Hess r) (a i : Fin r) (σ : Perm (Fin r)) :=
  (∏ b ∈ (Finset.univ.erase a).erase i, M b (σ b)) * H i (σ i) (σ a)

theorem cancel (M : Mat r) (H : Hess r) {a i : Fin r} (ha : i ≠ a)
    (symm : ∀ j k, H i j k = H i k j) :
    (∑ σ : Perm (Fin r), parity σ * extra M H a i σ) = 0 := by
  let F := fun σ : Perm (Fin r) => parity σ * extra M H a i σ
  have shift (σ : Perm (Fin r)) : F (σ * Equiv.swap i a) = - F σ := by
    have p : parity (σ * Equiv.swap i a) = -parity σ := by
      simp [parity, map_mul, Perm.sign_swap ha]
    have e : extra M H a i (σ * Equiv.swap i a) = extra M H a i σ := by
      unfold extra
      rw [Perm.mul_apply σ _ i, Perm.mul_apply σ _ a, swap_apply_left, swap_apply_right,
        symm (σ a) (σ i)]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp only [Finset.mem_erase] at hj
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne hj.1 hj.2.1]
    dsimp [F]
    rw [p,e,neg_mul]
  have eq := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i a : Perm (Fin r))) F
  change (∑ σ, F (σ * Equiv.swap i a)) = ∑ σ, F σ at eq
  simp only [shift, Finset.sum_neg_distrib] at eq
  have h : (2:ℂ) * (∑ σ, F σ) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_neg_eq.mpr eq
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

def minorProd (M : Mat r) (a : Fin r) (σ : Perm (Fin r)) :=
  ∏ i ∈ Finset.univ.erase a, M i (σ i)

theorem expansion (M : Mat r) (a : Fin r) (u : Fin r → ℂ) :
    (M.updateRow a u).det =
      ∑ σ : Perm (Fin r), parity σ * (u (σ a) * minorProd M a σ) := by
  rw [← det_transpose,det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),transpose_apply,updateRow_self]
  congr 2
  unfold minorProd
  apply Finset.prod_congr rfl
  intro i hi
  rw [transpose_apply,updateRow_apply, if_neg (Finset.mem_erase.mp hi).1]

/-- A closed system of rows. The last two indices of H commute. -/
structure Closed (v : Fin r → ℝ → T r) (M : T r → Mat r) (H : T r → Hess r) : Prop where
  cont : ∀ i j, Continuous (fun x => M x i j)
  deriv : ∀ i j k, Along v k (fun x => M x i j) (fun x => H x i j k)
  contD : ∀ i j k, Continuous (fun x => H x i j k)
  symm : ∀ x i j k, H x i j k = H x i k j

variable {M : T r → Mat r} {H : T r → Hess r}
  {f : T r → ℂ} {u : T r → Fin r → ℂ}

def flux (M : Mat r) (H : Hess r) (f : ℂ) (u : Fin r → ℂ)
    (a : Fin r) (σ : Perm (Fin r)) :=
  parity σ * (u (σ a) * minorProd M a σ +
      f * ∑ i ∈ Finset.univ.erase a, extra M H a i σ)

theorem total_flux (c : Closed v M H) (a : Fin r) (x : T r) (z : ℂ) (w : Fin r → ℂ) :
    (∑ σ : Perm (Fin r), flux (M x) (H x) z w a σ) = ((M x).updateRow a w).det := by
  simp only [flux, mul_add,Finset.sum_add_distrib, expansion]
  apply add_eq_left.mpr
  simp_rw [← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  simp_rw [mul_right_comm (parity _) z,← Finset.sum_mul]
  rw [cancel _ _ (Finset.mem_erase.mp hi).1 (c.symm x i),zero_mul]

theorem flux_cont (c : Closed v M H) (cf : Continuous f)
    (cu : ∀ j, Continuous (fun x => u x j)) (a : Fin r) (σ : Perm (Fin r)) :
    Continuous (fun x => flux (M x) (H x) (f x) (u x) a σ) := by
  apply continuous_const.mul
  apply Continuous.add
  · exact (cu _).mul (continuous_finset_prod _ fun i _ => c.cont i _)
  · exact cf.mul (continuous_finset_sum _ fun i _ =>
      (continuous_finset_prod _ fun b _ => c.cont b _).mul (c.contD i _ _))

theorem mean_flux (hv : ∀ i, Continuous (v i)) (c : Closed v M H)
    (cf : Continuous f) (cu : ∀ j, Continuous (fun x => u x j))
    (df : ∀ j, Along v j f (fun x => u x j)) (a : Fin r) (σ : Perm (Fin r)) :
    (∫ x, flux (M x) (H x) (f x) (u x) a σ) = 0 := by
  refine zero_mean (f := fun x => parity σ * (f x * minorProd (M x) a σ))
    (hv (σ a)) (continuous_const.mul
      (cf.mul (continuous_finset_prod _ fun i _ => c.cont i _)))
    (flux_cont c cf cu a σ) ?_
  intro x t
  have h := HasDerivAt.finset_prod (u := Finset.univ.erase a)
    (f := fun i b => M (x + v (σ a) b) i (σ i))
    (f' := fun i => H (x + v (σ a) t) i (σ i) (σ a))
    (fun i _ => c.deriv i (σ i) (σ a) x t)
  exact ((df (σ a) x t).mul h).const_mul (parity σ)

theorem exact_row (hv : ∀ i, Continuous (v i)) (c : Closed v M H)
    (cf : Continuous f) (cu : ∀ j, Continuous (fun x => u x j))
    (df : ∀ j, Along v j f (fun x => u x j)) (a : Fin r) :
    (∫ x, ((M x).updateRow a (u x)).det) = 0 := by
  simp_rw [← fun x => total_flux c a x (f x) (u x)]
  rw [integral_finset_sum _ (fun σ _ => (flux_cont c cf cu a σ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_eq_zero fun σ _ => mean_flux hv c cf cu df a σ

theorem det_int (c : Closed v M H) : Integrable (fun x => (M x).det) :=
  (continuous_matrix c.cont).matrix_det.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Replace a row by its mean without affecting the integral of the determinant. -/
theorem freeze (hv : ∀ i, Continuous (v i)) (c : Closed v M H)
    (a : Fin r) (cf : Continuous f)
    (df : ∀ j, Along v j f (fun x => M x a j - (1 : Mat r) a j)) :
    (∫ x, (M x).det) = ∫ x, ((M x).updateRow a ((1 : Mat r) a)).det := by
  let u := fun x => M x a - (1 : Mat r) a
  have cu (j : Fin r) : Continuous fun x => u x j := (c.cont a j).sub continuous_const
  have h := exact_row (u:=u) hv c cf cu df a
  have eq (x : T r) : (M x).det = ((M x).updateRow a (u x)).det +
      ((M x).updateRow a ((1 : Mat r) a)).det := by
    rw [← det_updateRow_add]
    simp only [u,sub_add_cancel,updateRow_eq_self]
  have hu := ((continuous_matrix c.cont).matrix_updateRow a
    (continuous_pi cu)).matrix_det
  have he := ((continuous_matrix c.cont).matrix_updateRow a
    (continuous_const (y:=(1 : Mat r) a))).matrix_det
  simp_rw [eq]
  rw [integral_add (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), h,zero_add]

theorem unit_aux (hv : ∀ i, Continuous (v i)) (s : Finset (Fin r))
    (c : Closed v M H)
    (active : ∀ i ∈ s, ∃ f : T r → ℂ, Continuous f ∧
      ∀ j, Along v j f (fun x => M x i j - (1 : Mat r) i j))
    (off : ∀ i ∉ s, ∀ x, M x i = (1 : Mat r) i) :
    (∫ x, (M x).det) = 1 := by
  induction s using Finset.induction_on generalizing M H with
  | empty =>
    have e (x : T r) : M x = 1 := by
      ext i j
      exact congrFun (off i (by simp) x) j
    simp [e]
  | @insert a s ha ih =>
    obtain ⟨f,cf,df⟩ := active a (Finset.mem_insert_self _ _)
    rw [freeze hv c a cf df]
    let N := fun x => (M x).updateRow a ((1 : Mat r) a)
    let G : T r → Hess r := fun x i => if i = a then 0 else H x i
    have cp : Closed v N G := by
      constructor
      · intro i j
        by_cases b : i = a
        · simp only [N,updateRow_apply,if_pos b]; exact continuous_const
        · simp only [N,updateRow_apply,if_neg b]; exact c.cont _ _
      · intro i j k
        by_cases b : i = a
        · simp only [N,G,updateRow_apply,if_pos b]
          exact fun x t => hasDerivAt_const t _
        · simp only [N,G,updateRow_apply,if_neg b]; exact c.deriv _ _ _
      · intro i j k
        by_cases b : i = a
        · simp only [G,if_pos b]; exact continuous_const
        · simp only [G,if_neg b]; exact c.contD _ _ _
      · intro x i j k
        by_cases b : i = a
        · simp [G,b]
        · simp only [G,if_neg b]; exact c.symm _ _ _ _
    apply ih cp
    · intro i hi
      have b : i ≠ a := by rintro rfl; contradiction
      simpa only [N,updateRow_apply,if_neg b] using active i (Finset.mem_insert_of_mem hi)
    · intro i hi x
      by_cases b : i = a
      · subst i; exact updateRow_self
      · ext j
        simp only [N,updateRow_apply,if_neg b]
        exact congrFun (off i (by simp [hi,b]) x) j

def axis (j : Fin r) (t : ℝ) : T r := fun i => if i = j then (t : UnitAddCircle) else 0

theorem axis_cont (j : Fin r) : Continuous (axis j) := by
  apply continuous_pi
  intro i
  by_cases h : i = j
  · simp only [axis,if_pos h]; exact AddCircle.continuous_mk' 1
  · simp only [axis,if_neg h]; exact continuous_const

def turn : ℂ := 2 * Real.pi * Complex.I

theorem turn_ne : turn ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero

/-- A periodic complex displacement in turns, with its full Jacobian
    and continuous, symmetric second partial derivatives. -/
structure Smooth (r : ℕ) where
  d : Fin r → T r → ℂ
  J : T r → Mat r
  second : T r → Hess r
  cont : ∀ i, Continuous (d i)
  grad : ∀ i j, Along axis j (d i) (fun x => J x i j - (1 : Mat r) i j)
  closed : Closed axis J second

variable (D : Smooth r) (ρ : Radii)
def radial (x : T r) (i : ℕ) : ℂˣ :=
  if h : i < r then ρ i * Units.mk0 (Complex.exp (turn * D.d ⟨i,h⟩ x))
    (Complex.exp_ne_zero _) else ρ i

theorem form (x : T r) (i : Fin r) (k : ℤ) :
    wave (radial D ρ x) i k x =
    wave ρ i k x * Complex.exp (turn * k * D.d i x) := by
  simp only [wave,radial,dif_pos i.isLt, Units.val_mul,Units.val_mk0,mul_zpow]
  rw [← Complex.exp_int_mul, show (k:ℂ)*(turn * D.d i x)=turn*k*D.d i x by ring]
  ring

theorem rad_cont (i : ℕ) (k : ℤ) :
    Continuous (fun x => wave (radial D ρ x) i k x) := by
  by_cases hi : i < r
  · simp_rw [fun x => form D ρ x ⟨i,hi⟩ k]
    exact (wave_cont ρ i k).mul (continuous_const.mul (D.cont _)).cexp
  · simp only [wave,dif_neg hi]; exact continuous_const

theorem move_axis (x : T r) (i j : Fin r) (k : ℤ) (t : ℝ) :
    wave ρ i k (x + axis j t) =
      wave ρ i k x * Complex.exp (turn * k * ((1 : Mat r) i j * t)) := by
  simp only [wave,dif_pos i.isLt,Pi.add_apply,axis,Matrix.one_apply]
  by_cases b : i = j
  · simp only [if_pos b,one_mul]
    rw [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,fourier_coe_apply']
    simp only [turn,Complex.ofReal_one,div_one,fourier_apply,mul_assoc]
  · simp [b]

theorem wave_deriv (i j : Fin r) (k : ℤ) :
    Along axis j (fun x => wave (radial D ρ x) i k x)
      (fun x => wave (radial D ρ x) i k x * (turn * k * D.J x i j)) := by
  intro x t
  have A := (((hasDerivAt_id' t).ofReal_comp.const_mul ((1 : Mat r) i j)).const_mul
    (turn * k)).cexp.const_mul (wave ρ i k x)
  have B := ((D.grad i j x t).const_mul (turn * k)).cexp
  simp_rw [form D ρ, move_axis ρ]
  apply (A.mul B).congr_deriv
  rw [Complex.ofReal_one]
  ring

def integrand (e : Exp) (x : T r) := mon (radial D ρ x) e x

def gradient (e : Exp) (x : T r) :=
  ∑ i : Fin r, (integrand D ρ e x * (turn * (-(e i) : ℤ))) • D.J x i

theorem int_cont (e : Exp) : Continuous (integrand D ρ e) :=
  continuous_finset_prod (Finset.univ : Finset (Fin r)) fun i _ => rad_cont D ρ i (-(e i))

theorem grad_cont (e : Exp) (j : Fin r) :
    Continuous (fun x => gradient D ρ e x j) := by
  simp only [gradient,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact continuous_finset_sum _ fun i _ =>
    ((int_cont D ρ e).mul continuous_const).mul (D.closed.cont i j)

theorem grad_eq (e : Exp) (j : Fin r) :
    Along axis j (integrand D ρ e) (fun x => gradient D ρ e x j) := by
  intro x t
  let z := x + axis j t
  let w := fun i : Fin r => wave (radial D ρ z) i (-(e i)) z
  have a := HasDerivAt.finset_prod (u := Finset.univ)
    (f := fun (i : Fin r) b => wave (radial D ρ (x + axis j b)) i (-(e i)) (x + axis j b))
    (f' := fun i => w i * (turn * (-(e i) : ℤ) * D.J z i j))
    (fun i _ => wave_deriv D ρ i j (-(e i)) x t)
  apply a.congr_deriv
  simp only [gradient,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change (∏ b ∈ Finset.univ.erase i, w b) * (w i * (turn * (-(e i) : ℤ) * D.J z i j)) =
    ((∏ b, w b) * (turn * (-(e i) : ℤ))) * D.J z i j
  rw [← mul_assoc,Finset.prod_erase_mul _ _ hi]
  simp only [mul_assoc]

theorem nonconstant (e : Exp) (a : Fin r) (ha : e a ≠ 0) :
    (∫ x, integrand D ρ e x * (D.J x).det) = 0 := by
  have eq := exact_row axis_cont D.closed (int_cont D ρ e)
    (grad_cont D ρ e) (grad_eq D ρ e) a
  have id (x : T r) : ((D.J x).updateRow a (gradient D ρ e x)).det =
      (turn * (-(e a) : ℤ)) * (integrand D ρ e x * (D.J x).det) := by
    rw [gradient,det_updateRow_sum, smul_eq_mul]
    ring
  simp_rw [id] at eq
  rw [integral_const_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero turn_ne (by exact_mod_cast neg_ne_zero.mpr ha))

theorem normalized :
    (∫ x, (D.J x).det) = 1 :=
  unit_aux axis_cont Finset.univ D.closed (fun i _ => ⟨D.d i,D.cont i,D.grad i⟩)
    (by simp)

/-- Every Laurent monomial has the same average on the smooth deformed
    contour as on the fixed torus. No injectivity or smallness assumption. -/
theorem moments (e : Exp) :
    (∫ x, mon (radial D ρ x) e x * (D.J x).det) = (delta r e : ℂ) := by
  unfold delta
  split
  · next h =>
      have one (x : T r) : mon (radial D ρ x) e x = 1 := by
        apply Finset.prod_eq_one
        intro i _
        have hz : e i = 0 := by
          simpa using List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)
        simp [hz,wave,i.isLt]
      simp only [one,one_mul,Int.cast_one,normalized]
  · next h =>
      simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at h
      push_neg at h
      obtain ⟨i,hi,ne⟩ := h
      rw [Int.cast_zero]
      exact nonconstant D ρ e ⟨i,hi⟩ ne

def param : Chart.Param r where
  radius := radial D ρ
  cont := rad_cont D ρ
  jac := fun x => (D.J x).det
  intJac := det_int D.closed
  moments := moments D ρ

end Deformation

end OPAC038.Torus
