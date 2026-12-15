import CompactVariance
import Mathlib.MeasureTheory.Integral.Pi

/-!
Compact determinant ensembles. The integration uses the explicit product
measure. A centered linear statistic acts on a determinant by replacing
one row at a time by its orthogonal residual.
-/
noncomputable section
open MeasureTheory Finset Matrix Equiv
namespace OPAC038.Compact.Ensemble

variable {r : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]

abbrev Table (r : ℕ) := Fin r → ℝ → ℝ

def eval (F : Table r) (x : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => F i (x j)

def pm (μ : Measure ℝ) (r : ℕ) := Measure.pi (fun _ : Fin r => μ)

def normFactor (r : ℕ) : ℝ := Fintype.card (Perm (Fin r))

def alt (F : Table r) (x : Fin r → ℝ) := (eval F x).det

def signR (σ : Perm (Fin r)) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

def cross (μ : Measure ℝ) (F G : Table r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => ∫ x, F i x * G j x ∂μ

def term (F G : Table r) (σ τ : Perm (Fin r)) (x : Fin r → ℝ) : ℝ :=
  (signR σ * signR τ) * ∏ i, F (σ i) (x i) * G (τ i) (x i)

theorem independent (f : Fin r → ℝ → ℝ) (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun x : Fin r → ℝ => ∏ i, f i (x i)) (pm μ r) ∧
    (∫ x : Fin r → ℝ, ∏ i, f i (x i) ∂pm μ r) = ∏ i, ∫ y, f i y ∂μ := by
  letI : MeasureSpace ℝ := { volume := μ }
  letI : IsFiniteMeasure (volume : Measure ℝ) := inferInstanceAs (IsFiniteMeasure μ)
  exact ⟨Integrable.fintype_prod h, integral_fintype_prod_eq_prod (Fin r) (E:=fun _ => ℝ) f⟩

theorem product_expansion (F G : Table r) (x : Fin r → ℝ) :
    alt F x * alt G x = ∑ τ, ∑ σ, term F G σ τ x := by
  simp only [alt,det_apply',Finset.mul_sum,Finset.sum_mul,eval,Matrix.of_apply,term,signR,
    Finset.prod_mul_distrib]
  apply sum_congr rfl
  intro τ _
  apply sum_congr rfl
  intro σ _
  ring

variable {F G : Table r}
theorem terms (h : ∀ i j, Integrable (fun x => F i x * G j x) μ)
    (σ τ : Perm (Fin r)) :
    Integrable (term F G σ τ) (pm μ r) ∧
    (∫ x, term F G σ τ x ∂pm μ r) =
      signR (σ*τ⁻¹) * ∏ i, cross μ F G ((σ*τ⁻¹) i) i := by
  have a := independent (fun i t => F (σ i) t * G (τ i) t) (fun i => h _ _)
  refine ⟨a.1.const_mul _, ?_⟩
  unfold term
  rw [integral_const_mul, a.2, ← Equiv.prod_comp τ (fun i => cross μ F G ((σ*τ⁻¹) i) i)]
  simp [signR,Perm.sign_mul,cross]

theorem integrable_alt_mul (h : ∀ i j, Integrable (fun x => F i x * G j x) μ) :
    Integrable (fun x => alt F x * alt G x) (pm μ r) := by
  simp_rw [product_expansion]
  exact integrable_finset_sum _ (fun τ _ =>
    integrable_finset_sum _ (fun σ _ => (terms h σ τ).1))

/-- Andréief's identity with the cardinality of the permutation group
left visible as the normalization factor. -/
theorem andreief (h : ∀ i j, Integrable (fun x => F i x * G j x) μ) :
    (∫ x, alt F x * alt G x ∂pm μ r) = normFactor r * (cross μ F G).det := by
  simp_rw [product_expansion]
  rw [integral_finset_sum _ (fun τ _ =>
      integrable_finset_sum _ (fun σ _ => (terms h σ τ).1))]
  calc
    _ = ∑ _τ : Perm (Fin r), (cross μ F G).det := by
      apply sum_congr rfl
      intro τ _
      rw [integral_finset_sum _ (fun σ _ => (terms h σ τ).1),det_apply']
      simp_rw [(fun σ => (terms h σ τ).2)]
      exact Equiv.sum_comp (Equiv.mulRight τ⁻¹)
        (fun σ => signR σ * ∏ i, cross μ F G (σ i) i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ];rfl

end OPAC038.Compact.Ensemble

namespace OPAC038.Compact.Ensemble
variable {r : ℕ} (F : Table r) (f : ℝ → ℝ) (i : Fin r) (x : Fin r → ℝ)

/-- Multiply one row pointwise by the observable. -/
def scaled : Table r := Function.update F i (fun t => f t * F i t)

theorem scaled_eval : eval (scaled F f i) x =
    (eval F x).updateRow i (fun j => f (x j) * F i (x j)) := by
  ext a b
  by_cases e : a = i <;> simp [scaled, eval, Matrix.updateRow_apply,e]

theorem scaled_alt :
    alt (scaled F f i) x =
      ∑ σ : Perm (Fin r), f (x (σ i)) *
        (signR σ * ∏ j, F j (x (σ j))) := by
  rw [alt,scaled_eval,← det_transpose,det_apply']
  apply sum_congr rfl
  intro σ _
  rw [← Finset.mul_prod_erase _ _ (mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => F j (x (σ j))) (mem_univ i)]
  have rest : (∏ j ∈ univ.erase i,
      ((eval F x).updateRow i (fun j => f (x j)*F i (x j)))ᵀ (σ j) j) =
      ∏ j ∈ univ.erase i, F j (x (σ j)) := by
    apply prod_congr rfl
    intro j hj
    rw [transpose_apply,updateRow_apply,if_neg (mem_erase.mp hj).1]
    rfl
  rw [rest,transpose_apply,updateRow_self]
  unfold signR
  ring

theorem row_sum :
    (∑ i, alt (scaled F f i) x) = (∑ i, f (x i)) * alt F x := by
  simp_rw [scaled_alt]
  rw [Finset.sum_comm,alt,← det_transpose,det_apply',Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [← Finset.sum_mul, Equiv.sum_comp σ (fun i => f (x i))]
  rfl

end OPAC038.Compact.Ensemble

namespace OPAC038.Compact.Frame
open Ensemble
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ} (B : Frame μ D n)

def table : Table (n+1) := fun i => B.P i.val
def projection (f : ℝ → ℝ) (i : Fin (n+1)) (x : ℝ) :=
  ∑ j : Fin (n+1), B.gram f i j * B.table j x
def residual (f : ℝ → ℝ) (i : Fin (n+1)) (x : ℝ) :=
  f x * B.table i x - B.projection f i x
def changed (f : ℝ → ℝ) (i : Fin (n+1)) : Table (n+1) :=
  Function.update B.table i (B.residual f i)
def mean (f : ℝ → ℝ) := ∑ i : Fin (n+1), B.gram f i i
def centered (f : ℝ → ℝ) (x : Fin (n+1) → ℝ) := (∑ i, f (x i)) - B.mean f

omit [IsFiniteMeasure μ] in
theorem residual_cont {f : ℝ → ℝ} (hf : Continuous f) (i : Fin (n+1)) :
    Continuous (B.residual f i) :=
  (hf.mul (B.cont i.val)).sub
    (continuous_finset_sum _ (fun j _ => continuous_const.mul (B.cont j.val)))

omit [IsFiniteMeasure μ] in
theorem changed_cont {f : ℝ → ℝ} (hf : Continuous f) (i j : Fin (n+1)) :
    Continuous (B.changed f i j) := by
  by_cases h : j = i
  · rw [changed,h,Function.update_self]
    exact B.residual_cont hf _
  · rw [changed,Function.update_of_ne h]
    exact B.cont _

omit [IsFiniteMeasure μ] in
theorem table_orth (i j : Fin (n+1)) :
    (∫ x, B.table i x * B.table j x ∂μ) = if i = j then 1 else 0 := by
  rw [table,table,B.orth _ _ i.isLt.le j.isLt.le]
  simp [Fin.val_inj]

theorem residual_orth {f : ℝ → ℝ} (hf : Continuous f) (i j : Fin (n+1)) :
    (∫ x, B.residual f i x * B.table j x ∂μ) = 0 := by
  have h (k : Fin (n+1)) := (B.product k.val j.val).const_mul (B.gram f i k)
  have eq (x : ℝ) : B.residual f i x * B.table j x =
      f x * (B.P i x * B.P j x) -
      ∑ k : Fin (n+1), B.gram f i k * (B.P k x * B.P j x) := by
    rw [residual,projection,sub_mul,Finset.sum_mul]
    simp only [table,mul_assoc]
  simp_rw [eq]
  rw [integral_sub (B.factor_integrable hf i j) (integrable_finset_sum _ fun k _ => h k),
    integral_finset_sum _ (fun k _ => h k)]
  have b (k : Fin (n+1)) :
      (∫ x, B.gram f i k * (B.P k x * B.P j x) ∂μ) =
      if k = j then B.gram f i k else 0 := by
    rw [integral_const_mul,B.orth _ _ k.isLt.le j.isLt.le]
    simp [Fin.val_inj]
  simp_rw [b]
  simp [gram]

omit [IsFiniteMeasure μ] in
theorem residual_alt (f : ℝ → ℝ) (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    alt (B.changed f i) x + B.gram f i i * alt B.table x =
    alt (scaled B.table f i) x := by
  let A := eval B.table x
  let c := fun k : Fin (n+1) => B.gram f i k
  have e : eval (B.changed f i) x = A.updateRow i (fun j => B.residual f i (x j)) := by
    ext a b
    by_cases h : a = i <;> simp [A,eval,changed,Matrix.updateRow_apply,h]
  have d : (A.updateRow i (∑ k, c k • A k)).det = B.gram f i i * alt B.table x :=
    A.det_updateRow_sum i c
  rw [← d,alt,e,← det_updateRow_add,alt,scaled_eval]
  have t : (fun j => B.residual f i (x j)) + ∑ k, c k • A k =
      (fun j => f (x j)*B.table i (x j)) := by
    funext j
    simp [residual,projection,A,c,eval,Finset.sum_apply]
  rw [t]

omit [IsFiniteMeasure μ] in
theorem centered_alt (f : ℝ → ℝ) (x : Fin (n+1) → ℝ) :
    B.centered f x * alt B.table x = ∑ i, alt (B.changed f i) x := by
  rw [centered,mean,sub_mul,← row_sum,Finset.sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  exact sub_eq_iff_eq_add.mpr (B.residual_alt f i x).symm

end OPAC038.Compact.Frame

namespace OPAC038.Compact.Frame
open Ensemble
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ} (B : Frame μ D n)
variable {f : ℝ → ℝ}

def cost (f : ℝ → ℝ) (i : Fin (n+1)) :=
  B.gram (fun x => f x ^ 2) i i - ∑ j : Fin (n+1), B.gram f i j ^ 2

theorem residual_square (hf : Continuous f) (i : Fin (n+1)) :
    (∫ x, B.residual f i x * B.residual f i x ∂μ) = B.cost f i := by
  have a := B.residual_cont hf i
  have ia := compact_integrable (a.mul (hf.mul (B.cont i.val))) B.support
  have ib (k : Fin (n+1)) := (compact_integrable (a.mul (B.cont k.val)) B.support).const_mul
    (B.gram f i k)
  have e (x : ℝ) : B.residual f i x * B.residual f i x =
      B.residual f i x * (f x * B.P i x) -
      ∑ k : Fin (n+1), B.gram f i k * (B.residual f i x * B.P k x) := by
    conv_lhs => rhs; rw [residual,projection]
    rw [mul_sub,Finset.mul_sum]
    simp only [table,mul_left_comm (B.residual f i x)]
  have z (k : Fin (n+1)) : (∫ x, B.gram f i k * (B.residual f i x * B.P k x) ∂μ) = 0 := by
    rw [integral_const_mul]
    change B.gram f i k * (∫ x, B.residual f i x * B.table k x ∂μ) = 0
    rw [B.residual_orth hf,mul_zero]
  simp_rw [e]
  rw [integral_sub ia (integrable_finset_sum _ fun k _ => ib k),
    integral_finset_sum _ (fun k _ => ib k)]
  simp only [z,sum_const_zero,sub_zero]
  have e' (x : ℝ) : B.residual f i x * (f x * B.P i x) =
      f x ^ 2 * (B.P i x * B.P i x) -
      ∑ k : Fin (n+1), B.gram f i k * (f x * (B.P i x * B.P k x)) := by
    rw [residual,projection,sub_mul,Finset.sum_mul]
    congr 1
    · unfold table; ring
    apply sum_congr rfl
    intro k _
    unfold table; ring
  have ic (k : Fin (n+1)) := (B.factor_integrable hf i k).const_mul (B.gram f i k)
  simp_rw [e']
  rw [integral_sub (B.factor_integrable (hf.pow 2) i i) (integrable_finset_sum _ fun k _ => ic k),
    integral_finset_sum _ (fun k _ => ic k)]
  unfold cost
  congr 1
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul,sq]
  rfl

theorem changed_det (hf : Continuous f) (i j : Fin (n+1)) :
    (cross μ (B.changed f i) (B.changed f j)).det =
    if i = j then B.cost f i else 0 := by
  by_cases e : i = j
  · subst j
    let v (k : Fin (n+1)) := if k = i then B.cost f i else (1:ℝ)
    have d : cross μ (B.changed f i) (B.changed f i) = Matrix.diagonal v := by
      ext k l
      rw [Matrix.diagonal_apply]
      by_cases s : k = i
      · subst k
        by_cases t : l = i
        · subst l
          simp [v,cross,changed,B.residual_square hf]
        · simp [v,cross,changed,t,Ne.symm t,B.residual_orth hf]
      · by_cases t : l = i
        · subst l
          simp only [cross,Matrix.of_apply,changed,Function.update_self,Function.update_of_ne s,
            if_neg s]
          simp_rw [mul_comm (B.table k _)]
          exact B.residual_orth hf i k
        · simp [cross,changed,v,s,t,B.table_orth]
    rw [d,det_diagonal,if_pos rfl]
    simp [v]
  · rw [if_neg e]
    apply det_eq_zero_of_column_eq_zero i
    intro k
    by_cases t : k = i
    · subst k
      simp [cross,changed,e,B.residual_orth hf]
    · simp [cross,changed,e,t,B.table_orth]

theorem mixed_det (hf : Continuous f) (i : Fin (n+1)) :
    (cross μ (B.changed f i) B.table).det = 0 := by
  apply det_eq_zero_of_row_eq_zero i
  intro j
  simp [cross,changed,B.residual_orth hf]

theorem normalization :
    (∫ x, (alt B.table x)^2 ∂pm μ (n+1)) = normFactor (n+1) := by
  have h : cross μ B.table B.table = 1 := by
    ext i j
    simp [Matrix.one_apply,cross,B.table_orth]
  have g (i j : Fin (n+1)) : Integrable (fun x => B.table i x * B.table j x) μ :=
    B.product i.val j.val
  simp_rw [sq, andreief g,h,det_one,mul_one]

theorem mean_zero (hf : Continuous f) :
    (∫ x, B.centered f x * (alt B.table x)^2 ∂pm μ (n+1)) = 0 := by
  have g (i a b : Fin (n+1)) : Integrable
      (fun t => B.changed f i a t * B.table b t) μ :=
    compact_integrable ((B.changed_cont hf i a).mul (B.cont b)) B.support
  simp_rw [sq,← mul_assoc,B.centered_alt,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => integrable_alt_mul (g i))]
  exact sum_eq_zero (fun i _ => by rw [andreief (g i), B.mixed_det hf, mul_zero])

theorem second_moment (hf : Continuous f) :
    (∫ x, (B.centered f x)^2 * (alt B.table x)^2 ∂pm μ (n+1)) =
      normFactor (n+1) * ∑ i, B.cost f i := by
  have g (i j a b : Fin (n+1)) : Integrable
      (fun t => B.changed f i a t * B.changed f j b t) μ :=
    compact_integrable ((B.changed_cont hf i a).mul (B.changed_cont hf j b)) B.support
  have e (x : Fin (n+1) → ℝ) : (B.centered f x)^2 * (alt B.table x)^2 =
      ∑ i, ∑ j, alt (B.changed f i) x * alt (B.changed f j) x := by
    rw [← mul_pow,B.centered_alt,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => integrable_alt_mul (g i j))),Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => integrable_alt_mul (g i j))]
  simp_rw [(fun j => andreief (g i j)),B.changed_det hf]
  simp

theorem ensemble_variance (hf : Continuous f) {L : ℝ}
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) :
    (∫ x, (B.centered f x)^2 * (alt B.table x)^2 ∂pm μ (n+1)) ≤
      (∫ x, (alt B.table x)^2 ∂pm μ (n+1)) * (L^2 * D^2) := by
  rw [B.normalization,B.second_moment hf]
  apply mul_le_mul_of_nonneg_left _ (by unfold normFactor; positivity)
  have s := B.gram_variance hf hl
  simp only [cost,Finset.sum_sub_distrib,← Fin.sum_univ_eq_sum_range] at s ⊢
  exact s

end OPAC038.Compact.Frame
