import ShiftTrace

/-!
# Realizing small shifts on the common-gate chart

All scalar displacements are in turns. The radius bound for a later
label may depend on its own logarithmic depth. The reference below
keeps the original pivot fixed while replacing the outliers.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Torus Torus.Deformation Clipped Outlier
variable {N m d n M : ℕ} {R : ℝ} {ks : List ℕ} {i : Fin m}

theorem turn_size : ‖turn‖ = 2*π := by
  rw [turn,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pi_pos]
  norm_num

theorem node_depth (S : Sampling d n M) (len : ks.sum = m) (later : 1 ≤ Pivot.slot ks i)
    (D : Fin m → T m → ℂ) (U : T m) (small : (turn * D i U).re ≤ Pivot.depth M ks i / 4) :
    ‖Torus.wave (Mollify.shifted D (Pivot.base M ks) U) i 1 U‖ ≤
      exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4)) := by
  have a := Perturbed.depth_bound S (ks:=ks) (i:=i) (by rw [len];exact i.isLt) later
  simp only [Torus.wave,dif_pos i.isLt,zpow_one,Mollify.shifted,Units.val_mul,Units.val_mk0,
    Pivot.base,norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_exp,
    Complex.neg_re,Complex.ofReal_re,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [a,small]

theorem field_size (hn : N ≤ m) (R : ℝ) (F : Fin m → UnitAddCircle → ℂ) (U : T m)
    (i : Fin m) {K : ℝ} (small : ∀ z, ‖F i z‖ ≤ K) :
    ‖turn * Mollify.field hn R F i U‖ ≤ 2*π*K := by
  rw [norm_mul,turn_size]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Mollify.field
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gate_unit _ _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gate_unit _ _).2).trans (small _)

theorem field_depth (S : Sampling d n M) (len : ks.sum = m) (later : 1 ≤ Pivot.slot ks i)
    (hn : N ≤ m) (R : ℝ) (F : Fin m → UnitAddCircle → ℂ) (U : T m)
    (small : ∀ z, ‖F i z‖ ≤ Pivot.depth M ks i / (8*π)) :
    ‖Torus.wave (Mollify.shifted (Mollify.field hn R F) (Pivot.base M ks) U) i 1 U‖ ≤
      exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4)) := by
  apply node_depth S len later
  apply (Complex.re_le_norm _).trans (le_trans (field_size hn R F U i small) _)
  exact le_of_eq (by field_simp;ring)

theorem rear_slot (hn : N ≤ m) (t : List ℕ) (j : Fin (m-N)) :
    1 ≤ Pivot.slot (N::t) (rear hn j) := by
  rw [Pivot.slot,if_neg (show ¬ (rear hn j).val < N by unfold rear;dsimp;omega)]
  omega

theorem later_depth (S : Sampling d n M) (hn : N ≤ m) {t : List ℕ} (len : (N::t).sum = m)
    (R : ℝ) (F : Fin m → UnitAddCircle → ℂ) (U : T m) (p : UnitAddCircle)
    (small : ∀ j z, ‖F (rear hn j) z‖ ≤ Pivot.depth M (N::t) (rear hn j) / (8*π))
    (j : Fin (m-N)) :
    ‖laterNodes hn (Mollify.shifted (Mollify.field hn R F) (Pivot.base M (N::t)) U) U p j‖ ≤
      exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4)) := by
  rw [later_norm]
  exact field_depth S len (rear_slot hn t j) hn R F U (small j)

theorem uniform_depth (S : Sampling d n M) (hn : N ≤ m) {t : List ℕ} (len : (N::t).sum = m)
    (R : ℝ) (F : Fin m → UnitAddCircle → ℂ) (U : T m) (p : UnitAddCircle)
    (small : ∀ j z, ‖F (rear hn j) z‖ ≤ (M:ℝ)^(-(2:ℝ)/3)/(8*π)) (j : Fin (m-N)) :
    ‖laterNodes hn (Mollify.shifted (Mollify.field hn R F) (Pivot.base M (N::t)) U) U p j‖ ≤
      exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4)) := by
  apply later_depth S hn len R F U p _ j
  intro k z
  apply (small k z).trans
  exact div_le_div_of_nonneg_right (Perturbed.depth_bound S (ks:=N::t) (i:=rear hn k)
    (by rw [len];exact (rear hn k).isLt) (rear_slot hn t k)) (by positivity)

variable {F : Fin m → UnitAddCircle → ℂ}

theorem top_bounds (hn : N ≤ m) (U : T m)
    (small : ∀ j : Fin N, ∀ z, ‖F (Fin.castLE hn j) z‖ ≤ R/1000000) (i : Fin N) :
    |topLog hn (Mollify.field hn R F) U i| ≤ 2*π*R/1000000 ∧
    |topArg hn (Mollify.field hn R F) U i| ≤ 2*π*R/1000000 := by
  have v := field_size hn R F U (Fin.castLE hn i) (small i)
  rw [← mul_div_assoc] at v
  exact ⟨(Complex.abs_re_le_norm _).trans v,(Complex.abs_im_le_norm _).trans v⟩

theorem wide_moves (hn : N ≤ m) (U : T m) (pos : 0 ≤ R)
    (small : ∀ j : Fin N, ∀ z, ‖F (Fin.castLE hn j) z‖ ≤ R/1000000) :
    Moves ∅ (2*π*R) (topLog hn (Mollify.field hn R F) U) 0
      (topArg hn (Mollify.field hn R F) U) 0 := by
  have z : ∀ i, |(0:Fin N → ℝ) i| ≤ 2*π*R/1000000 := by
    intro i
    rw [Pi.zero_apply,abs_zero]
    positivity
  exact ⟨fun i => (top_bounds hn U small i).1,z,fun i => (top_bounds hn U small i).2,z,
    by simp,by simp,by simp⟩

def atReplacement (hn : N ≤ m) (R : ℝ) (F : Fin m → UnitAddCircle → ℂ) (V : T N)
    (i : Fin N) :=
  turn * F (Fin.castLE hn i) ((Outlier.replace (offsets R V) (inside R V) i:ℝ) : UnitAddCircle)

theorem narrow_moves (hn : N ≤ m) (U : T m) (c : Cut R)
    (small : ∀ j : Fin N, ∀ z, ‖F (Fin.castLE hn j) z‖ ≤ R/1000000)
    (common : ∀ i j : Fin N, F (Fin.castLE hn i) 0 = F (Fin.castLE hn j) 0)
    (narrow : rad (U ∘ Fin.castLE hn) ≤ R/16) :
    let V : T N := U ∘ Fin.castLE hn
    Moves (inside R V) (2*π*R) (topLog hn (Mollify.field hn R F) U)
      (fun i => (atReplacement hn R F V i).re)
      (topArg hn (Mollify.field hn R F) U) (fun i => (atReplacement hn R F V i).im) := by
  intro V
  have w (i) : ‖atReplacement hn R F V i‖ ≤ 2*π*R/1000000 := by
    rw [atReplacement,norm_mul,turn_size,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (small i _) (by positivity)
  have kept (i) (hi : i ∈ inside R V) :
      turn * Mollify.field hn R F (Fin.castLE hn i) U = atReplacement hn R F V i := by
    unfold Mollify.field
    dsimp only
    rw [gate_full c narrow,one_smul,atReplacement,Outlier.replace,if_pos hi,offsets,cast_rel]
    rfl
  refine ⟨fun i => (top_bounds hn U small i).1,fun i => (Complex.abs_re_le_norm _).trans (w i),
    fun i => (top_bounds hn U small i).2,fun i => (Complex.abs_im_le_norm _).trans (w i),
    fun i hi => congrArg Complex.re (kept i hi),fun i hi => congrArg Complex.im (kept i hi),?_⟩
  intro i hi j hj
  simp only [atReplacement,Outlier.replace,if_neg (mem_compl.mp hi),if_neg (mem_compl.mp hj),
    AddCircle.coe_zero,common i j]

end OPAC038.Shift
