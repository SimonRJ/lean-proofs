import ShiftDepth

/-!
# Full radial depth on the smooth dispersion contour

Every mode has real part at most one. Thus the dispersion displacement
only decreases the modulus of each node. This gives full nominal depth
on the later blocks without any assumption on a scalar transport.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Torus Torus.Deformation
variable {N m d n M : ℕ} {ks t : List ℕ} {i : Fin m}

theorem mode_re_le_one (v : Pivot.Mode m) (U : T m) : (Pivot.mode v U).re ≤ 1 :=
  (Complex.re_le_norm _).trans (Pivot.mode_norm v U).le

theorem offset_re_nonpos (ks : List ℕ) (U : T m) : (Pivot.offset ks U).re ≤ 0 := by
  have den : (2*((Pivot.pairs ks m).card+1:ℂ)) =
      (↑(2*((Pivot.pairs ks m).card+1:ℝ)):ℂ) := by push_cast;rfl
  rw [Pivot.offset,den,Complex.div_ofReal_re,Complex.re_sum]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply sum_nonpos
  intro v _
  rw [Complex.sub_re,Complex.one_re]
  exact sub_nonpos.mpr (mode_re_le_one _ _)

theorem displacement_nonpos (M : ℕ) (ks : List ℕ) (U : T m) (i : Fin m) :
    (turn * (Pivot.pivot M ks m).d i U).re ≤ 0 := by
  rw [Pivot.displacement,Complex.re_ofReal_mul]
  apply mul_nonpos_of_nonneg_of_nonpos _ (offset_re_nonpos _ _)
  unfold Pivot.depth Saddle.delta
  split <;> positivity

theorem pivot_depth (M : ℕ) (ks : List ℕ) (U : T m) (i : Fin m) :
    ‖Torus.wave ((Pivot.path M ks m).radius U) i 1 U‖ ≤ exp (-Pivot.depth M ks i) := by
  change ‖Spread.entry (Pivot.chart M ks (Pivot.pivot M ks m)) 1 U i‖ ≤ _
  rw [Pivot.forward,norm_mul,Pivot.angle_norm,mul_one,Complex.norm_exp,
    Real.exp_le_exp,Pivot.drift,Complex.add_re,Complex.neg_re,Complex.ofReal_re]
  exact add_le_of_nonpos_right (displacement_nonpos _ _ _ _)

theorem pivot_full_depth (S : Sampling d n M) (len : ks.sum = m)
    (later : 1 ≤ Pivot.slot ks i) (U : T m) :
    ‖Torus.wave ((Pivot.path M ks m).radius U) i 1 U‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3))) := by
  apply (pivot_depth _ _ _ _).trans
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (Perturbed.depth_bound S (ks:=ks) (i:=i) (by rw [len];exact i.isLt) later)

theorem pivot_half_depth (S : Sampling d n M) (len : ks.sum = m)
    (later : 1 ≤ Pivot.slot ks i) (U : T m) :
    ‖Torus.wave ((Pivot.path M ks m).radius U) i 1 U‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)) := by
  apply (pivot_full_depth S len later U).trans
  exact Real.exp_le_exp.mpr (by linarith only [show 0 ≤ (M:ℝ)^(-(2:ℝ)/3) by positivity])

theorem pivot_later (S : Sampling d n M) (hn : N ≤ m) (len : (N::t).sum = m)
    (U : T m) (p : UnitAddCircle) (j : Fin (m-N)) :
    ‖laterNodes hn ((Pivot.path M (N::t) m).radius U) U p j‖ ≤
      exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4)) := by
  rw [later_norm]
  apply (pivot_full_depth S len (rear_slot hn t j) U).trans
  exact Real.exp_le_exp.mpr (by linarith only [show 0 ≤ (M:ℝ)^(-(2:ℝ)/3) by positivity])

theorem pivot_top_zero (hn : N ≤ m) (M : ℕ) (t : List ℕ) (U : T m) (i : Fin N) :
    turn * (Pivot.pivot M (N::t) m).d (Fin.castLE hn i) U = 0 := by
  rw [Pivot.displacement,Pivot.depth,Pivot.slot,if_pos (show (Fin.castLE hn i).val < N from i.isLt),
    Saddle.delta,if_pos rfl,Complex.ofReal_zero,zero_mul]

theorem pivot_split (hn : N ≤ m) (M : ℕ) (t : List ℕ) (U : T m) (R : ℝ) :
    let V : T N := U ∘ Fin.castLE hn
    let ρ := (Pivot.path M (N::t) m).radius U
    Split ρ U (Outlier.offsets R V) 0 0 (laterNodes hn ρ U (Clipped.pivot R V)) := by
  let D := (Pivot.pivot M (N::t) m).d
  have a : topLog hn D U = 0 := by
    funext i
    exact congrArg Complex.re (pivot_top_zero hn M t U i)
  have b : topArg hn D U = 0 := by
    funext i
    exact congrArg Complex.im (pivot_top_zero hn M t U i)
  have e := shifted_split hn M t D U R
  dsimp only at e
  rw [a,b] at e
  exact e

end OPAC038.Shift
