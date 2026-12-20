import QuantRateEdgesQuiet

/-! Angular displacement of saved nodes. At a deleted label the
reflection of the centred field forces zero angular displacement. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Coupled
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem imaginary_chord (t : ℝ) : ‖Complex.exp ((t:ℂ)*Complex.I) - 1‖ ≤ |t| := by
  let F := fun u : ℝ => Complex.exp ((u:ℂ)*Complex.I)
  have d : ∀ x ∈ Set.univ, HasDerivWithinAt F (F x * Complex.I) Set.univ x := by
    intro x _
    have p := ((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp
    simpa [F] using (p.hasDerivWithinAt (s:=Set.univ))
  have h : ∀ x ∈ Set.univ, ‖F x * Complex.I‖ ≤ 1 := by
    intro x _
    rw [norm_mul,Complex.norm_I,show ‖F x‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  have q := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d h (convex_univ)
    (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  simpa [F] using q

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem saved_dir_bound (k : Fin (rank a.row)) :
    ‖(Damping.directions (p.savedRadius U x) (0:T (rank a.row)) k).val - p.commonPhase U x‖ ≤
      (R+1)*(fittedSource a f).width (physicalLabel a k).1 := by
  let i := (physicalLabel a k).1
  let z := (p.safe.widths.geom U).savedEntry x i (physicalLabel a k).2
  let u := ((fittedSource a f).width i:ℂ)*(z + Coupled.ext (U.u i) z)
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i)
  have b : ‖u‖ ≤ (R+1)*(fittedSource a f).width i := by
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact (norm_add_le _ _).trans (add_le_add ((p.safe.widths.geom U).saved_bound x i _)
      (((Coupled.ext_norm _ z).trans ((norm_le_pi_norm U.u i).trans U.bound)).trans (by norm_num)))
  simp only [Damping.directions,p.saved_node,savedPhysicalNode,fittedNode]
  rw [EdgePayment.normalized_exp _ _ _ (p.phase_unit U x),← mul_sub_one,norm_mul,p.phase_unit,one_mul]
  exact (imaginary_chord u.re).trans ((Complex.abs_re_le_norm _).trans b)

theorem saved_dir_zero (s : Solution a f R) (k : Fin (rank a.row))
    (h : k ∈ p.deletedPositions s.U x) :
    (Damping.directions (p.savedRadius s.U x) (0:T (rank a.row)) k).val = p.commonPhase s.U x := by
  let i := (physicalLabel a k).1
  have hr := p.safe.widths.one
  have q := s.symmetry i 0 (by rw [norm_zero]; linarith)
  rw [Reality.mirror_zero] at q
  have z : (Coupled.ext (s.U.u i) 0).re = 0 := by
    have e := congrArg Complex.re q
    simp only [Reality.mirror,Complex.neg_re,Complex.conj_re] at e
    linarith only [e]
  have d : (physicalLabel a k).2 ∈ deletedIn a ((p.safe.widths.geom s.U).deleted x) i :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  simp only [Damping.directions,p.saved_node,savedPhysicalNode,fittedNode,Geometry.savedEntry,if_pos d]
  rw [EdgePayment.normalized_exp _ _ _ (p.phase_unit s.U x)]
  unfold i at z d
  rw [if_pos d]
  simp [Complex.mul_re,z]

#print axioms saved_dir_bound
#print axioms saved_dir_zero
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

