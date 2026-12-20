import SparseDensity
import HighWide
import HighNarrow

/-!
# Distant-point savings on either geometry

A count satisfying FarCase may be chosen separately for each frame.
For the wide case it refers to wrapped differences from a minimiser of
the capped square sum. The conclusions also apply to an externally
specified minimiser, so integration need not use the default choice.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Bands
open Tilt Tilt.Sweep Tilt.Moments Tilt.Growth Shift Outlier Clipped

variable {M m : ℕ} {H : ℝ} {f : ℕ → ℕ}

/-- The two possible geometric interpretations of a distant-label count. -/
def FarCase (p : Frame M H m) (b : ℕ) : Prop :=
  (∃ U : T (Saddle.startBlock M), rad U ≤ radius M H/16 ∧
    p.X = offsets (radius M H) U ∧ p.I = inside (radius M H) U ∧
    b = (farSet M p.X p.I).card) ∨
  (∃ j, PivotMinimum M p.X j ∧ radius M H/16 < rad (turns p.X) ∧
    p.I = ∅ ∧ p.t = 0 ∧ p.b = 0 ∧ b = (farSet M (pivotOffsets p.X j) ∅).card)

theorem exists_far (p : Frame M H m) : ∃ b, FarCase p b := by
  rcases p.geometry with ⟨U,w,eX,eI⟩|⟨w,eI,et,eb⟩
  · exact ⟨_, Or.inl ⟨U,w,eX,eI,rfl⟩⟩
  obtain ⟨j,best⟩ := pivot_exists M p.X (by unfold Saddle.startBlock; positivity)
  exact ⟨_, Or.inr ⟨j,best,w,eI,et,eb,rfl⟩⟩

def farCount (p : Frame M H m) : ℕ := Classical.choose (exists_far p)

theorem far_spec (p : Frame M H m) : FarCase p (farCount p) :=
  Classical.choose_spec (exists_far p)

theorem far_le (p : Frame M H m) {b : ℕ} (h : FarCase p b) :
    b ≤ p.m := by
  rcases h with ⟨_,_,_,_,rfl⟩|⟨_,_,_,eI,_,_,rfl⟩
  · exact card_le_card (filter_subset _ _)
  · rw [Frame.m,eI]
    exact card_le_card (filter_subset _ _)

variable (a : Sample) (p : Frame a.M H m)

def farBill {a : Sample} (p : Frame a.M H m) :=
  highBill p - (farCount p : ℝ)*a.M/(274877906944*Saddle.startBlock a.M)

/-- For any count with the specified geometry the same common saving
    survives restoration of both means and the top height factor. -/
theorem high_given (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M) {b : ℕ} (hcase : FarCase p b) :
    p.actual (index a.u) f a.x ≤
      exp (highBill p - (b:ℝ)*a.M/(274877906944*Saddle.startBlock a.M)) *
        p.reference (index a.u) f a.x := by
  rcases hcase with ⟨U,w,eX,eI,rfl⟩|⟨j,best,w,eI,et,eb,rfl⟩
  · exact Frame.fitted_narrow_far a.h a.S.toSampling a.g a.fit hf reg
      (by linarith only [large]) size p U w eX eI
  have pn : 0 < Saddle.startBlock a.M := by unfold Saddle.startBlock; positivity
  have pos : 0 < H := by linarith only [large]
  have z := wide_paid_far a.h a.S.toSampling hf reg large size p.X j best w p.s p.a
    p.mv.actualRad p.mv.actualArg p.hr (rescale p.s p.A) (rescale p.t p.B)
    (top_rescale pn a.h a.S.toSampling pos size p.mv.actualRad p.depthA)
    (top_rescale pn a.h a.S.toSampling pos size p.mv.refRad p.depthB)
  refine Frame.charged_transfer_with_gain p
    ((farSet a.M (pivotOffsets p.X j) ∅).card * (a.M:ℝ) / (274877906944*Saddle.startBlock a.M))
    ?_ (degree_payment a.h a.S.toSampling a.g a.fit hf reg.estimates pos p.mv)
  have ref : Outlier.replace p.X p.I = 0 := by ext i; simp [Outlier.replace,eI]
  have eq : liftShift (0 : Fin (Saddle.startBlock a.M) → ℝ) = 0 := by
    funext k i; simp [liftShift]
  have card : p.m = Saddle.startBlock a.M := by simp [Frame.m,eI]
  rw [ref,card,eI,← sq (Saddle.startBlock a.M:ℝ),et,eb,eq]
  rw [et] at z
  apply z.trans
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (band_nonneg _ _ _ _ _ _ _)
  apply add_le_add_right
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem high_both (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M) :
    p.actual (index a.u) f a.x ≤ exp (farBill p) * p.reference (index a.u) f a.x :=
  high_given a p hf reg large size (far_spec p)

variable {a} {ρ : Radii} {x : T (Rank a)} (d : Change a ρ x)

theorem combined_far (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ) :
    ‖weight ρ a.n f a.row a.ks x * z‖ ≤
      exp (farBill p + d.bill f) * refMass p d f z :=
  paid_with p d hf reg (high_both a p hf reg large size) split z

theorem allowance_far (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ)
    {w V : ℝ} (remaining : exp (farBill p + d.bill f + 6*w) * refMass p d f z ≤ V) :
    ‖weight ρ a.n f a.row a.ks x * z‖ ≤ exp (-6*w)*V :=
  allowance p d hf reg split z (high_both a p hf reg large size) remaining

#print axioms exists_far
#print axioms far_le
#print axioms high_given
#print axioms high_both
#print axioms combined_far
#print axioms allowance_far

end OPAC038.Torus.Iterated.Bands
