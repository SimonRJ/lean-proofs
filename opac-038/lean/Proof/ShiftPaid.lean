import ShiftFrame
import ShiftDegree
import ShiftWidePay

/-!
One comparison for all top outlier configurations on a single fitted
row. The two cases have the same reference convention, normalisation
and exponent. The low modes and all non-top factors lie outside it.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift.Frame
open Torus Tilt Tilt.Sweep Tilt.Moments Tilt.Growth Tilt.Layout Outlier Clipped
variable {M n u r x y : ℕ} {H C : ℝ} {f : ℕ → ℕ} {L : List ℕ}

theorem combined (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (p : Frame M H r) :
    touched M p.X p.s p.a p.I *
      bandProduct (index u) (standard M) f p.X (liftShift p.s) (liftShift p.a) (rescale p.s p.A) ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 + 1/(M:ℝ)) *
      bandProduct (index u) (standard M) f (Outlier.replace p.X p.I)
        (liftShift p.t) (liftShift p.b) (rescale p.t p.B) := by
  rcases p.geometry with ⟨U,w,eX,eI⟩|⟨w,eI,et,eb⟩
  · exact narrow_charge h S hf g.estimates (by linarith) size p U w eX eI
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have pos : 0 < H := by linarith
  have z := wide_paid h S hf g large size p.X w p.s p.a p.mv.actualRad p.mv.actualArg
    p.hr (rescale p.s p.A) (rescale p.t p.B)
    (top_rescale pn h S pos size p.mv.actualRad p.depthA)
    (top_rescale pn h S pos size p.mv.refRad p.depthB)
  have ref : Outlier.replace p.X p.I = 0 := by ext i;simp [Outlier.replace,eI]
  have eq : liftShift (0 : Fin (Saddle.startBlock M) → ℝ) = 0 := by
    funext k i;simp [liftShift]
  have card : p.m = Saddle.startBlock M := by simp [m,eI]
  rw [ref,card,eI,← sq (Saddle.startBlock M:ℝ),et,eb,eq]
  rwa [et] at z

theorem fitted (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (p : Frame M H r) :
    p.actual (index u) f x ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 +
        1/(M:ℝ) + p.m*Saddle.startBlock M*H) * p.reference (index u) f x :=
  charged_transfer p (combined h S hf e large size p)
    (degree_payment h S g B hf e.estimates (by linarith) p.mv)

/-- All directed top Weyl factors touching a replaced label are included
in actual. At least one label must change to absorb the cost 1/M. -/
theorem paid (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M)
    (cap : 10737418240*(C+H+2) ≤ H^2) (p : Frame M H r) (nonempty : 1 ≤ p.m) :
    exp (C*Saddle.startBlock M*p.m) * p.actual (index u) f x ≤
      exp (-((Saddle.startBlock M:ℝ)*p.m)) * p.reference (index u) f x := by
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have big : 1 ≤ M := by have := big_M S;omega
  apply (mul_le_mul_of_nonneg_left (fitted h S g B hf e large size p) (exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (absorb_error pn nonempty big (by norm_num) cap)) (ref_nn _ _ _ _)

/-- All top-label subsets may have distinct reference configurations and
distinct additional nonnegative factors W. Only the integrals on the right
need a common bound. The configuration hypotheses are pointwise on the
support of W. -/
theorem integrated (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M)
    (cap : 10737418240*(C+H+2) ≤ H^2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Finset (Fin (Saddle.startBlock M)) → Ω → Frame M H r)
    (W : Finset (Fin (Saddle.startBlock M)) → Ω → ℝ)
    (labels : ∀ J ∈ Labels.choices (Fin (Saddle.startBlock M)),
      ∀ᵐ z ∂μ, 0 < W J z → (P J z).Iᶜ = J)
    (nn : ∀ J ∈ Labels.choices (Fin (Saddle.startBlock M)), ∀ᵐ z ∂μ, 0 ≤ W J z)
    {Z : ℝ} (z0 : 0 ≤ Z)
    (hi : ∀ J ∈ Labels.choices (Fin (Saddle.startBlock M)),
      Integrable (fun z => W J z * (P J z).reference (index u) f x) μ)
    (bound : ∀ J ∈ Labels.choices (Fin (Saddle.startBlock M)),
      (∫ z, W J z * (P J z).reference (index u) f x ∂μ) ≤ Z) :
    (∫ z, ∑ J ∈ Labels.choices (Fin (Saddle.startBlock M)),
      W J z * (exp (C*Saddle.startBlock M*J.card) * (P J z).actual (index u) f x) ∂μ) ≤
      2 * exp (-((Saddle.startBlock M:ℝ)/2)) * Z := by
  let N := Saddle.startBlock M
  let Q (J : Finset (Fin N)) (z : Ω) :=
    exp (-((N:ℝ)*J.card)) * (W J z * (P J z).reference (index u) f x)
  have hq (J) (hj : J ∈ Labels.choices (Fin N)) : Integrable (Q J) μ :=
    (hi J hj).const_mul _
  have cmp (J) (hj : J ∈ Labels.choices (Fin N)) : ∀ᵐ z ∂μ,
      W J z * (exp (C*N*J.card) * (P J z).actual (index u) f x) ≤ Q J z := by
    filter_upwards [nn J hj,labels J hj] with z hz hjz
    unfold Q
    rw [mul_left_comm (exp _)]
    rcases hz.eq_or_lt with eq|pos
    · simp [← eq]
    have jpos : 1 ≤ J.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hj).1)
    have jcard : (P J z).m = J.card := by rw [m,hjz pos]
    have b := paid h S g B hf e large size cap (P J z) (jpos.trans jcard.ge)
    rw [jcard] at b
    exact mul_le_mul_of_nonneg_left b hz
  have every := (Filter.eventually_all_finset _).mpr cmp
  have pos := (Filter.eventually_all_finset _).mpr nn
  apply (integral_mono_of_nonneg _ (integrable_finset_sum _ hq) _).trans
  · rw [integral_finset_sum _ hq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (Labels.top (Saddle.first_room h S).1).1 z0)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro J hj
    unfold Q
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (bound J hj) (exp_pos _).le
  · filter_upwards [pos] with z hz using sum_nonneg (fun J hj =>
      mul_nonneg (hz J hj) (mul_nonneg (exp_pos _).le (actual_nn _ _ _ _)))
  · filter_upwards [every] with z hz using sum_le_sum hz

end OPAC038.Shift.Frame
