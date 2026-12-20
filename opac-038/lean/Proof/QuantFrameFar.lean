import QuantFrameReserve

/-! The actual high-band saving for each top coordinate beyond 1/M,
measured from the fitted centre in either chart. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


open Bands Tilt.Moments

namespace PreparedColumn

theorem high_at_centre (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)
    (hR : 10^15 ≤ R) (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hx : (p.safe.widths.geom U).FrameRegular x)
    (large : 10^10 ≤ topFactor a f * R) (size : topFactor a f * R ≤ Saddle.T a.M) :
    let g := p.safe.widths.geom U
    let c := p.actualFrame U x hR hf reg hx
    c.actual (index a.u) f a.x ≤
      exp (highBill (a:=a) c -
       ((farSet a.M (g.frameX x) (g.frameI x)).card:ℝ)*a.M/(112589990684262400*N a)) *
        c.reference (index a.u) f a.x := by
  intro g c
  let b := (farSet a.M (g.frameX x) (g.frameI x)).card
  have e : g.D.b = radius a.M (topFactor a f * R) := p.frame_radius U hf reg
  by_cases n : x (first a) ∈ g.D.narrow
  · have fc : FarCase c b := by
      left
      rw [← e]
      obtain ⟨V,v,hX,hI⟩ := g.frame_narrow x hx n
      exact ⟨V,v,hX,hI,rfl⟩
    refine (high_given a c hf reg large size fc).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)) (c.ref_nn _ _ _)
    have hn : 0 < N a := by unfold N Saddle.startBlock; positivity
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg (N a)))
  · obtain ⟨w,hI⟩ := g.frame_wide x hx n
    rw [e] at w
    refine ChartCap.high_wide c hf reg large size w hI ?_ ?_ b
      (ChartCap.wide_count p.safe.widths U x hf reg n)
    · change Outlier.replace (p.frameRad U x) (g.frameI x) = 0
      ext i; simp [hI,Outlier.replace]
    · change Outlier.replace (p.frameArg U x) (g.frameI x) = 0
      ext i; simp [hI,Outlier.replace]

end PreparedColumn

theorem frame_high_actual_far (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a),
        (p.safe.widths.geom U).FrameRegular x →
        let g := p.safe.widths.geom U
        p.highActual U x ≤ exp (p.frameCost U x -
          ((farSet a.M (g.frameX x) (g.frameI x)).card:ℝ)*a.M/(112589990684262400*N a)) *
          p.highReference U x := by
  obtain ⟨m,hm⟩ := top_factor_window hR
  refine ⟨m,?_⟩
  intro a ha f hf reg p U x hx g
  obtain ⟨lo,hi⟩ := hm a f ha hf reg
  let c := p.actualFrame U x hR hf reg hx
  let b := (farSet a.M (g.frameX x) (g.frameI x)).card
  have q := p.high_at_centre U x hR hf reg hx (by linarith only [lo,hR]) hi
  have mp : 0 < a.M := by have := big_M a.S.toSampling; omega
  have np : 0 < N a := by unfold N Saddle.startBlock; positivity
  have pos := topMoment_pos hf reg
  have hp : 0 < radius a.M 1 := by unfold radius Saddle.startBlock; positivity
  have ht : 0 < topTau a f := by unfold topTau; positivity
  have z := reprice_pairs c.X c.s c.a c.I ht hp (radius_to_topTau hf reg)
  have goal : scaledPairs (topTau a f) c.X c.s c.a c.I *
        topWeight (index a.u) (standard a.M) f a.x c.X c.s c.a c.A ≤
      exp (1/(a.M:ℝ) - (c.m:ℝ)*N a*R^2/45035996273704960 -
        (b:ℝ)*a.M/(112589990684262400*N a)) * c.reference (index a.u) f a.x := by
    refine (mul_le_mul_of_nonneg_right z (topWeight_nonneg _ _ _ _ _ _ _ _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left q (exp_pos _).le).trans ?_
    rw [← mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (c.ref_nn _ _ _)
    have t := mul_le_mul_of_nonneg_left (high_loss_coefficient hR lo)
        (show 0 ≤ (c.m:ℝ)*Saddle.startBlock a.M by positivity)
    change 2048 * (c.Iᶜ.card:ℝ) * Saddle.startBlock a.M +
        (highBill (a:=a) c - (b:ℝ)*a.M/(112589990684262400*N a)) ≤ _
    unfold highBill N Frame.m
    unfold Frame.m at t
    linarith only [t]
  rw [show c.m = removed (a:=a) (g.deleted x) (first a) from p.actualFrame_m U x hR hf reg hx] at goal
  exact goal

#print axioms PreparedColumn.high_at_centre
#print axioms frame_high_actual_far
end OPAC038.Torus.Iterated.Fitted.Outside
