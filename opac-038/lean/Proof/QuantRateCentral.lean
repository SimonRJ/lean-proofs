import QuantRateField
import QuantRateCurvatureRepresented
import QuantRateMask
import QuantRateWallJac

/-! Decay for the actual displacement on all blocks, including the
diagonal of the bidisk. The mask contains the sum of the non-linear
power remainder, all within-block terms and all mixed interactions. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Spin.Empirical
variable {R C : ℝ}

theorem later_wall_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (i : Index a), i ≠ first a →
      ∀ x : Coord a i, Represented R (C * step a.M) i i x x
        (QuantSeries.pairing R (logDisk f s.U i) i i x x) := by
  obtain ⟨L,hL,m,H⟩ := later_displacement_rate R hR
  obtain ⟨n,G⟩ := later_curvature_represented R L hR
  refine ⟨curvatureCost R L,curvatureCost_pos R hL.le,m+n,?_⟩
  intro b hm g hg reg s i hi
  change Fin (b.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    obtain ⟨c,hv,hc,h⟩ := H b (by omega) g hg reg s i
    exact G b (by omega) g hg reg s i c hv hc h

structure CentralRates (s : Solution a f R) (w : Widths a f R) (C : ℝ) : Prop where
  top : ∀ base z, active (s.geometry w).D R (topTurns a f) z →
    let H := centredH f s.U base
    Represented R (C * step a.M ^ 2) (first a) (first a) (z (first a)) (z (first a))
      (H {first a} (single (first a) (z (first a))) - H ∅ 0)
  later : ∀ base i, i ≠ first a → ∀ x : Coord a i,
    let H := centredH f s.U base
    Represented R (C * step a.M) i i x x (H {i} (single i x) - H ∅ 0)
  rate : ((blocks a : ℝ)-1) * (2*step a.M^2 / (blocks a:ℝ))/2 ≤ C * step a.M ^ 2
  pair : ∀ base (z : Product a) (i j : Index a) (I : Finset (Index a)),
    i ≠ j → i ∉ I → j ∉ I →
      let H := centredH f s.U base
      Represented R (2*step a.M^2 / (blocks a:ℝ)) i j (z i) (z j)
        (Rectangle.inc (masked H z) i (insert j I) - Rectangle.inc (masked H z) i I)
  deriv : ∀ z, active (s.geometry w).D R (topTurns a f) z → ∀ k,
     ‖topDerivs s.U z k‖ ≤ C * step a.M ^ 2 / 2

theorem central_rates (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (w : Widths a f R),
      CentralRates s w C := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨T,hT,m,H⟩ := top_displacement_rate R hR
  obtain ⟨L,hL,n,G⟩ := later_wall_rate R hR
  obtain ⟨u,T₀⟩ := top_joint_uniform R hR
  obtain ⟨v,L₀⟩ := later_joint_uniform R hR
  obtain ⟨t,M₀⟩ := mixed_joint_uniform R hR
  let C := 2*(40*R+T)^2 + T + 1 + (20000*(40*R+1)^2+L)
  have tC : 2*(40*R+T)^2 + T + 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have lC : 20000*(40*R+1)^2+L ≤ C := le_add_of_nonneg_left (by positivity)
  have hC : 1 ≤ C := by linarith only [tC,hT,sq_nonneg (40*R+T)]
  refine ⟨C,zero_lt_one.trans_le hC,m+n+u+v+t,?_⟩
  intro b hm g hg reg s w
  have bd := Bands.sharp_rank b
  have ht := (H b (by omega) g hg reg s).2
  have ps := (step_range b).1
  have hb : (s.geometry w).D.b = topTurns b g * R := (s.geometry w).db
  refine ⟨?_,?_,(mixed_joint_rate b).trans (le_mul_of_one_le_left (sq_nonneg _) hC),?_,?_⟩
  · intro base z hz
    dsimp only
    rw [centred_single]
    exact (T₀ b (by omega) bd g hg reg s.U T ht _ _ w.ht hb z hz).mono hr
      (mul_le_mul_of_nonneg_right tC (sq_nonneg _))
  · intro base i hi x
    dsimp only
    rw [centred_single]
    exact (L₀ b (by omega) bd g hg reg s.U i hi x L (G b (by omega) g hg reg s i hi x)).mono hr
      (mul_le_mul_of_nonneg_right lC ps.le)
  · intro base z i j I ne hi hj
    dsimp only
    rw [centred_rectangle hr g s.U base z ne hi hj]
    exact M₀ b (by omega) bd g hg reg s.U z i j I ne hi hj
  · intro z hz k
    have tc : T ≤ C := by linarith only [tC,sq_nonneg (40*R+T)]
    exact (top_derivs_rate hR s.U ht w.ht hb hz k).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right tc (sq_nonneg _)) (by norm_num))

#print axioms later_wall_rate
#print axioms central_rates
end OPAC038.Torus.Iterated.Fitted.Outside

