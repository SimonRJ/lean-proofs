import QuantRateControl
import QuantRateLater
import QuantRateTopFull

/-! Propagation of the improved estimates through the actual fixed
point. Neither the original field nor the centred field is replaced by
a new choice of solution. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

variable {R C : ℝ}

theorem top_displacement_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ s : Solution a f R,
      ‖s.v (first a)‖ ≤ C * step a.M^2 ∧ ‖s.U.u (first a)‖ ≤ C * step a.M^2 := by
  obtain ⟨L,hL,m,H⟩ := fitted_gradient_top_rate R hR
  obtain ⟨n,G⟩ := controls_uniform R hR
  obtain ⟨k,P⟩ := prepared_uniform R hR
  refine ⟨2*L+1,by positivity,m+n+k,?_⟩
  intro b hm g hg reg s
  have bd := Bands.sharp_rank b
  have p := P b (by omega) bd g hg reg
  have hv := s.row_bound (G b (by omega) g hg reg p) (first b)
    (B:=L * step b.M^2) (fun z hz => H b (by omega) bd g hg reg z (by linarith))
  have ht := s.centre_norm p.safe.widths (first b)
  constructor <;> linarith only [hv,ht,sq_nonneg (step b.M),norm_nonneg (s.v (first b))]

def localCost (R C : ℝ) := 2*C*(16*R)^6 + 2*(C+1)^2 + C + diagCost R + 1

theorem localCost_pos (h : 0 < C) : 0 < localCost R C := by
  have := diagCost_pos R
  unfold localCost
  positivity

theorem Solution.later_cost (s : Solution a f R) (b : Controls a f R)
    (i : Fin a.tail.length) {c : ℂ} (hC : 0 < C)
    (hc : ‖c‖^2 ≤ C * step a.M)
    (cubic : ∀ z : ℂ, ‖z‖ ≤ 40*R →
      ‖(fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) i.succ z - c*z^3‖ ≤
        C * step a.M) :
    ‖s.v i.succ‖^2 ≤ localCost R C * step a.M ∧
    ‖c‖^2 ≤ localCost R C * step a.M ∧
    (∀ z : ℂ, ‖z‖ ≤ 16*R+1 →
      ‖(fittedSource a f).gradient (laws a R) s.v i.succ z - c*z^3‖ ≤ localCost R C * step a.M) := by
  have hr := b.radius
  letI : ∀ l, IsProbabilityMeasure (laws a R l) := prob a hr
  have rp : 0 < R := by linarith
  let v := step a.M
  have vp : 0 < v := (step_range a).1
  have vs : v^2 ≤ v := step_sq_le a
  have dp := diagCost_pos R
  let A := ‖c‖*(16*R)^3
  have base : ‖s.v i.succ‖ ≤ C*v + A + v^2/8 := by
    apply s.row_bound b
    intro z hz
    have q := cubic z (by linarith)
    have u : ‖c*z^3‖ ≤ A := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 3) (norm_nonneg _)
    linarith only [norm_sub_norm_le ((fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) i.succ z) (c*z^3),q,u]
  have a2 : A^2 ≤ C * v * (16*R)^6 := by
    rw [show A^2 = ‖c‖^2 * (16*R)^6 by unfold A; ring]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have sv : ‖s.v i.succ‖^2 ≤ 2*C*(16*R)^6*v + 2*(C+1)^2*v := by
    have e : ‖s.v i.succ‖ ≤ A + (C+1)*v := by linarith only [base,vs,vp]
    have f := pow_le_pow_left₀ (norm_nonneg _) e 2
    linarith only [f,a2,sq_nonneg (A - (C+1)*v),mul_le_mul_of_nonneg_left vs (sq_nonneg (C+1))]
  have cst : C + diagCost R + 1 ≤ localCost R C := by
    unfold localCost
    linarith only [mul_pos hC (show 0 < (16*R)^6 by positivity),sq_nonneg (C+1)]
  refine ⟨?_, hc.trans (mul_le_mul_of_nonneg_right (by linarith only [cst,dp]) vp.le),?_⟩
  · unfold localCost
    change ‖s.v i.succ‖^2 ≤ _ * v
    linarith only [sv,mul_pos hC vp,mul_pos dp vp,vp]
  · intro z hz
    have imp := b.toKernels.cubic s.analytic s.small i.succ (c:=c) (E:=C*v)
      (fun w hw => cubic w (by linarith)) z hz
    have cap : rateCell a (diagCost R) i.succ i.succ ≤ diagCost R*v := by
      unfold rateCell
      rw [if_pos rfl,if_neg (show i.succ ≠ first a from Fin.succ_ne_zero i)]
      exact min_le_right _ _
    have vs1 := (norm_le_pi_norm s.v i.succ).trans s.small
    refine imp.trans ?_
    unfold rateQ
    change rateCell a (diagCost R) i.succ i.succ/8 * ‖s.v i.succ‖ + v^2/8 * ‖s.v‖ + C*v ≤ _ * v
    have t := mul_le_mul cap vs1 (norm_nonneg _) (mul_pos dp vp).le
    have u := mul_le_mul vs s.small (norm_nonneg _) vp.le
    linarith only [t,u,vp,mul_pos dp vp,mul_le_mul_of_nonneg_right cst vp.le]

theorem later_displacement_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (i : Fin a.tail.length),
      ∃ c : ℂ, ‖s.v i.succ‖^2 ≤ C * step a.M ∧ ‖c‖^2 ≤ C * step a.M ∧
        (∀ z : ℂ, ‖z‖ ≤ 16*R+1 →
         ‖(fittedSource a f).gradient (laws a R) s.v i.succ z - c*z^3‖ ≤ C * step a.M) := by
  obtain ⟨L,hL,m,H⟩ := fitted_gradient_later_rate R hR
  obtain ⟨n,G⟩ := controls_uniform R hR
  obtain ⟨k,P⟩ := prepared_uniform R hR
  refine ⟨localCost R L,localCost_pos hL,m+n+k,?_⟩
  intro b hm g hg reg s i
  have bd := Bands.sharp_rank b
  have p := P b (by omega) bd g hg reg
  obtain ⟨c,hc,h⟩ := H b (by omega) bd g hg reg i
  exact ⟨c,s.later_cost (G b (by omega) g hg reg p) i hL hc h⟩

#print axioms top_displacement_rate
#print axioms Solution.later_cost
#print axioms later_displacement_rate
end OPAC038.Torus.Iterated.Fitted.Outside

