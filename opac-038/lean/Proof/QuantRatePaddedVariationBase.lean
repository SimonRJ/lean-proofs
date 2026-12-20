import QuantRatePaddedBase

/-! Linearity and locality of the full padded empirical contrast.
Every inserted zero has the same unit mass as a retained coordinate. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Spin FittedReference
variable {a : Sample} (g : Geometry a) (x : Circles a) (i : Index a)
variable {F G : ℂ → ℂ}

theorem drift_congr (e : ∀ y, ‖y‖ ≤ g.L → F y = G y) :
    drift g x i F = drift g x i G := by
  have hr : 1 ≤ g.L := by linarith only [g.large]
  unfold drift
  rw [integral_congr_ae ((support a hr i).mono e)]
  exact congrArg (· - _) (sum_congr rfl fun j _ => e _ (g.saved_bound x i j))

theorem drift_const (c : ℂ) : drift g x i (fun _ => c) = 0 := by
  haveI := prob a (by linarith only [g.large] : 1 ≤ g.L) i
  simp [drift,nsmul_eq_mul]

theorem drift_add_integrable (hf : Integrable F (laws a g.L i))
    (hg : Integrable G (laws a g.L i)) :
    drift g x i (fun y => F y + G y) = drift g x i F + drift g x i G := by
  unfold drift
  rw [sum_add_distrib,integral_add hf hg]
  ring

theorem drift_sub_integrable (hf : Integrable F (laws a g.L i))
    (hg : Integrable G (laws a g.L i)) :
    drift g x i (fun y => F y - G y) = drift g x i F - drift g x i G := by
  unfold drift
  rw [sum_sub_distrib,integral_sub hf hg]
  ring

theorem drift_const_mul_integrable (c : ℂ) (_hf : Integrable F (laws a g.L i)) :
    drift g x i (fun y => c * F y) = c * drift g x i F := by
  unfold drift
  rw [← mul_sum,integral_const_mul]
  ring

theorem drift_add (hf : ContinuousOn F (closedBall 0 g.L))
    (hg : ContinuousOn G (closedBall 0 g.L)) :
    drift g x i (fun y => F y + G y) = drift g x i F + drift g x i G := by
  have hr : 1 ≤ g.L := by linarith only [g.large]
  exact drift_add_integrable g x i (QuantLog.ref_int hr (width_pos a i) hf)
    (QuantLog.ref_int hr (width_pos a i) hg)

theorem drift_sub (hf : ContinuousOn F (closedBall 0 g.L))
    (hg : ContinuousOn G (closedBall 0 g.L)) :
    drift g x i (fun y => F y - G y) = drift g x i F - drift g x i G := by
  have hr : 1 ≤ g.L := by linarith only [g.large]
  exact drift_sub_integrable g x i (QuantLog.ref_int hr (width_pos a i) hf)
    (QuantLog.ref_int hr (width_pos a i) hg)

theorem drift_const_mul (c : ℂ) (hf : ContinuousOn F (closedBall 0 g.L)) :
    drift g x i (fun y => c * F y) = c * drift g x i F :=
  drift_const_mul_integrable g x i c
    (QuantLog.ref_int (by linarith only [g.large]) (width_pos a i) hf)

theorem drift_affine (c b : ℂ) :
    drift g x i (fun y => c + b*y) = b * (∑ j, g.savedEntry x i j) := by
  have hr : 1 ≤ g.L := by linarith only [g.large]
  have d : ContinuousOn (fun y : ℂ => y) (closedBall 0 g.L) := continuousOn_id' _
  rw [drift_add g x i continuousOn_const (continuousOn_const.mul d),
    drift_const,zero_add,drift_const_mul g x i b d,drift,laws,mean_zero _ hr,mul_zero,sub_zero]

#print axioms drift_affine
#print axioms drift_congr
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
