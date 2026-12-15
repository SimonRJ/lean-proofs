import QuantRatePaddedTopScalar

/-! Exact normalization of the padded trace correction. The discarded
low band is handled by its first mass, while the high-band frequencies
have second mass exactly one. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled TopKernel

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

theorem high_linear_eq (p : QuantLog.Labels a f) (z : ℂ × ℂ) :
    QuantLog.count a f p * (linearTop p z.1 * linearTop p z.2 / 2) =
      -(topMass a f p:ℂ)*(z.1*z.2/2) := by
  rw [QuantLog.count,show (fittedSource a f).multiplicity p = Sweep.cycles f p.val from rfl]
  unfold topMass linearTop phase
  push_cast
  rw [show Complex.I * ((p.val:ℂ)*(topTau a f:ℂ)) * z.1 / (N a:ℂ) *
      (Complex.I * ((p.val:ℂ)*(topTau a f:ℂ)) * z.2 / (N a:ℂ)) =
      Complex.I^2 * ((p.val:ℂ)*(topTau a f:ℂ))^2 * z.1 * z.2 / (N a:ℂ)^2 by ring,
    Complex.I_sq]
  ring

theorem phase_unit (hR : 1 ≤ R) {p : QuantLog.Labels a f} (hp : 0 < phase p)
    (hs : phase p * (40*R) ≤ step a.M ^ 2) : phase p ≤ 1 := by
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have s2 : step a.M^2 ≤ 1 := by linarith only [pow_le_pow_left₀ sp.le sm 2]
  exact (le_mul_of_one_le_right hp.le (by linarith : 1 ≤ 40*R)).trans (hs.trans s2)

theorem padded_top_bound (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hr : 1 ≤ R) (hc : 0 < C) (U : Fields a R) (D : QuantLog.Labels a f → ℂ)
    (hu : ‖U.u (first a)‖ ≤ C * step a.M^2)
    (hs : ∀ p : QuantLog.Labels a f, phase p * (40*R) ≤ step a.M^2)
    (near : ∀ p : QuantLog.Labels a f, standard a.M < p.val →
      |TopKernel.ratio p - 1| ≤ step a.M^2 * phase p)
    (bd : ∀ p, ‖D p‖ ≤ 4)
    (high : ∀ p, standard a.M < p.val → ‖D p + 1/2‖ ≤ 100 * step a.M^2)
    (z : ℂ × ℂ) (hz : z ∈ QuantSeries.disk (4*R)) :
    ‖QuantLog.separated (fun p => QuantLog.count a f p * D p)
      (QuantLog.amp f U (first a)) (QuantLog.amp f U (first a)) z - z.1*z.2/2‖ ≤
        419 * (40*R+C)^2 * step a.M^2 := by
  let A := fun p : QuantLog.Labels a f => if standard a.M < p.val then topMass a f p else (0:ℝ)
  let L := fun p : QuantLog.Labels a f => if standard a.M < p.val then (0:ℝ) else firstMass p
  let H := 40*R+C
  let V := step a.M^2
  let F := QuantLog.amp f U (first a)
  have hi : ∑ p, A p = 1 := topMass_high hf reg
  have lo : ∑ p, L p ≤ V := first_low_rate hf reg
  have b (p : QuantLog.Labels a f) :
      ‖QuantLog.count a f p * D p * F p z.1 * F p z.2 - (A p:ℂ)*(z.1*z.2/2)‖ ≤
        A p * (403 * H^2 * V) + L p * (16 * H^2) := by
    have hp := phase_pos hf reg p
    have h₁ := amp_linear hr hc U p hp (hs p) hz.1 hu
    have h₂ := amp_linear hr hc U p hp (hs p) hz.2 hu
    have cc : ‖QuantLog.count a f p‖ = (Sweep.cycles f p.val : ℝ) := Complex.norm_natCast _
    have qp : 0 ≤ scaleTop p R C := (norm_nonneg _).trans h₁.1
    by_cases e : standard a.M < p.val
    · simp only [A,L,if_pos e,zero_mul,add_zero]
      have b' := align_scalar qp (sq_nonneg _) (high p e) h₁.2.1 h₂.2.1 h₁.1
        (h₁.2.2 (near p e)) (h₂.2.2 (near p e))
      rw [show QuantLog.count a f p * D p * F p z.1 * F p z.2 -
          (topMass a f p:ℂ)*(z.1*z.2/2) =
        QuantLog.count a f p * (D p*F p z.1*F p z.2 + linearTop p z.1 * linearTop p z.2 / 2)
          by rw [mul_add,high_linear_eq]; ring,norm_mul,cc]
      refine (mul_le_mul_of_nonneg_left b' (Nat.cast_nonneg (α:=ℝ) (Sweep.cycles f p.val))).trans_eq ?_
      unfold scaleTop topMass phase H V
      ring
    · simp only [A,L,if_neg e,Complex.ofReal_zero,zero_mul,zero_add,sub_zero]
      rw [norm_mul,norm_mul,norm_mul,cc]
      have b' := mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (bd p) (Nat.cast_nonneg (α:=ℝ) (Sweep.cycles f p.val)))
        h₁.2.1 (norm_nonneg _) (by positivity)) h₂.2.1 (norm_nonneg _) (by positivity)
      refine b'.trans ?_
      have t := phase_unit hr hp (hs p)
      have nn : 0 ≤ firstMass p := by unfold firstMass; positivity
      refine le_trans ?_ (mul_le_of_le_one_right (show 0 ≤ firstMass p * (16*H^2) by positivity) t)
      unfold scaleTop firstMass H
      exact le_of_eq (by ring)
  have e : (∑ p, (A p:ℂ) * (z.1*z.2/2)) = z.1*z.2/2 := by
    rw [← sum_mul,← Complex.ofReal_sum,hi,Complex.ofReal_one,one_mul]
  rw [QuantLog.separated,← e,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => b p).trans ?_)
  rw [sum_add_distrib,← sum_mul,← sum_mul,hi,one_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ 16*H^2))).trans_eq
    (by unfold H V; ring)

#print axioms padded_top_bound
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog

