import QuantLogIdentity

/-! The physical centring is one common translation in angle.
It multiplies the traces by the same factor as their variations,
so the power-gradient drift can be evaluated at the uncentred
fixed point used in the affine transport identity. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Outside (Fields fittedSource Solution Widths)

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def gauge (s : Solution a f R) (p : Labels a f) :=
  Complex.exp (-(Complex.I * ((fittedSource a f).frequency p:ℂ) *
    ((fittedSource a f).width (first a):ℂ)) * Coupled.ext (s.v (first a)) 0)

def shiftTerm (s : Solution a f R) (p : Labels a f) (i : Block a) :=
  let b := fittedSource a f
  (gauge s p - 1) * (b.weight p i / ∑ j, b.weight p j)

theorem shift_amp (s : Solution a f R) (w : Widths a f R)
    (p : Labels a f) (i : Block a) {y : ℂ} (hy : ‖y‖ ≤ R) :
    let b := fittedSource a f
    b.A p i (FiniteSource.node s.U.u i y) =
      gauge s p * b.A p i (FiniteSource.node s.v i y) + shiftTerm s p i := by
  let b := fittedSource a f
  have ne : (b.width i:ℂ) ≠ 0 := by exact_mod_cast (w.rad_pos.trans_le (w.rad_le i)).ne'
  let t := Complex.I * (b.frequency p:ℂ) * (b.width i:ℂ)
  have e : Complex.exp (t * FiniteSource.node s.U.u i y) =
      gauge s p * Complex.exp (t * FiniteSource.node s.v i y) := by
    rw [FiniteSource.node,s.shift,Reality.centred_eq _ _ s.analytic i
        (by linarith only [hy,w.one] : ‖y‖ ≤ 16*R),gauge,← Complex.exp_add,
        FiniteSource.node,Complex.ofReal_div]
    congr 1
    dsimp only [t,b] at *
    field_simp
    ring
  dsimp only [shiftTerm,FiniteSource.A]
  rw [e]
  ring

theorem shift_trace (s : Solution a f R) (w : Widths a f R) (p : Labels a f) :
    baseTrace f s.U p = gauge s p * (fittedSource a f).P (laws a R) s.v p := by
  let b := fittedSource a f
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a w.one
  have e (i : Block a) : expected f s.U i p =
      gauge s p * (∫ y, b.A p i (FiniteSource.node s.v i y) ∂laws a R i) + shiftTerm s p i := by
    have h := FiniteSource.int_shift w.one (support a w.one i) s.v s.small i
      (b.continuous_A p i).continuousOn
    unfold expected
    rw [integral_congr_ae ((support a w.one i).mono (fun y hy => shift_amp s w p i hy))]
    rw [integral_add (h.const_mul _) (integrable_const _),integral_const_mul]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have ne : (∑ i, b.weight p i) ≠ 0 := by
    rw [Outside.fitted_weight_sum]
    exact_mod_cast (Outside.physical_aligned_pos p).ne'
  have k : (∑ i, shiftTerm s p i) = gauge s p - 1 := by
    simp only [shiftTerm,← mul_sum,← sum_div]
    rw [div_self ne,mul_one]
  change 1 + ∑ i, expected f s.U i p = gauge s p * b.P (laws a R) s.v p
  simp_rw [e]
  rw [sum_add_distrib,k,← mul_sum,FiniteSource.P]
  ring

theorem shift_drift (s : Solution a f R) (w : Widths a f R) (i : Block a) (x : Coord a i) :
    let b := fittedSource a f
    drift R i x (powerGradient f s.U i) =
      drift R i x (fun y => ∑ p, b.num p i (FiniteSource.node s.v i y) / b.P (laws a R) s.v p) := by
  let b := fittedSource a f
  let G := fun y => ∑ p, b.num p i (FiniteSource.node s.v i y) / b.P (laws a R) s.v p
  have e (y z : ℂ) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
      powerGradient f s.U i y - powerGradient f s.U i z = G y - G z := by
    simp only [powerGradient,G,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    have ne : gauge s p ≠ 0 := Complex.exp_ne_zero _
    have tr := shift_trace s w p
    unfold baseTrace at tr
    rw [tr,FiniteSource.num,FiniteSource.num,FiniteSource.num,FiniteSource.num,
      shift_amp s w p i hy,shift_amp s w p i hz]
    conv_lhs => rw [← sub_div,← div_div]
    conv_rhs => rw [← sub_div]
    congr 1
    rw [div_eq_iff ne]
    ring
  unfold drift
  apply sum_congr rfl
  intro k _
  apply integral_congr_ae
  filter_upwards [support_real (full i x).n w.one] with z hz
  apply e
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact clip_limit (by linarith only [w.one]) _
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hz.1

#print axioms shift_trace
#print axioms shift_drift
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
