import QuantExteriorWeight
import PhysicalTrace

/-! Normalisations for the exact powers, heights and cross ratios on the
    fitted list. Strict radial separation is obtained from the actual
    hierarchy and the field bound. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def gap (a : Sample) (f : ℕ → ℕ) (i j : Index a) :=
  1 - Real.exp ((fittedSource a f).depth i - (fittedSource a f).depth j)

def angle (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (x : ℂ) :=
  ((fittedSource a f).width i:ℂ) * FiniteSource.node U.u i x

theorem gap_pos (a : Sample) (f : ℕ → ℕ) {i j : Index a} (lt : i < j)
    (dj : 0 < (fittedSource a f).depth j) : 0 < gap a f i j := by
  unfold gap
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [dj,depth_order a f i j lt]))

theorem angle_sep (h : Safe a f R) (U : Fields a R)
    {i j : Index a} (lt : i < j) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖Complex.I * (angle f U j y - angle f U i x)‖ < (fittedSource a f).depth j / 2 := by
  let s := fittedSource a f
  have nj : j ≠ s.top := ne_of_gt ((first_le a i).trans_lt lt)
  have dj := h.hierarchy.depth j nj
  have wj := h.hierarchy.widths j nj
  have wi : s.amplitude R i ≤ s.depth j / 4 := by
    by_cases hi : i = s.top
    · rw [hi]
      refine le_trans ?_ wj
      unfold FiniteSource.amplitude
      rw [abs_of_pos h.widths.rad_pos,abs_of_pos (h.widths.rad_pos.trans_le (h.widths.rad_le j))]
      exact mul_le_mul_of_nonneg_right (h.widths.rad_le j) (by linarith only [h.widths.one])
    · exact (h.hierarchy.widths i hi).trans
        (by linarith only [depth_order a f i j lt,dj])
  have pt (k : Index a) (z : ℂ) (hz : ‖z‖ ≤ R) :
      ‖angle f U k z‖ < s.amplitude R k := by
    have ne : 0 < |s.width k| := abs_pos.mpr (h.widths.rad_pos.trans_le (h.widths.rad_le k)).ne'
    have u : ‖Coupled.ext (U.u k) z‖ ≤ 1/4 :=
      (Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u k).trans U.bound)
    rw [angle,FiniteSource.amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_left ((norm_add_le _ _).trans_lt (by linarith only [hz,u])) ne
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans_lt (by linarith only [pt j y hy,pt i x hx,wi,wj])

theorem cross_restore (h : Safe a f R) (U : Fields a R)
    {i j : Index a} (lt : i < j) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    1 - fittedNode f U j y / fittedNode f U i x =
      (gap a f i j:ℂ) * Complex.exp ((fittedSource a f).crossLog i j
        (FiniteSource.node U.u i x) (FiniteSource.node U.u j y)) := by
  let s := fittedSource a f
  let A := (s.depth i:ℂ) - (s.depth j:ℂ)
  let T := Complex.I * (angle f U j y - angle f U i x)
  have eq : fittedNode f U j y / fittedNode f U i x = Complex.exp (A+T) := by
    rw [fittedNode,fittedNode, ← Complex.exp_sub]
    congr 1
    unfold A T angle FiniteSource.node s
    ring
  have b : ‖Complex.exp (A+T)‖ < 1 := by
    rw [Complex.norm_exp,Real.exp_lt_one_iff,Complex.add_re]
    have bt : T.re < s.depth j/2 := (Complex.re_le_norm _).trans_lt (angle_sep h U lt hx hy)
    rw [show A.re = s.depth i - s.depth j by simp [A]]
    linarith only [bt,depth_order a f i j lt]
  have ne : 1 - Complex.exp (A+T) ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at b
    exact lt_irrefl _ b
  have g : (gap a f i j:ℂ) = 1 - Complex.exp A := by
    simp [gap,A,s,Complex.ofReal_exp]
  have ng : (gap a f i j:ℂ) ≠ 0 := by
    exact_mod_cast (gap_pos a f lt
      (h.hierarchy.depth _ (ne_of_gt ((first_le a i).trans_lt lt)))).ne'
  rw [eq]
  change 1 - Complex.exp (A+T) =
    (gap a f i j:ℂ)*Complex.exp (Complex.log ((1-Complex.exp (A+T))/(1-Complex.exp A)))
  rw [← g,Complex.exp_log (div_ne_zero ne ng),mul_div_cancel₀ _ ng]

theorem height_restore (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (x : ℂ) :
    ((fittedNode f U i x) ^ (fittedSource a f).height i)⁻¹ =
      (↑(Real.exp ((fittedSource a f).depth i * (fittedSource a f).height i)) : ℂ) *
      Complex.exp (-((fittedSource a f).height i : ℂ) * (angle f U i x * Complex.I)) := by
  rw [fittedNode,← Complex.exp_nat_mul,← Complex.exp_neg,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  simp only [angle,FiniteSource.node,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem power_restore {C : ℂ} {D : ℝ} (hc : C ≠ 0) (hd : 0 < D) (m : ℕ) :
    C^m = ((D^m:ℝ):ℂ) * Complex.exp ((m:ℂ) * Complex.log (C/D)) := by
  have ne : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Complex.ofReal_pow,Complex.exp_nat_mul,Complex.exp_log (div_ne_zero hc ne),
      ← mul_pow,mul_div_cancel₀ _ ne]

#print axioms angle_sep
#print axioms cross_restore
#print axioms height_restore
#print axioms power_restore
end OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct

