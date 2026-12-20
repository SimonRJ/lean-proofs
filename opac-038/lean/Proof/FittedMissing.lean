import FittedPowers
import TransportBranches

/-!
# The removed logarithms of the fitted analytic contour

Both terms use their removable values on the diagonal. Every finite
list in the disk is allowed, including lists with repeated zeros.
The estimate uses the measured widths of the same column and the
norm of the actual disk fields.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep WindowLaw Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def missingLog (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (x y : ℂ) : ℂ :=
  Complex.log (1 + TransportFix.dd (Coupled.ext (U.u i)) x y) +
    (fittedSource a f).sineLog i (x + Coupled.ext (U.u i) x) (y + Coupled.ext (U.u i) y)

theorem Widths.rad_cap (w : Widths a f R) (i : Index a) :
    (fittedSource a f).width i * R ≤ 1/250 := by
  have h : turnsAt a f i * R ≤ 1/2000 := by
    change Fin (a.tail.length+1) at i
    induction i using Fin.cases with
    | zero => exact w.small
    | succ j =>
      rw [turnsAt_later]
      exact (w.later j).2.2
  change 2*π * turnsAt a f i * R ≤ 1/250
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*π),Real.pi_le_four]

theorem fitted_dd_small (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖TransportFix.dd (Coupled.ext (U.u i)) x y‖ ≤ 1/100 := by
  have r := w.large
  have d := TransportFix.dd_disk (R:=R) (b:=16*R) (D:=1/4)
    (by linarith only [r]) (by linarith only [r]) (U.holo i)
    (fun z _ => (Coupled.ext_norm _ z).trans ((norm_le_pi_norm U.u i).trans U.bound))
    hy (hx.trans (by linarith only [r]))
  refine d.trans ?_
  rw [div_le_iff₀ (by linarith only [r] : 0 < 16*R-R)]
  linarith only [r]

theorem fitted_sine_small (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖((fittedSource a f).width i : ℂ) *
      ((x + Coupled.ext (U.u i) x) - (y + Coupled.ext (U.u i) y)) / 2‖ ≤ 1/100 := by
  have pos := w.rad_pos.trans_le (w.rad_le i)
  have point (z : ℂ) (hz : ‖z‖ ≤ R) :
      ‖((fittedSource a f).width i : ℂ)*(z + Coupled.ext (U.u i) z)‖ ≤ 1/100 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    have hn : ‖Coupled.ext (U.u i) z‖ ≤ 1/4 :=
      (Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u i).trans U.bound)
    have h : ‖z + Coupled.ext (U.u i) z‖ ≤ 2*R :=
      (norm_add_le _ _).trans (by linarith only [w.one,hz,hn])
    refine (mul_le_mul_of_nonneg_left h pos.le).trans ?_
    linarith only [w.rad_cap i]
  rw [norm_div,Complex.norm_ofNat,mul_sub]
  linarith only [point x hx,point y hy,
    norm_sub_le (((fittedSource a f).width i : ℂ)*(x + Coupled.ext (U.u i) x))
      (((fittedSource a f).width i : ℂ)*(y + Coupled.ext (U.u i) y))]

theorem fitted_sine_log (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(fittedSource a f).sineLog i (x + Coupled.ext (U.u i) x)
      (y + Coupled.ext (U.u i) y)‖ ≤ 3/200 := by
  let t := ((fittedSource a f).width i : ℂ) *
    ((x + Coupled.ext (U.u i) x) - (y + Coupled.ext (U.u i) y)) / 2
  change ‖if t = 0 then (0:ℂ) else Complex.log (Complex.sin t / t)‖ ≤ 3/200
  by_cases h : t = 0
  · rw [if_pos h,norm_zero]; norm_num
  rw [if_neg h]
  have ht : ‖t‖ ≤ 1/100 := fitted_sine_small w U i hx hy
  have hc := (FiniteSource.sine_ratio_close ht h).trans ht
  have hl := Complex.norm_log_one_add_half_le_self
    (hc.trans (by norm_num : (1:ℝ)/100 ≤ 1/2))
  rw [add_sub_cancel] at hl
  linarith only [hl,hc]

theorem missingLog_sharp (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖missingLog f U i x y‖ ≤ 3/100 := by
  have hd := fitted_dd_small w U i hx hy
  have hl := Complex.norm_log_one_add_half_le_self
    (hd.trans (by norm_num : (1:ℝ)/100 ≤ 1/2))
  unfold missingLog
  refine (norm_add_le _ _).trans ?_
  linarith only [hd,hl,fitted_sine_log w U i hx hy]

theorem missingLog_bound (w : Widths a f R) (U : Fields a R) (i : Index a)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖missingLog f U i x y‖ ≤ 1/2 :=
  (missingLog_sharp w U i hx hy).trans (by norm_num)

def missingLogs (f : ℕ → ℕ) (U : Fields a R)
    (X : (i : Index a) → Fin (a.fittedPlan.ks.get i) → ℂ) : LogPairs a :=
  fun i v q => missingLog f U i (X i v) (X i q)

theorem missingLogs_bound (w : Widths a f R) (U : Fields a R)
    (X : (i : Index a) → Fin (a.fittedPlan.ks.get i) → ℂ)
    (hX : ∀ i v, ‖X i v‖ ≤ R) (i : Index a) (v q : Fin (a.fittedPlan.ks.get i)) :
    ‖missingLogs f U X i v q‖ ≤ 1/2 :=
  missingLog_bound w U i (hX i v) (hX i q)

theorem missingLogs_defect (w : Widths a f R) (U : Fields a R)
    (X : (i : Index a) → Fin (a.fittedPlan.ks.get i) → ℂ)
    (hX : ∀ i v, ‖X i v‖ ≤ R) (J : Deleted a) :
    ‖defect a J (missingLogs f U X)‖ ≤ Iterated.price (a:=a) J :=
  defect_le J _ (fun i v q _ => missingLogs_bound w U X hX i v q)

#print axioms fitted_dd_small
#print axioms fitted_sine_log
#print axioms missingLog_sharp
#print axioms missingLog_bound
#print axioms missingLogs_bound
#print axioms missingLogs_defect

end OPAC038.Torus.Iterated.Fitted.Outside

