import QuantRatePowerScalar

/-! The retained cubic in the physical power derivative, before
restoring the complex trace denominators. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

def cubicEntry (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (k : ↥(powers a f)) : ℂ :=
  let s := fittedSource a f
  cubicUnit (laterDim a i) (s.multiplicity k) ((s.frequency k:ℝ) * laterDepth a i)
    (s.realWeight k i.succ / s.aligned k) (laterSigma a widthJ i)

def powerCubic (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) : ℂ :=
  ∑ k, cubicEntry a f i k

theorem cubicEntry_bound (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (k : ↥(powers a f))
    (hs : laterSigma a widthJ i ≤ 1/8) :
    let s := fittedSource a f
    let x := (s.frequency k:ℝ)*laterDepth a i
    ‖cubicEntry a f i k‖ ≤
      256*laterRatio a i*(laterSigma a widthJ i)^3 / (laterDim a i:ℝ)^2 *
        ((s.multiplicity k:ℝ)*(x*exp (-x/4))) := by
  intro s x
  have xp : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (later_pos a i).le
  have hw := div_nonneg (s.weight_nonneg k i.succ) (s.aligned_nonneg k)
  have rp : 0 ≤ laterRatio a i := by unfold laterRatio; positivity
  exact single_cubic_bound xp rp hw (laterRatio_decay a f i k) (laterSigma_step a i).1.le hs

theorem powerCubic_bound {a : Sample} {f : ℕ → ℕ}
    (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length)
    (hs : laterSigma a widthJ i ≤ 1/8) :
    ‖powerCubic a f i‖^2 ≤ 20480000000000 * step a.M := by
  have sp := (laterSigma_step a i).1
  have rp : 0 ≤ laterRatio a i := by unfold laterRatio; positivity
  have e : ‖powerCubic a f i‖ ≤ 640000 * laterSigma a widthJ i := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => cubicEntry_bound a f i k hs).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (LaterAbel.first_scaled reg i)
      (by positivity : 0 ≤ 256*laterRatio a i*(laterSigma a widthJ i)^3 /
        (laterDim a i:ℝ)^2)).trans ?_
    simpa only [mul_one,one_pow] using later_taylor_total a i (show (0:ℝ) < 1 by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans ?_
  linarith only [(laterSigma_step a i).2]

theorem cubic_remainder (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (k : ↥(powers a f))
    {H : ℝ} {z : ℂ} (hz : ‖z‖ ≤ H) (hs : laterSigma a widthJ i * H ≤ 1/8) :
    let s := fittedSource a f
    let x := (s.frequency k:ℝ)*laterDepth a i
    ‖s.num k i.succ z - oneJet a f i z k - cubicEntry a f i k * z^3‖ ≤
      13824*laterRatio a i*(laterSigma a widthJ i*H)^4 / (laterDim a i:ℝ)^2 *
        ((s.multiplicity k:ℝ)*(x*exp (-x/4))) := by
  intro s x
  have eq : (∑ j, s.weight k j) = (s.aligned k : ℂ) := by
    simp only [FiniteSource.weight_real,FiniteSource.aligned,Complex.ofReal_sum]
  have he : Complex.I * (s.frequency k:ℂ) * (s.width i.succ:ℂ) * z =
      Complex.I * (x:ℂ) * ((laterSigma a widthJ i:ℂ)*z) := by
    rw [show s.width i.succ = laterDepth a i * laterSigma a widthJ i from width_later a f i]
    unfold x
    push_cast
    ring
  have ht : ‖(laterSigma a widthJ i:ℂ)*z‖ ≤ laterSigma a widthJ i * H := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (laterSigma_step a i).1]
    exact mul_le_mul_of_nonneg_left hz (laterSigma_step a i).1.le
  have xp : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (later_pos a i).le
  have hw := div_nonneg (s.weight_nonneg k i.succ) (s.aligned_nonneg k)
  have rp : 0 ≤ laterRatio a i := by unfold laterRatio; positivity
  rw [FiniteSource.num,FiniteSource.A,eq,FiniteSource.weight_real,← Complex.ofReal_div,he,
    show s.size i.succ = laterDim a i from jet_later_size a f i]
  exact single_power_cubic xp rp hw (laterRatio_decay a f i k) ht hs

theorem later_fourth_total (a : Sample) (i : Fin a.tail.length) {H : ℝ} (hp : 0 < H) :
    13824*laterRatio a i*(laterSigma a widthJ i*H)^4 / (laterDim a i:ℝ)^2 *
      (50*(a.M:ℝ)) ≤ (1728000000 * H^4) * step a.M := by
  have sp := (laterSigma_step a i).1
  calc
    _ = (54*laterSigma a widthJ i*H) *
        (256*laterRatio a i*(laterSigma a widthJ i*H)^3 / (laterDim a i:ℝ)^2 *
          (50*(a.M:ℝ))) := by ring
    _ ≤ (54*laterSigma a widthJ i*H) * (640000 * H^3 * laterSigma a widthJ i) :=
      mul_le_mul_of_nonneg_left (later_taylor_total a i hp) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (laterSigma_step a i).2 (by positivity : 0 ≤ H^4)]

theorem powerCubic_remainder {a : Sample} {f : ℕ → ℕ}
    (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length)
    {H : ℝ} (hp : 0 < H) {z : ℂ} (hz : ‖z‖ ≤ H) (hs : laterSigma a widthJ i * H ≤ 1/8) :
    ‖(∑ k, (fittedSource a f).num k i.succ z) - powerJet a f i z - powerCubic a f i * z^3‖ ≤
      (1728000000 * H^4) * step a.M := by
  rw [powerCubic,Finset.sum_mul,← oneJet_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => cubic_remainder a f i k hz hs).trans ?_)
  rw [← Finset.mul_sum]
  have sp := (laterSigma_step a i).1
  have rp : 0 ≤ laterRatio a i := by unfold laterRatio; positivity
  exact (mul_le_mul_of_nonneg_left (LaterAbel.first_scaled reg i)
    (by positivity : 0 ≤ 13824*laterRatio a i*(laterSigma a widthJ i*H)^4 /
      (laterDim a i:ℝ)^2)).trans (later_fourth_total a i hp)

#print axioms powerCubic_bound
#print axioms powerCubic_remainder
end OPAC038.Torus.Iterated.Fitted.Outside

