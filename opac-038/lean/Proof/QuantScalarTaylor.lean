import QuantScalarDamp
import QuantExpTaylor
import QuantPairIdeal

/-! A third order error bound on the quadratic polynomial of the
actual power gradient with its trace denominator set equal to one. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

theorem single_power_jet {n b : ℕ} {x w p H : ℝ} {t : ℂ}
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hw : 0 ≤ w) (har : w ≤ p * exp (-x/2))
    (ht : ‖t‖ ≤ H) (hs : H ≤ 1/8) :
    ‖(b:ℂ)*((w:ℂ)*(Complex.exp (Complex.I * (x:ℂ) * t) - 1)) / (n:ℂ)^2 -
      jetAt n t ((b:ℝ)*w*x^1) ((b:ℝ)*w*x^2)‖ ≤
    256*p*H^3 / (n:ℝ)^2 * ((b:ℝ) * (x*exp (-x/4))) := by
  let y := Complex.I * (x:ℂ) * t
  have e : y^2 = -(x:ℂ)^2*t^2 := by
    unfold y
    rw [mul_pow,mul_pow,Complex.I_sq]
    ring
  have eq : (b:ℂ)*((w:ℂ)*(Complex.exp y - 1)) / (n:ℂ)^2 -
      jetAt n t ((b:ℝ)*w*x^1) ((b:ℝ)*w*x^2) =
      (b:ℂ)*((w:ℂ)*(Complex.exp y - 1 - (y+y^2/2))) / (n:ℂ)^2 := by
    rw [e,jetAt]
    push_cast
    unfold y
    ring
  have xy : ‖y‖ ≤ x*H := by
    simp only [y,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left ht hx
  rw [eq,norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hw,Complex.norm_natCast,Complex.norm_natCast]
  have b1 := (mul_le_mul_of_nonneg_left (scalar_exp_taylor y) hw).trans
    (later_taylor_damping hx ((norm_nonneg _).trans ht) hp har (norm_nonneg _) xy hs)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) b))
    (sq_nonneg (n:ℝ))).trans_eq ?_
  ring

def oneJet (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (z : ℂ) (k : ↥(powers a f)) :=
  let s := fittedSource a f
  let x := (s.frequency k:ℝ) * laterDepth a i
  let w := (s.multiplicity k:ℝ) * (s.realWeight k i.succ / s.aligned k)
  jetAt (laterDim a i) ((laterSigma a widthJ i:ℂ)*z) (w*x^1) (w*x^2)

theorem oneJet_sum (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (z : ℂ) :
    ∑ k, oneJet a f i z k = powerJet a f i z := by
  simp only [oneJet,powerJet,jetMoment,jetAt,Complex.ofReal_sum,← Finset.sum_div,
    Finset.sum_sub_distrib,← Finset.mul_sum]

theorem oneJet_bound (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (k : ↥(powers a f))
    {H : ℝ} {z : ℂ} (hz : ‖z‖ ≤ H) (hs : laterSigma a widthJ i * H ≤ 1/8) :
    let s := fittedSource a f
    let x := (s.frequency k:ℝ)*laterDepth a i
    ‖s.num k i.succ z - oneJet a f i z k‖ ≤
      256*laterRatio a i*(laterSigma a widthJ i*H)^3 / (laterDim a i:ℝ)^2 *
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
  exact single_power_jet xp rp hw (laterRatio_decay a f i k) ht hs

theorem later_taylor_total (a : Sample) (i : Fin a.tail.length) {H : ℝ} (hp : 0 < H) :
    256*laterRatio a i*(laterSigma a widthJ i*H)^3 / (laterDim a i:ℝ)^2 *
      (50*(a.M:ℝ)) ≤ 640000 * H^3 * laterSigma a widthJ i := by
  have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have bp : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have sp := (laterSigma_step a i).1
  calc
    _ = (12800*H^3*laterSigma a widthJ i /
        ((laterBefore a i:ℝ)*laterDim a i)) * (laterSigma a widthJ i ^ 2 * a.M) := by
      unfold laterRatio
      field_simp
      <;> ring
    _ ≤ (12800*H^3*laterSigma a widthJ i /
        ((laterBefore a i:ℝ)*laterDim a i)) * (50*(laterBefore a i:ℝ)*laterDim a i) :=
      mul_le_mul_of_nonneg_left (laterSigma_ratio a i) (by positivity)
    _ = _ := by field_simp <;> ring

theorem powerJet_taylor (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
    Sweep.Regular (index a.u) a.M f → ∀ (i : Fin a.tail.length) (z : ℂ), ‖z‖ ≤ 40*R →
      ‖(∑ k, (fittedSource a f).num k i.succ z) - powerJet a f i z‖ ≤ 1/32 := by
  have hp : 0 < 40*R := by linarith only [hR]
  obtain ⟨m₁,H₁⟩ := laterSigma_small (show 0 < (1/8)/(40*R) by positivity)
  obtain ⟨m₂,H₂⟩ := laterSigma_small (show 0 < (1/32)/(640000*(40*R)^3) by positivity)
  refine ⟨m₁+m₂,?_⟩
  intro a am f _ reg i z hz
  have hs := ((lt_div_iff₀ hp).mp (H₁ a (by omega) i)).le
  rw [← oneJet_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => oneJet_bound a f i k hz hs).trans ?_)
  rw [← Finset.mul_sum]
  have sp := (laterSigma_step a i).1
  have rp : 0 ≤ laterRatio a i := by unfold laterRatio; positivity
  refine (mul_le_mul_of_nonneg_left (LaterAbel.first_scaled reg i)
    (by positivity : 0 ≤ 256*laterRatio a i*(laterSigma a widthJ i*(40*R))^3 /
      (laterDim a i:ℝ)^2)).trans ((later_taylor_total a i hp).trans ?_)
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity : 0 < 640000*(40*R)^3)).mp (H₂ a (by omega) i)).le

#print axioms single_power_jet
#print axioms oneJet_sum
#print axioms oneJet_bound
#print axioms powerJet_taylor

end OPAC038.Torus.Iterated.Fitted.Outside

