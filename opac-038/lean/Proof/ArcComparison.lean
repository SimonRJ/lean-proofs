import ArcTests

/-!
# A sharp lower bound for the integrated angular loss

Passing the finite array controls a continuum of radii and phases. The
singleton is removed before estimating. The change in interblock radius
is allowed explicitly.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Comparison
open Arc Chord

theorem abel {K : ℕ} (a b w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (step : ∀ i, w (i+1) ≤ w i)
    (h : ∀ j ≤ K, ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, b i) :
    ∑ i ∈ range K, w i * a i ≤ ∑ i ∈ range K, w i * b i := by
  have e := sum_range_by_parts w a K
  have f := sum_range_by_parts w b K
  simp only [smul_eq_mul] at e f
  rw [e,f]
  apply sub_le_sub (mul_le_mul_of_nonneg_left (h K le_rfl) (hw _))
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonpos_left (h (i+1) (by have := mem_range.mp hi;omega))
  exact sub_nonpos.mpr (step i)

def harmonic (q : ℝ) (i : ℕ) := q^(i+1)/((i:ℝ)+1)
def removed (f : ℕ → ℕ) (k : ℕ) := if k=1 then 0 else f k
def chargeSum (z : C) (q : ℝ) (f : ℕ → ℕ) (K : ℕ) :=
  ∑ i ∈ range K, (removed f (i+1):ℝ)*q^(i+1)*Kernel.dist2 z (i+1)

variable {H L N K : ℕ} {f : ℕ → ℕ} {q : ℝ}

theorem convert (h : 0 < L) (z : C) (i : ℕ) :
    (L:ℝ) * (harmonic q i * (Kernel.dist2 z (i+1)*loadAt L f i)) =
      (removed f (i+1):ℝ)*q^(i+1)*Kernel.dist2 z (i+1) := by
  by_cases b : i = 0
  · simp [removed,loadAt,b]
  simp only [removed,loadAt,Nat.succ_inj,if_neg b,signal,number,harmonic]
  field_simp
  ring

theorem dominate (z : C) (hL : 0 < L) (hm : 100000 ≤ H) (le : H ≤ K)
    (hn : K ≤ N) (near : 1000*K ≤ L) (pos : 0 ≤ q) (lt : q < 1)
    (cost : 8000000*budget (TestId N) ≤ (H:ℝ))
    (tests : passes L (vector N) f) :
    99/100 * (Kernel.poly z q K - Kernel.poly z q H) * L ≤ chargeSum z q f K := by
  let a := fun i => if i < H then 0 else 99/100 * Kernel.dist2 z (i+1)
  let b := fun i => Kernel.dist2 z (i+1) * loadAt L f i
  have hb (i : ℕ) : 0 ≤ b i := by
    apply mul_nonneg (Kernel.nonneg _ _)
    unfold loadAt signal number
    split <;> positivity
  have step (i : ℕ) : harmonic q (i+1) ≤ harmonic q i := by
    unfold harmonic
    refine (div_le_div_of_nonneg_right (pow_le_pow_of_le_one pos lt.le
      (show i+1 ≤ i+1+1 by omega)) (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith
  have cmp : ∀ j ≤ K, ∑ i ∈ range j, a i ≤ ∑ i ∈ range j,b i := by
    intro j hj
    by_cases sm : j < H
    · rw [Finset.sum_eq_zero (f:=a) (by
        intro i hi;exact if_pos ((mem_range.mp hi).trans sm))]
      exact sum_nonneg fun i _ => hb i
    have s := block_lower z hL (by omega : 100000 ≤ j) (by omega : j ≤ N)
      (by omega) (cost.trans (by exact_mod_cast (show H ≤ j by omega))) tests
    apply le_trans _ s
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    unfold a
    split
    · exact mul_nonneg (by norm_num) (Kernel.nonneg _ _)
    · exact le_rfl
  have m := abel a b (harmonic q) (fun i => by unfold harmonic;positivity) step cmp
  have v : ∑ i ∈ range K, harmonic q i * a i =
      99/100*(Kernel.poly z q K - Kernel.poly z q H) := by
    rw [← sum_range_add_sum_Ico _ le,Kernel.poly,← sum_range_add_sum_Ico
      (fun i => q^(i+1)/((i:ℝ)+1)*Kernel.dist2 z (i+1)) le, Kernel.poly,
      add_sub_cancel_left,sum_eq_zero (s:=range H) (by
        intro i hi; simp only [a,if_pos (mem_range.mp hi),mul_zero]),zero_add,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show a i = 99/100*Kernel.dist2 z (i+1) from if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    unfold harmonic
    ring
  rw [v] at m
  rw [mul_comm _ (L:ℝ)]
  refine (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) L)).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => (convert (q:=q) (f:=f) hL z i).le

def window (H K : ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ q < 1 ∧ 6400 ≤ (K:ℝ)*(1-q) ∧ (1+16*(H:ℝ)^2)^400 ≤ q/(1-q)^2

theorem gain_nonneg (z : C) (h : 0 ≤ q) : 0 ≤ Kernel.gain z q :=
  log_nonneg (le_add_of_nonneg_right (mul_nonneg (by positivity) (Kernel.nonneg z 1)))

theorem sharp (z : C) (hL : 0 < L) (hm : 100000 ≤ H) (le : H ≤ K)
    (hn : K ≤ N) (near : 1000*K ≤ L) (h : window H K q)
    (cost : 8000000*budget (TestId N) ≤ (H:ℝ))
    (tests : passes L (vector N) f) :
    98/100 * Kernel.gain z q * L ≤ chargeSum z q f K := by
  obtain ⟨pos,lt,cut,far⟩ := h
  apply le_trans _ (dominate z hL hm le hn near pos lt cost tests)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [Kernel.keep z pos lt cut,Kernel.discard z pos lt (by omega : 0<H) far,
    gain_nonneg z pos]

def weylLog (z : C) (q : ℝ) := log (‖1-(q:ℂ)*z.val‖/(1-q))

theorem weyl_eq (z : C) (pos : 0 ≤ q) (lt : q < 1) :
    2 * weylLog z q = Kernel.gain z q := by
  have u := Kernel.den_pos z pos lt
  have c : ‖1-(q:ℂ)*z.val‖^2 = Kernel.den z q := by
    rw [← Complex.normSq_eq_norm_sq,Kernel.complex_den]
  have v : ‖1-(q:ℂ)*z.val‖ ≠ 0 := fun h => by rw [h] at c; nlinarith
  rw [weylLog,log_div v (sub_pos.mpr lt).ne',Kernel.gain_eq z pos lt,← c,log_pow]
  norm_num
  ring

/-- Transferring the angular factor from the deficit radius to the
    interblock radius. The comparison is relative even at z = 1. -/
theorem change_radius (z : C) {p : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 100*(p/(1-p)^2) ≤ 101*(q/(1-q)^2)) :
    100*Kernel.gain z p ≤ 101*Kernel.gain z q := by
  let a := q/(1-q)^2 * Kernel.dist2 z 1
  let b := p/(1-p)^2 * Kernel.dist2 z 1
  have ha : 0 ≤ a := mul_nonneg (by positivity) (Kernel.nonneg _ _)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (Kernel.nonneg _ _)
  have u : 100*b ≤ 101*a := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_right h (Kernel.nonneg z 1)]
  have la : a ≤ (1+a)*log (1+a) := by
    have e := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(1+a)⁻¹)
    rw [log_inv] at e
    have t := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+a)
    rw [mul_sub,mul_inv_cancel₀ (by positivity)] at t
    linarith
  have g := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(1+b)/(1+a))
  rw [log_div (by positivity) (by positivity)] at g
  have t := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 1+a)
  rw [mul_sub (1+a) ((1+b)/(1+a)) 1,mul_div_cancel₀ _ (by positivity)] at t
  change 100*log (1+b) ≤ 101*log (1+a)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<1+a)
  linarith only [t,la,u]
end Comparison

end OPAC038.Tilt
