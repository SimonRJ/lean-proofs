import QuantLogPairing

/-! Exact finite-mask second variation. The linear part subtracted here
is the same first variation at the all-reference mask for every block. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Outside.FittedReference

variable {a : Sample} {κ : Type} [Fintype κ] {R r : ℝ}

def traceAt (R : ℝ) (S : κ → ℂ) (F : Block a → κ → ℂ → ℂ)
    (I : Finset (Block a)) (z : Product a) (p : κ) :=
  S p + ∑ i ∈ I, drift R i (z i) (F i p)

def remainder (S T : ℂ) := Complex.log T - Complex.log S - (T-S)/S

def powers (R : ℝ) (w S : κ → ℂ) (F : Block a → κ → ℂ → ℂ) : Functional a :=
  fun I z => ∑ p, w p * remainder (S p) (traceAt R S F I z p)

def diagKernel (R : ℝ) (w S : κ → ℂ) (F : Block a → κ → ℂ → ℂ)
    (i : Block a) (x : Coord a i) :=
  separated (fun p => w p * diagCoeff (S p) (drift R i x (F i p))) (F i) (F i)

def mixedKernel (R : ℝ) (w S : κ → ℂ) (F : Block a → κ → ℂ → ℂ)
    (I : Finset (Block a)) (z : Product a) (i j : Block a) :=
  separated (fun p => w p * mixedCoeff (traceAt R S F I z p)
    (drift R i (z i) (F i p)) (drift R j (z j) (F j p))) (F i) (F j)

variable {w S : κ → ℂ} {F : Block a → κ → ℂ → ℂ}
    {I : Finset (Block a)} {i j : Block a}

theorem masked_powers (z : Product a) (I : Finset (Block a)) :
    masked (powers R w S F) z I = powers R w S F I z := by
  unfold masked powers
  apply sum_congr rfl
  intro p _
  congr 2
  unfold traceAt
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [if_pos hi]

omit [Fintype κ] in
theorem trace_insert (hi : i ∉ I) (z : Product a) (p : κ) :
    traceAt R S F (insert i I) z p = traceAt R S F I z p + drift R i (z i) (F i p) := by
  unfold traceAt
  rw [sum_insert hi]
  ring

omit [Fintype κ] in
theorem trace_single (i : Block a) (x : Coord a i) (p : κ) :
    traceAt R S F {i} (single i x) p = S p + drift R i x (F i p) := by
  simp [traceAt,single]

def Safe (R r : ℝ) (S : κ → ℂ) (F : Block a → κ → ℂ → ℂ) : Prop :=
  ∀ I z p, r ≤ (traceAt R S F I z p).re

omit [Fintype κ] in
theorem Safe.base (h : Safe R r S F) (p : κ) : r ≤ (S p).re := by
  simpa only [traceAt,sum_empty,add_zero] using h ∅ 0 p

omit [Fintype κ] in
theorem Safe.one (h : Safe R r S F) (i : Block a) (x : Coord a i) (p : κ) :
    r ≤ (S p + drift R i x (F i p)).re := by
  simpa only [trace_single] using h {i} (single i x) p

theorem diag_pairing (hR : 1 ≤ R) (hr : 0 < r) (h : Safe R r S F)
    (hf : ∀ i p, ContinuousOn (F i p) (closedBall 0 R))
    (w : κ → ℂ) (i : Block a) (x : Coord a i) :
    powers R w S F {i} (single i x) - powers R w S F ∅ 0 =
      pairing R (diagKernel R w S F i x) i i x x := by
  rw [diagKernel,pairing_separated hR _ _ _ _ _ _ _ (hf i) (hf i)]
  unfold powers
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [trace_single]
  have e : traceAt R S F ∅ 0 p = S p := by simp [traceAt]
  rw [e,remainder,remainder,add_sub_cancel_left,sub_self,sub_self,zero_div,sub_self,mul_zero,sub_zero,
    log_diag hr (h.base p) (h.one i x p)]
  ring

theorem remainder_rectangle {A D E : ℂ} (S : ℂ) (hr : 0 < r)
    (a : r ≤ A.re) (b : r ≤ (A+D).re) (c : r ≤ (A+E).re) (d : r ≤ (A+E+D).re) :
    (remainder S (A+E+D) - remainder S (A+E)) -
      (remainder S (A+D) - remainder S A) = mixedCoeff A D E * D * E := by
  rw [← log_mixed hr a b c d]
  unfold remainder
  ring

theorem mixed_pairing (hR : 1 ≤ R) (hr : 0 < r) (h : Safe R r S F)
    (hf : ∀ i p, ContinuousOn (F i p) (closedBall 0 R))
    (w : κ → ℂ) (z : Product a) (hne : i ≠ j) (hi : i ∉ I) (hj : j ∉ I) :
    Rectangle.inc (masked (powers R w S F) z) i (insert j I) -
        Rectangle.inc (masked (powers R w S F) z) i I =
      pairing R (mixedKernel R w S F I z i j) i j (z i) (z j) := by
  have hij : i ∉ insert j I := by simp [hne,hi]
  rw [mixedKernel,pairing_separated hR _ _ _ _ _ _ _ (hf i) (hf j)]
  simp only [Rectangle.inc,masked_powers,powers,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have b := h (insert i I) z p
  have c := h (insert j I) z p
  have d := h (insert i (insert j I)) z p
  rw [trace_insert hi] at b
  rw [trace_insert hj] at c
  rw [trace_insert hij,trace_insert hj] at d
  rw [trace_insert hij,trace_insert hj,trace_insert hi,←mul_sub,←mul_sub,←mul_sub,
    remainder_rectangle _ hr (h I z p) b c d]
  ring

#print axioms diag_pairing
#print axioms mixed_pairing
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
