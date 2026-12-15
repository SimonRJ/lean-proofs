import AllLocalChord

/-! In the low-frequency product the local reserve pays the rescaled
logarithmic chord loss and still leaves half of the original exponent. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Coupled Reduction WindowLaw Tilt.Layout Tilt.Damping Torus Tilt.Pairs
variable {γ D : ℝ} {e : ℕ → List ℕ}

def chordLoss (n : ℕ) (t : List ℕ) (i : Fin (B n :: t).length) (z : Tilt.Arc.C) :=
  let r := before n t i
  let b := dim n t i
  16*(b:ℝ)/r * log (max 1 (‖z.val-1‖ / tau n (t.length+1) (i.val+1) r b / 10^18))

private theorem clipped {a b x W : ℝ} (pa : 0 < a) (pb : 0 < b) (hw : 0 ≤ W)
    (bound : x ≤ 10^18 * exp (a/(16*b)*W)) :
    16*b/a * log (max 1 (x / 10^18)) ≤ W := by
  have c : max 1 (x / 10^18) ≤ exp (a/(16*b)*W) := by
    apply max_le (one_le_exp_iff.mpr (by positivity))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10^18),mul_comm]
    exact bound
  have v := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) c
  rw [Real.log_exp] at v
  refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 16*b/a)).trans_eq ?_
  field_simp
  ring

theorem paid_chords (hg : 0 < γ) (hu : γ < 1) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
    ∀ row f, ∀ i : Fin (B n :: t).length, ∀ z : Tilt.Arc.C,
      chordLoss n t i z ≤ localReserve γ (source n t row f) i z := by
  filter_upwards [local_chord hg hu,ready hg hu] with n H h
  intro t p row f i z
  have a := (valid h p i).1
  have rp : 0 < (before n t i:ℝ) := by exact_mod_cast a.R_pos
  have bp : 0 < (dim n t i:ℝ) := by exact_mod_cast a.pos
  refine clipped rp bp ?_ (H t p row f i z)
  let d := (source n t row f).depth i.succ
  have ep : 0 < tolerance γ := by unfold tolerance;linarith only [hu]
  have up : 0 ≤ Tilt.Sweep.U z d := by unfold Tilt.Sweep.U;positivity
  have vp : 0 ≤ V z d := by
    unfold V
    apply Real.log_nonneg
    exact le_add_of_nonneg_right (by positivity)
  have room := sub_nonneg.mpr (prefix_room h p i)
  unfold localReserve
  rw [prev]
  exact div_nonneg (add_nonneg (mul_nonneg ep.le vp)
    (mul_nonneg (div_nonneg room (by positivity)) up)) (by norm_num)

theorem exterior_low (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    (∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      e n = Fit.shape (N n) (B n) x y (expand (rest n t))) ∧
    ∀ f, Profile n f → rejected n f = false →
    ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
    (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
    ∀ u v : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
    let s := source n t (e n) f
    let A := deformed n t (e n) f laws u
    let r := rank (e n)
    ∀ (ρ : Radii) (X : T r) (P : Finset (Edge r)) (i : Edge r → Fin (B n :: t).length),
    (∀ p ∈ P, assigned s v ρ X (i p) p) →
    low ρ X f A (lowEnd n) * (∏ p ∈ P, factor ρ X p)^2 *
      exp (∑ p ∈ P, chordLoss n t (i p) (angle ρ X p)) ≤
      exp (Tilt.Pairs.base ρ X f A (lowEnd n) -
        (∑ p ∈ (both P)ᶜ, Tilt.Pairs.total ρ X f A (lowEnd n) p) -
        ∑ p ∈ P, localReserve γ s (i p) (angle ρ X p)) := by
  filter_upwards [local_product hg hu spec hd,paid_chords hg hu] with n prod cost
  obtain ⟨t,p,shape,tot⟩ := prod
  refine ⟨t,p,shape,?_⟩
  intro f hf ok laws _ supp u v bu bv s A r ρ X P i edges
  have h := tot f hf ok laws supp u v bu bv ρ X P i edges
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have pay := Finset.sum_le_sum (s:=P)
    (fun q _ => cost t p (e n) f (i q) (angle ρ X q))
  dsimp only [s,A]
  linarith only [pay]

#print axioms paid_chords
#print axioms exterior_low
end OPAC038.AllScale
