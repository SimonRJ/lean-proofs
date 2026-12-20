import SpinMeasure
import SpinLog

/-!
# Automatic measurability for the logarithmic criterion

All scalar factors of the contour quotient are Borel. Consequently
slice measurability and pointwise inequalities suffice even for a
nonmeasurably selected family of local logarithms.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

open PhaseSum Compact.Slice

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {B L t c : ℝ}
variable {p : Pieces a}

theorem gaussian_cont (a : Sample) : Continuous (gaussian a) := by
  have gcont {d : ℕ} : Continuous (densityGauss (p:=d)) := by
    unfold densityGauss
    fun_prop
  unfold gaussian
  apply continuous_finset_prod
  intro k _
  unfold g
  by_cases h : k = first a
  · simp only [if_pos h]
    exact gcont.comp ((section_cont _).comp (continuous_apply _))
  · simp only [if_neg h]
    exact gcont.comp (continuous_apply _)

theorem vand_cont (a : Sample) : Continuous (vand a) := by
  unfold vand
  apply continuous_finset_prod
  intro k _
  unfold v
  by_cases h : k = first a
  · simp only [if_pos h]
    exact (Compact.Powers.delta_cont.comp ((section_cont _).comp (continuous_apply _))).pow 2
  · simp only [if_neg h]
    exact (Compact.Powers.delta_cont.comp (continuous_apply _)).pow 2

theorem joint_cont (a : Sample) : Continuous (jointWeight a) := by
  rw [show jointWeight a = fun z => gaussian a z * vand a z from funext (joint_eq a)]
  exact (gaussian_cont a).mul (vand_cont a)

theorem argument_cont (a : Sample) (t : ℝ) (s : Fin (tail a) → ℝ) :
    Continuous (fun z : Coord a (first a) × (Fin (tail a) → ℝ) => argument a t s z.2 z.1) := by
  have b : Continuous (fun x : R (topDim a) => centred x 0) := by
    have e : (fun x : R (topDim a) => centred x 0) =
        turns ∘ (fun x : R (topDim a) => restorePair (0,x)) := by
      funext x k
      exact add_zero _
    rw [e]
    exact Mollify.turns_lip.continuous.comp (section_cont _)
  exact (b.comp ((stretch (fun _ => t)).continuous_of_finiteDimensional.comp continuous_fst)).prodMk
    (Mollify.turns_lip.continuous.comp ((stretch s).continuous_of_finiteDimensional.comp continuous_snd))

theorem active_measurable (D : Angles a) (L t : ℝ) : MeasurableSet {z | active D L t z} := by
  let e := coords a (byBlock a)
  have l : MeasurableSet {z : Product a | ∀ k, |(e z).2 k| < L} :=
    (measurable_snd.comp e.measurable) (later_measurable (fun _ => L))
  have m : MeasurableSet {z : Product a | (e z).1 ∈ traceRegion D t} :=
    (measurable_fst.comp e.measurable)
      ((stretch (fun _ => t)).continuous_of_finiteDimensional.measurable (top_measurable D))
  have v : MeasurableSet {z : Product a | vand a z ≠ 0} :=
    ((vand_cont a).measurable (measurableSet_singleton 0)).compl
  exact l.inter (m.inter v)

theorem quotient_eq (f : ℕ → ℕ) (D : Angles a) (t : ℝ) (s y : Fin (tail a) → ℝ)
    (x : Coord a (first a)) :
    quotient f D t s y x = pulled a f D t s y x 0 / (jointWeight a (sourceAt a x y) : ℂ) := by
  rw [split_zero,joint_eq,Complex.ofReal_mul,mul_comm (gaussian a _ : ℂ)]
  exact div_mul_div_comm _ _ _ _

theorem quotient_measurable (f : ℕ → ℕ) (D : Angles a) (t : ℝ) (s : Fin (tail a) → ℝ) :
    Measurable (fun z : Product a =>
      quotient f D t s (coords a (byBlock a) z).2 (coords a (byBlock a) z).1) := by
  simp only [quotient_eq,sourceAt,Prod.mk.eta,MeasurableEquiv.symm_apply_apply]
  exact ((density_measurable D (rank_eq a) a.ks a.n f).comp
    ((argument_cont a t s).measurable.comp (coords a (byBlock a)).measurable)).div
    (Complex.continuous_ofReal.comp (joint_cont a)).measurable

theorem error_measurable (f : ℕ → ℕ) (D : Angles a) (L t c : ℝ) (s : Fin (tail a) → ℝ)
    (hm : ∀ i, Measurable (p i)) : Measurable (relError f D L t c s p) :=
  (((quotient_measurable f D t s).div (measurable_const.mul
    (Complex.continuous_exp.measurable.comp (mean_measurable D L t hm)))).sub
    measurable_const).indicator (active_measurable D L t)

theorem of_lifts (hm : ∀ i, Measurable (p i))
    (hlocal : ∀ i x, ‖p i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) L i x)
    (hlift : ∀ z, active D L t z → HasLift (1 + diff f D L t c s p z) (budget a B L z)) :
    LogEstimate f D B L t c s p :=
  ⟨hm,error_measurable _ _ _ _ _ _ hm,hlocal,hlift⟩

#print axioms gaussian_cont
#print axioms vand_cont
#print axioms joint_cont
#print axioms argument_cont
#print axioms active_measurable
#print axioms quotient_eq
#print axioms quotient_measurable
#print axioms error_measurable
#print axioms of_lifts
end OPAC038.Torus.Iterated.Fitted.Spin
