import FittedQuantifiers

/-!
# Exact single-block slices for a masked functional

The functional is evaluated with the empirical list on a subset of blocks,
and the reference law elsewhere. Inactive coordinates are cleared before
evaluation. The estimates below start from separate rectangular and
single-block bounds and individual derivatives of the top displacement.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
open PhaseSum Compact.Slice Tilt.Growth

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {C L t : ℝ} {f : ℕ → ℕ}

namespace Empirical

abbrev Block (a : Sample) := Fin (blocks a)
abbrev Functional (a : Sample) := Finset (Block a) → Product a → ℂ

def masked (H : Functional a) (z : Product a) (I : Finset (Block a)) : ℂ :=
  H I (fun i => if i ∈ I then z i else 0)

def single (i : Block a) (x : Coord a i) : Product a :=
  Function.update 0 i x

def domain (a : Sample) (L : ℝ) : Set (Product a) :=
  {z | ∀ i, z i ∈ cube (dim a i) L}

theorem single_neg (i : Block a) (x : Coord a i) : single i (-x) = -single i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [single]
  · simp [single, Function.update_of_ne h]

theorem single_cont (i : Block a) : Continuous (single i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simpa [single] using (continuous_id : Continuous (id : Coord a i → Coord a i))
  · simp only [single, Function.update_of_ne h]
    exact continuous_const

theorem single_maps (hl : 0 ≤ L) (i : Block a) :
    Set.MapsTo (single i) (cube (dim a i) L) (domain a L) := by
  intro x hx j
  by_cases h : j = i
  · subst j
    simpa [single] using hx
  · rw [single, Function.update_of_ne h]
    exact cube_iff.mpr (fun k => by simpa using hl)

theorem at_single (H : Functional a) (z : Product a) (i : Block a) :
    masked H z {i} = H {i} (single i (z i)) := by
  unfold masked
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [single]
  · simp [single, Function.update_of_ne h,h]

theorem at_empty (H : Functional a) (z : Product a) : masked H z ∅ = H ∅ 0 := by
  simp [masked]
  rfl

theorem at_full (H : Functional a) (z : Product a) : masked H z univ = H univ z := by
  simp [masked]

theorem numerical (hc : 0 < C) (sm : Small a (chargeConstant C)) :
    C * step a.M ^ 2 ≤ 1/2 := by
  have h := sm.local_bound
  have p := (step_small (Tilt.Saddle.initial a.h) a.S.toSampling).1
  unfold u err chargeConstant at h
  linarith only [h,mul_pos hc p,mul_pos hc (sq_pos_of_pos p)]

def jac {n : ℕ} (d : Fin n → ℂ) : ℂ :=
  (∑ i, (1+d i)⁻¹) / (n:ℂ)

theorem reciprocal {x : ℂ} (hx : ‖x‖ ≤ 1/2) :
    ‖(1+x)⁻¹ - 1‖ ≤ 2*‖x‖ := by
  have ht : (1:ℝ)/2 ≤ ‖1+x‖ := by
    have h := norm_sub_le ((1:ℂ)+x) x
    rw [show 1 + x - x = 1 by ring, norm_one] at h
    linarith
  have hp : 0 < ‖1+x‖ := by linarith
  have hn : (1:ℂ)+x ≠ 0 := norm_pos_iff.mp hp
  rw [show (1+x)⁻¹ - 1 = -x/(1+x) by field_simp, norm_div, norm_neg]
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left ht (norm_nonneg x)]

theorem jac_bound {n : ℕ} (hn : 0 < n) (d : Fin n → ℂ) {r : ℝ}
    (hr : r ≤ 1/2) (hd : ∀ i, ‖d i‖ ≤ r/2) :
    ‖jac d - 1‖ ≤ r := by
  have h (i : Fin n) : ‖(1+d i)⁻¹ - 1‖ ≤ r :=
    (reciprocal (show ‖d i‖ ≤ 1/2 by linarith only [hr,hd i])).trans (by linarith only [hd i])
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : jac d - 1 = (∑ i, ((1+d i)⁻¹ - 1)) / (n:ℂ) := by
    unfold jac
    rw [sum_sub_distrib,sub_div]
    simp [hn']
  rw [e, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hp).mpr
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm]))

end Empirical

open Empirical

/-- The raw logarithmic functional and derivative inputs at a single sample.
    There are no independent slice functions or mixed error witnesses. -/
structure EmpiricalJet (f : ℕ → ℕ) (D : Angles a) (C L t : ℝ) (s : Fin (tail a) → ℝ) where
  H : Functional a
  pref : ℝ
  positive : 0 < pref
  width : 0 ≤ L
  cont : ∀ i, i ≠ first a → ContinuousOn (H {i}) (domain a L)
  reflect : ∀ I z, H I (-z) = conj (H I z)
  top : ∀ z, active D L t z →
    ‖H {first a} (single (first a) (z (first a))) - H ∅ 0‖ ≤
      C * step a.M ^ 2 * Ysq a L (first a) (z (first a))
  later : ∀ i, i ≠ first a → ∀ x ∈ cube (dim a i) L,
    ‖H {i} (single i x) - H ∅ 0‖ ≤ C * step a.M * Ysq a L i x
  K : ℝ
  nn : 0 ≤ K
  rate : ((blocks a : ℝ)-1) * K/2 ≤ C * step a.M ^ 2
  pair : ∀ z, active D L t z → ∀ (i j : Block a) (I : Finset (Block a)),
    i ≠ j → i ∉ I → j ∉ I →
      ‖Rectangle.inc (masked H z) i (insert j I) - Rectangle.inc (masked H z) i I‖ ≤
        K * (Real.sqrt (Ysq a L i (z i)) * Real.sqrt (Ysq a L j (z j)))
  formula : ∀ z, active D L t z → ∃ d : Fin (topDim a+1) → ℂ,
    (∀ i, ‖d i‖ ≤ C * step a.M ^ 2 / 2) ∧
    quotient f D t s (coords a (byBlock a) z).2 (coords a (byBlock a) z).1 =
      (pref : ℂ) * Complex.exp (H univ z) * Empirical.jac d

namespace EmpiricalJet

variable (j : EmpiricalJet f D C L t s)

/-- The real scalar at the reference probability lists. -/
def scalar : ℝ := j.pref * Real.exp (j.H ∅ 0).re

def pieces : Pieces a := fun i x => j.H {i} (single i x) - j.H ∅ 0

def remainder (z : Product a) := j.H univ z - j.H ∅ 0 - ∑ i, j.pieces i (z i)

theorem scalar_pos : 0 < j.scalar := mul_pos j.positive (Real.exp_pos _)

theorem real_reference : conj (j.H ∅ 0) = j.H ∅ 0 := by
  rw [← j.reflect ∅ 0,neg_zero]

theorem scalar_formula : (j.scalar : ℂ) = (j.pref : ℂ) * Complex.exp (j.H ∅ 0) := by
  rw [scalar,Complex.ofReal_mul,Complex.ofReal_exp,Complex.conj_eq_iff_re.mp j.real_reference]

theorem mixed (z : Product a) (hz : active D L t z) :
    ‖j.remainder z‖ ≤ C * step a.M ^ 2 * ∑ i, Ysq a L i (z i) := by
  have h := Rectangle.residual (masked j.H z) (fun i => Real.sqrt (Ysq a L i (z i)))
    j.K j.nn (j.pair z hz) univ
  simp only [at_full,at_empty,at_single,Finset.card_univ,Fintype.card_fin,
    Real.sq_sqrt (Ysq_nonneg a L _ _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right j.rate
    (sum_nonneg (fun i _ => Ysq_nonneg a L i (z i))))

theorem pieces_cont (i : Block a) (hi : i ≠ first a) :
    ContinuousOn (j.pieces i) (cube (dim a i) L) :=
  ((j.cont i hi).comp (single_cont i).continuousOn (single_maps j.width i)).sub continuousOn_const

theorem pieces_reflect (i : Block a) (x : Coord a i) :
    j.pieces i (-x) = conj (j.pieces i x) := by
  rw [pieces,pieces,single_neg,j.reflect,map_sub,j.real_reference]

theorem slices (hc : 0 < C) (sm : Small a (chargeConstant C)) :
    Slices f D C L t j.scalar s j.pieces := by
  have small := numerical hc sm
  refine ⟨hc,j.scalar_pos,small,j.pieces_cont,fun i _ x _ => j.pieces_reflect i x,j.later,?_⟩
  intro z hz
  obtain ⟨d,hd,hq⟩ := j.formula z hz
  refine ⟨j.pieces (first a) (z (first a)),j.remainder z, Empirical.jac d-1,
    ?_, j.top z hz, j.mixed z hz, Empirical.jac_bound (Nat.succ_pos _) _ small hd⟩
  have terms : laterSum j.pieces z + j.pieces (first a) (z (first a)) + j.remainder z =
      j.H univ z - j.H ∅ 0 := by
    unfold laterSum remainder
    rw [Finset.sum_erase_add _ _ (mem_univ (first a))]
    ring
  rw [hq,terms,j.scalar_formula, add_sub_cancel, mul_assoc (j.pref : ℂ) (Complex.exp (j.H ∅ 0)),
    ← Complex.exp_add,add_sub_cancel]

#print axioms Empirical.jac_bound
#print axioms Empirical.numerical
#print axioms scalar_formula
#print axioms mixed
#print axioms slices
end EmpiricalJet
end OPAC038.Torus.Iterated.Fitted.Spin

