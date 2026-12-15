import FittedPaid

/-! The angular payment on any two distinct blocks of the constructed
contour at its physical displacements. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Arc Comparison Chord Coupled
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def shiftAt : (j : Index a) → Fin (width a j) → ℂ :=
  let D := (p.safe.widths.geom U).D
  Fin.cons (α:=fun i : Fin (a.tail.length+1) => Fin (width a i) → ℂ)
    (fun k => D.top k (x (first a)))
    (fun i k => D.laterFn ((byBlock a).symm ⟨i,k⟩) (x i.succ k))

def exponentAt (j : Index a) (v : Fin (width a j)) : ℝ :=
  (fittedSource a f).depth j + 2*π*(p.shiftAt U x j v).im

theorem shiftAt_bound (j : Index a) (v : Fin (width a j)) :
    ‖p.shiftAt U x j v‖ ≤ turnsAt a f j / 4 := by
  have w := p.safe.widths
  change Fin (a.tail.length+1) at j
  induction j using Fin.cases with
  | zero =>
    let X := x (first a)
    let D := (p.safe.widths.geom U).D
    change ‖D.top v X‖ ≤ topTurns a f / 4
    change ‖Clipped.gate D.b X • D.topFn v (X v - Clipped.pivot D.b X)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Clipped.gate_unit _ _).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Clipped.gate_unit _ _).2).trans ?_
    exact Cutoff.bound w.ht (U.u (first a)) ((norm_le_pi_norm U.u _).trans U.bound)
      (X v - Clipped.pivot D.b X)
  | succ i =>
    rw [shiftAt,Fin.cons_succ,turnsAt_later]
    change ‖Cutoff.field (laterTurns a widthJ ((byBlock a) ((byBlock a).symm ⟨i,v⟩)).1)
      (U.u ((byBlock a) ((byBlock a).symm ⟨i,v⟩)).1.succ) (x i.succ v)‖ ≤ _
    rw [Equiv.apply_symm_apply]
    exact Cutoff.bound (w.later i).2.1 _ ((norm_le_pi_norm U.u _).trans U.bound) _

theorem exponent_bound (j : Index a) (v : Fin (width a j)) :
    |p.exponentAt U x j v - (fittedSource a f).depth j| ≤ (fittedSource a f).width j / 4 := by
  rw [exponentAt,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (p.shiftAt_bound U x j v)) (by positivity : (0:ℝ) ≤ 2*π)).trans_eq ?_
  exact (mul_div_assoc _ _ _).symm

theorem pay_actual (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (i : Fin a.tail.length) (j : Index a) (hj : j < i.succ)
    (v : Fin (width a i.succ)) (u : Fin (width a j)) (z : Arc.C) :
    let g := p.safe.widths.geom U
    let r := p.exponentAt U x i.succ v
    let e := p.exponentAt U x j u
    weylLog z (exp (-(r-e))) + surplus z (laterDepth a i) a.M (laterBefore a i) ≤
      Sweep.deficit z (exp (-(r+e))) f (nodeSums f U (g.savedEntry x)) (standard a.M) := by
  have hv := p.exponent_bound U x i.succ v
  rw [depth_later] at hv
  exact p.paid_pair reg bd U x i j hj z _ _ hv (p.exponent_bound U x j u)

end PreparedColumn

/-- No denominator bound, band condition or radial hypotheses remain.
    The estimate is uniform over all allowed centred analytic fields. -/
theorem uniform_pair_payment (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
    ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
    ∃ p : PreparedColumn a f R, ∀ (U : Fields a R) (x : Circles a)
      (i : Fin a.tail.length) (j : Index a), j < i.succ →
      ∀ (v : Fin (width a i.succ)) (u : Fin (width a j)) (z : Arc.C),
        let g := p.safe.widths.geom U
        let r := p.exponentAt U x i.succ v
        let e := p.exponentAt U x j u
        weylLog z (exp (-(r-e))) + surplus z (laterDepth a i) a.M (laterBefore a i) ≤
          Sweep.deficit z (exp (-(r+e))) f (nodeSums f U (g.savedEntry x)) (standard a.M) := by
  obtain ⟨m,H⟩ := prepared_uniform R hR
  refine ⟨m,?_⟩
  intro b hm bd y hy reg
  have d := H b hm bd y hy reg
  exact ⟨d,fun W z => d.pay_actual W z reg bd⟩

#print axioms PreparedColumn.shiftAt_bound
#print axioms PreparedColumn.exponent_bound
#print axioms PreparedColumn.pay_actual
#print axioms uniform_pair_payment
end OPAC038.Torus.Iterated.Fitted.Outside

