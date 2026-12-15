import FittedEstimates
import WeightedBill

/-!
# Exterior comparison with a specified pivot

Different minimisers of the same capped sum need not give the same
number of points above a threshold. Use the high-frequency estimate
for the count certified by the chosen pivot. The later-block plan can
use any subset of that distant count. No choice of minimiser occurs
inside the comparison.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated
open Tilt Tilt.Sweep Tilt.Growth Shift WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace Bands

variable {a : Sample} {H : ℝ} {m : ℕ} {ρ : Radii} {x : T (Rank a)}
    {p : Frame a.M H m} {q : Change a ρ x} {f : ℕ → ℕ}

section Pivot
open Clipped
variable {M N : ℕ}

/-- The chart's energy with cap 1/M turns is exactly the high-band score.
Only the cap matters for the choice of centre. -/
theorem score_eq (X : Fin N → ℝ) (j : Fin N) :
    Stage.Pivot.energy (2*π/M) 1 (turns X) j = pivotScore M X j := by
  apply sum_congr rfl
  intro i _
  have c (u : ℝ) : 2*π*u/(2*π/M) = M*u := by
    rw [div_div_eq_mul_div]
    field_simp
    ring
  unfold Stage.Pivot.cost cappedSquare pivotOffsets
  rw [abs_rel,AddCircle.coe_sub,← dist_eq_norm,c,inv_one,min_comm]
  rfl

/-- The measurable first minimiser satisfies the high-band condition
even in a tie. No uniqueness of the minimum value is required. -/
theorem chart_pivot (hi : 0 < N) (X : Fin N → ℝ) :
    ∃ j, PivotMinimum M X j ∧
      Stage.Pivot.wide hi (2*π/M) 1 (turns X) = turns X j := by
  refine ⟨Stage.Pivot.index hi (Stage.Pivot.energy (2*π/M) 1) (turns X),?_,rfl⟩
  intro k
  rw [← score_eq,← score_eq]
  exact (Stage.Pivot.index_spec hi _ _).1 k

theorem chart_far (p : Frame M H m) (hi : 0 < Saddle.startBlock M)
    (wide : Outlier.radius M H/16 < rad (turns p.X))
    (empty : p.I = ∅) (t : p.t = 0) (b : p.b = 0) :
    FarCase p (farSet M (fun i =>
      rel (turns p.X i - Stage.Pivot.wide hi (2*π/M) 1 (turns p.X))) ∅).card := by
  obtain ⟨j,hj,e⟩ := chart_pivot (M:=M) hi p.X
  refine .inr ⟨j,hj,wide,empty,t,b,?_⟩
  have eq : (fun i =>
      rel (turns p.X i - Stage.Pivot.wide hi (2*π/M) 1 (turns p.X))) =
      pivotOffsets p.X j := by
    funext i
    simp only [e,pivotOffsets,turns,AddCircle.coe_sub]
  rw [eq]
end Pivot

structure PivotSaving {a : Sample} {H : ℝ} {m : ℕ} {ρ : Radii} {x : T (Rank a)}
    (p : Frame a.M H m) (q : Change a ρ x) where
  b : ℕ
  witness : FarCase p b
  L : ℕ
  n : ℕ → ℕ
  bad : Later.Labels
  severe : Later.Labels
  far : Finset ℕ
  D : ℝ
  B : ℝ
  far_le : far.card ≤ b
  plan : Later.Plan a.M (Saddle.startBlock a.M) L n bad severe far D B ρ x
    q.P q.scaleExp q.earlier

namespace PivotSaving
variable (g : PivotSaving p q)

def credit : ℝ :=
  (g.D^2/4 * Later.budget g.n g.bad g.L +
    g.B * ((g.far.card : ℝ) + Later.count g.severe g.L)) / (2*10^16)

def residualBill (f : ℕ → ℕ) : ℝ :=
  highBill (a:=a) p +
    Pairs.remainder ρ q.σ x q.y f (standard a.M) q.labels q.P / 2 -
    q.gain / 2 - g.credit

theorem credit_le : g.credit ≤ q.gain / 2 +
    (g.b : ℝ)*a.M/(274877906944*Saddle.startBlock a.M) := by
  have hn : 0 < (Saddle.startBlock a.M : ℝ) := by exact_mod_cast g.plan.hN
  have hj : (g.far.card : ℝ) ≤ g.b := by exact_mod_cast g.far_le
  have e : ((a.M:ℝ)/8/Saddle.startBlock a.M*g.far.card) / (2*10^16) ≤
      (g.b:ℝ)*a.M/(274877906944*Saddle.startBlock a.M) := by
    have e₁ := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) a.M)
    have e₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.M) (Nat.cast_nonneg (α:=ℝ) g.b)
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right e₁ hn.le,mul_nonneg e₂ hn.le]
  have h := Later.weighted g.plan
  unfold Later.net at h
  unfold credit Change.gain
  linarith only [h,e]

/-- The remaining bound uses the reference trace products. It works
also when a touched Weyl factor is zero. -/
theorem paid (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ) :
    ‖weight ρ a.n f a.row a.ks x * z‖ ≤ exp (g.residualBill f) * refMass p q f z := by
  have hr : 0 ≤ rest p q z := by
    have nn := touched_nonneg a.M p.X p.s p.a p.I
    have hi := (q.paid reg).1
    unfold rest touchedPart outsidePart
    positivity
  have nn : 0 ≤ refMass p q f z :=
    mul_nonneg (mul_nonneg hr trace_nonneg) (p.ref_nn _ _ _)
  refine (paid_with p q hf reg (high_given a p hf reg large size g.witness) split z).trans ?_
  apply mul_le_mul_of_nonneg_right _ nn
  apply Real.exp_le_exp.mpr
  unfold Change.bill residualBill
  linarith only [g.credit_le]

/-- Any nonnegative volume factor and any real exponent can be used.
The reference majorant does not need to be strictly positive. -/
theorem scaled (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ)
    {κ w V : ℝ} (hκ : 0 ≤ κ)
    (remaining : κ * (exp (g.residualBill f + w) * refMass p q f z) ≤ V) :
    κ * ‖weight ρ a.n f a.row a.ks x * z‖ ≤ exp (-w) * V := by
  refine (mul_le_mul_of_nonneg_left (g.paid hf reg large size split z) hκ).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left remaining (exp_pos _).le)
  rw [mul_left_comm (exp (-w)) κ,← mul_assoc (exp (-w)),← exp_add,
    show -w+(g.residualBill f+w) = g.residualBill f by ring]

end PivotSaving
end Bands

namespace Fitted.Outside
variable {a : Sample} {f : ℕ → ℕ} {D : Angles a} {z : Space a}
    {J : Deleted a} {κ V : ℝ}

/-- A sufficient residual condition at a point of the actual chart.
The density, its Jacobian and the angular arguments are those of D.
Here κ is the volume multiplier and V can be the product majorant in Loss. -/
def PivotResidual (a : Sample) (f : ℕ → ℕ) (D : Angles a) (z : Space a)
    (J : Deleted a) (κ V : ℝ) : Prop :=
  let C := chart a D (rank_eq a)
  ∃ H : ℝ, 10^10 ≤ H ∧ H ≤ Saddle.T a.M ∧
    ∃ (p : Frame a.M H (tail a)) (q : Bands.Change a (C.radius z) (C.angle z)),
      Split (C.radius z) (C.angle z) p.X p.s p.a p.A ∧
      ∃ g : Bands.PivotSaving (a:=a) p q,
        κ * (exp (g.residualBill f + 11/2 * Iterated.price (a:=a) J) *
          Bands.refMass p q f (C.jac z)) ≤ V

theorem PivotResidual.bound (h : PivotResidual a f D z J κ V)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) (hκ : 0 ≤ κ) :
    κ * ‖rawF a f D (rank_eq a) z‖ ≤ exp (-(11/2)*Iterated.price (a:=a) J) * V := by
  obtain ⟨H,large,size,p,q,split,g,remaining⟩ := h
  rw [neg_mul]
  exact g.scaled hf reg large size split ((chart a D (rank_eq a)).jac z) hκ remaining

end Fitted.Outside

#print axioms Bands.chart_far
#print axioms Bands.PivotSaving.credit_le
#print axioms Bands.PivotSaving.paid
#print axioms Bands.PivotSaving.scaled
#print axioms Fitted.Outside.PivotResidual.bound
end OPAC038.Torus.Iterated
