import WeightedChords
import HighBoth

/-!
# Simultaneous use of the high-frequency far term and selected pair gains

A fitted later-level configuration accounts for half of the selected
angular gain and at most the explicit far-label term in the high bill.
The remaining half is reserved for later within-block comparisons.
-/

noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Torus.Iterated.Bands
open Tilt Tilt.Sweep Tilt.Growth Shift

variable {a : Sample} {H : ℝ} {m : ℕ} {ρ : Radii} {x : T (Rank a)}
    {p : Frame a.M H m} {q : Change a ρ x} {f : ℕ → ℕ}

structure LocalSaving {a : Sample} {H : ℝ} {m : ℕ} {ρ : Radii} {x : T (Rank a)}
    (p : Frame a.M H m) (q : Change a ρ x) where
  L : ℕ
  n : ℕ → ℕ
  bad : Later.Labels
  severe : Later.Labels
  far : Finset ℕ
  D : ℝ
  B : ℝ
  far_le : far.card ≤ farCount p
  plan : Later.Plan a.M (Saddle.startBlock a.M) L n bad severe far D B ρ x
    q.P q.scaleExp q.earlier

namespace LocalSaving
variable (g : LocalSaving p q)

def credit : ℝ :=
  (g.D^2/4 * Later.budget g.n g.bad g.L +
   g.B * ((g.far.card : ℝ) + Later.count g.severe g.L)) / (2*10^16)

/-- The remaining exponent after both savings. -/
def residualBill (f : ℕ → ℕ) : ℝ :=
  highBill (a:=a) p +
    Pairs.remainder ρ q.σ x q.y f (standard a.M) q.labels q.P / 2 -
    q.gain / 2 - g.credit

private theorem far_scale {k j N M : ℕ} (hn : 0 < N) (h : j ≤ k) :
    ((M:ℝ)/8/N*j) / (2*10^16) ≤ (k:ℝ)*M/(274877906944*N) := by
  have nh : (0:ℝ) < N := by exact_mod_cast hn
  have c : (j:ℝ) ≤ k := by exact_mod_cast h
  have h₁ := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) M)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) k)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ nh.le,mul_nonneg h₂ nh.le]

theorem credit_le : g.credit ≤ q.gain / 2 +
    (farCount p : ℝ)*a.M/(274877906944*Saddle.startBlock a.M) := by
  have h := Later.weighted g.plan
  have t := far_scale (M := a.M) g.plan.hN g.far_le
  unfold Later.net at h
  unfold credit Change.gain
  linarith only [h,t]

theorem bill_le (f : ℕ → ℕ) :
    farBill (a:=a) p + q.bill f ≤ g.residualBill f := by
  unfold farBill Change.bill residualBill
  linarith only [g.credit_le]

theorem restore (reg : Sweep.Regular (index a.u) a.M f) (z : ℂ)
    {w V : ℝ}
    (remaining : exp (g.residualBill f + 6*w) * refMass p q f z ≤ V) :
    exp (farBill (a:=a) p + q.bill f + 6*w) * refMass p q f z ≤ V := by
  have hr : 0 ≤ rest p q z := by
    have nn := touched_nonneg a.M p.X p.s p.a p.I
    have hi := (q.paid reg).1
    unfold rest touchedPart outsidePart
    positivity
  have nn : 0 ≤ refMass p q f z :=
    mul_nonneg (mul_nonneg hr trace_nonneg) (p.ref_nn _ _ _)
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (add_le_add_right (g.bill_le f) (6*w))) nn).trans remaining

theorem allowance (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M)
    (split : Split ρ x p.X p.s p.a p.A) (z : ℂ)
    {w V : ℝ} (remaining : exp (g.residualBill f + 6*w) * refMass p q f z ≤ V) :
    ‖weight ρ a.n f a.row a.ks x * z‖ ≤ exp (-6*w)*V :=
  allowance_far p q hf reg large size split z (g.restore reg z remaining)

end LocalSaving

#print axioms LocalSaving.credit_le
#print axioms LocalSaving.bill_le
#print axioms LocalSaving.restore
#print axioms LocalSaving.allowance
end OPAC038.Torus.Iterated.Bands
