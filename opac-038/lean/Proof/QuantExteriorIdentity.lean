import QuantExteriorRegular

/-! Exact full modified product and positive scale. Interactions with
    replacement nodes use the full list. Only the same-block factors
    and scalar Jacobians incident to a deletion are removed. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def heights (a : Sample) (f : ℕ → ℕ) : ℝ :=
  ∏ i, ∏ _ : Fin (a.fittedPlan.ks.get i),
    Real.exp ((fittedSource a f).depth i * (fittedSource a f).height i)

def traces (a : Sample) (f : ℕ → ℕ) : ℝ :=
  ∏ p : ↥(powers a f), (fittedSource a f).aligned p ^ (fittedSource a f).multiplicity p

def gaps (a : Sample) (f : ℕ → ℕ) : ℝ :=
  ∏ i, ∏ j, ∏ _ : Fin (a.fittedPlan.ks.get i), ∏ _ : Fin (a.fittedPlan.ks.get j),
    if i < j then gap a f i j else 1

def scaleReal (a : Sample) (f : ℕ → ℕ) : ℝ :=
  ∏ i, (fittedSource a f).width i ^
    (a.fittedPlan.ks.get i * (a.fittedPlan.ks.get i - 1))

def pref (a : Sample) (f : ℕ → ℕ) : ℝ :=
  heights a f * traces a f * gaps a f * scaleReal a f

theorem pref_pos (w : Widths a f R) : 0 < pref a f := by
  have gh : 0 < gaps a f := by
    refine prod_pos (fun i _ => prod_pos (fun j _ =>
      prod_pos (fun _ _ => prod_pos (fun _ _ => ?_))))
    split
    · rename_i lt
      apply gap_pos _ _ lt
      have nj : j ≠ first a := ne_of_gt ((first_le a i).trans_lt lt)
      change Fin (a.tail.length+1) at j
      induction j using Fin.cases with
      | zero => exact (nj rfl).elim
      | succ j => rw [depth_later]; exact later_pos a j
    · exact one_pos
  exact mul_pos (mul_pos (mul_pos
    (prod_pos fun _ _ => prod_pos fun _ _ => Real.exp_pos _)
    (prod_pos fun p _ => pow_pos (physical_aligned_pos p) _)) gh)
      (prod_pos fun i _ => pow_pos (w.rad_pos.trans_le (w.rad_le i)) _)

variable (s : Solution a f R) (w : Widths a f R) (x : Circles a)

def value (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) :=
  fittedNode f s.U i ((s.geometry w).savedEntry x i v)

def power (p : ↥(powers a f)) :=
  ∑ i, ∑ v, (value s w x i v)^p.val

def heightTerm :=
  ∏ i, ∏ v, ((value s w x i v)^(fittedSource a f).height i)⁻¹

def heightLog :=
  ∑ i, ∑ v, -((fittedSource a f).height i : ℂ) *
    (angle f s.U i ((s.geometry w).savedEntry x i v) * Complex.I)

def powerTerm :=
  ∏ p : ↥(powers a f), (power s w x p)^(fittedSource a f).multiplicity p

def powerLog :=
  ∑ p : ↥(powers a f), ((fittedSource a f).multiplicity p : ℂ) *
    Complex.log (power s w x p / ((fittedSource a f).aligned p : ℂ))

def crossTerm :=
  ∏ i, ∏ j, ∏ u, ∏ v, if i < j then 1 - value s w x j v / value s w x i u else 1

def crossLog :=
  ∑ i, ∑ j, ∑ u, ∑ v, if i < j then (fittedSource a f).crossLog i j
    (FiniteSource.node s.U.u i ((s.geometry w).savedEntry x i u))
    (FiniteSource.node s.U.u j ((s.geometry w).savedEntry x j v)) else 0

def modified :=
  heightTerm s w x * powerTerm s w x * crossTerm s w x * wallJac s w x

def action :=
  heightLog s w x + powerLog s w x + crossLog s w x +
    ((gaussianCost (s.geometry w) x : ℝ):ℂ) + (∑ i, ∑ u, ∑ v, s.pairLogs w x i u v)

theorem heightTerm_eq : heightTerm s w x = (heights a f : ℂ) * Complex.exp (heightLog s w x) := by
  simp only [heightTerm,heights,heightLog,Complex.ofReal_prod,Complex.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => prod_congr rfl (fun v _ => height_restore f s.U i _))

theorem powerTerm_eq (cost : ∀ p : ↥(powers a f), ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    powerTerm s w x = (traces a f : ℂ) * Complex.exp (powerLog s w x) := by
  simp only [powerTerm,traces,powerLog,Complex.ofReal_prod,Complex.exp_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  exact power_restore ((s.geometry w).saved_trace_ne x p s.U (cost p)) (physical_aligned_pos p) _

theorem crossTerm_eq (safe : Safe a f R) :
    crossTerm s w x = (gaps a f : ℂ) * Complex.exp (crossLog s w x) := by
  simp only [crossTerm,gaps,crossLog,Complex.ofReal_prod,Complex.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => prod_congr rfl (fun j _ =>
    prod_congr rfl (fun u _ => prod_congr rfl (fun v _ => ?_))))
  by_cases lt : i < j
  · simp only [if_pos lt]
    exact cross_restore safe s.U lt ((s.geometry w).saved_bound x i u)
      ((s.geometry w).saved_bound x j v)
  · simp [lt]

theorem modified_identity (safe : Safe a f R)
    (cost : ∀ p : ↥(powers a f), ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    modified s w x = (pref a f:ℂ) * ((s.geometry w).Wret x:ℂ) *
      Complex.exp (action s w x - defect a ((s.geometry w).deleted x) (s.pairLogs w x)) := by
  let g := s.geometry w
  let L := s.pairLogs w x
  let B := ((gaussianCost g x):ℂ)
  let T := ∑ i, ∑ u, ∑ v, L i u v
  let M := defect a (g.deleted x) L
  have eg : (scaleReal a f:ℂ) = scale a f := by
    simp only [scaleReal,scale,Complex.ofReal_prod,Complex.ofReal_pow]
  have eq : Complex.exp (-B) * Complex.exp (action s w x - M) =
      Complex.exp (heightLog s w x) * Complex.exp (powerLog s w x) *
        Complex.exp (crossLog s w x) * Complex.exp (T - M) := by
    simp only [← Complex.exp_add]
    congr 1
    change -B + (heightLog s w x + powerLog s w x + crossLog s w x + B + T - M) = _
    ring
  rw [modified,heightTerm_eq,powerTerm_eq s w x cost,crossTerm_eq s w x safe,
    wallJac_identity,Wret_identity,pref,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_mul,eg,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
  change _ = _ * (Complex.exp (-B) * _) * Complex.exp (action s w x - M)
  rw [mul_comm (Complex.exp (-B)), ← mul_assoc _ _ (Complex.exp (-B)),mul_assoc _ (Complex.exp (-B)),eq]
  ring

#print axioms pref_pos
#print axioms heightTerm_eq
#print axioms powerTerm_eq
#print axioms crossTerm_eq
#print axioms modified_identity
end OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct

