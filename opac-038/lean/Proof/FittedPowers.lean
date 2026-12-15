import FittedContour
import CoupledTrace
import TopShort
import LaterShort
import FittedPrefix

/-! A finite source on the actual index set of one regular profile.
The normalized trace stays away from zero for every choice of the disk
fields and probability laws in the indicated bounds. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def powers (a : Sample) (f : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 (Moments.cutoff (index a.u))).filter fun k => 0 < Sweep.cycles f k

theorem powers_iff (reg : Sweep.Regular (index a.u) a.M f) (k : ℕ) :
    k ∈ powers a f ↔ 1 ≤ k ∧ 0 < Sweep.cycles f k := by
  rw [powers,mem_filter,mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  by_contra! bad
  have e := Moments.outside reg.estimates k bad
  have r := h.2
  simp [Sweep.cycles,e] at r

def fittedSource (a : Sample) (f : ℕ → ℕ) : FiniteSource (Index a) (↥(powers a f)) where
  top := first a
  size := fun i => a.fittedPlan.ks.get i
  height := fun i => a.row[(a.fittedPlan.ks.take i.val).sum]?.getD 0
  depth := Fin.cons (α:=fun _ : Fin (a.tail.length+1) => ℝ) 0 (laterDepth a)
  width := fun i => 2*π * turnsAt a f i
  frequency := fun k => k.val
  multiplicity := fun k => Sweep.cycles f k.val

theorem width_first (a : Sample) (f : ℕ → ℕ) :
    (fittedSource a f).width (first a) = topTau a f := by
  change 2*π*(topTau a f/(2*π)) = _
  exact mul_div_cancel₀ _ (by positivity)

theorem width_later (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) :
    (fittedSource a f).width i.succ = laterDepth a i * laterSigma a widthJ i := by
  change 2*π*turnsAt a f i.succ = _
  rw [turnsAt_later, laterTurns,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]

theorem depth_later (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) :
    (fittedSource a f).depth i.succ = laterDepth a i :=
  by simp only [fittedSource,Fin.cons_succ]

theorem later_pos (a : Sample) (i : Fin a.tail.length) : 0 < laterDepth a i := by
  have hm : 0 < a.M := by have := big_M a.S.toSampling; omega
  exact lt_of_lt_of_le (by positivity) (laterDepth_scale a i).1

theorem first_le (a : Sample) (i : Index a) : first a ≤ i :=
  Nat.zero_le _

theorem depth_order (a : Sample) (f : ℕ → ℕ) (i j : Index a) (h : i < j) :
    (fittedSource a f).depth i ≤ (fittedSource a f).depth j / 2 := by
  change Fin (a.tail.length+1) at j
  induction j using Fin.cases with
  | zero => exact False.elim ((not_lt.mpr (first_le a i)) h)
  | succ j =>
    rw [depth_later]
    change Fin (a.tail.length+1) at i
    induction i using Fin.cases with
    | zero => exact div_nonneg (later_pos a j).le (by norm_num)
    | succ i =>
      rw [depth_later]
      exact laterDepth_half a i j (Fin.succ_lt_succ_iff.mp h)

theorem Widths.rad_pos (w : Widths a f R) :
    0 < (fittedSource a f).width (fittedSource a f).top :=
  mul_pos (by positivity : (0:ℝ) < 2*π) w.ht

theorem Widths.rad_le (w : Widths a f R) (i : Index a) :
    (fittedSource a f).width (fittedSource a f).top ≤ (fittedSource a f).width i :=
  mul_le_mul_of_nonneg_left (w.least i) (by positivity : (0:ℝ) ≤ 2*π)

theorem fitted_hierarchy (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        (fittedSource a f).Hierarchy R := by
  obtain ⟨m₀,H₀⟩ := top_short hR
  obtain ⟨m₁,H₁⟩ := later_short hR
  refine ⟨max m₀ m₁,?_⟩
  intro b hm bd p hp reg
  obtain ⟨h,k⟩ := max_le_iff.mp hm
  have front : 0 < (fittedSource b p).size (fittedSource b p).top := by
    change 0 < Saddle.startBlock b.M
    have hw := b.all_large (k:=Saddle.startBlock b.M) List.mem_cons_self
    omega
  apply FiniteSource.hierarchy_of_rank (s:=fittedSource b p)
      (F:= (Moments.cutoff (index b.u) : ℝ)) (W:=(WindowLaw.rank b.row:ℝ))
      (by linarith) rfl front (first_le b) _ _ (fitted_rank b).le
  · intro j hj
    change Fin (b.tail.length+1) at j
    induction j using Fin.cases with
    | zero => exact False.elim (hj rfl)
    | succ i => rw [depth_later]; exact later_pos b i
  · intro j _ i hi
    exact depth_order _ _ _ _ hi
  · intro j hj
    change Fin (b.tail.length+1) at j
    induction j using Fin.cases with
    | zero => exact False.elim (hj rfl)
    | succ i =>
      have ep : (fittedSource b p).previous i.succ = (laterBefore b i : ℝ) := fitted_previous b i
      rw [FiniteSource.amplitude,width_later,depth_later,ep]
      exact H₁ b k bd i
  · intro x
    have hx := (mem_Icc.mp (mem_filter.mp x.property).1).2
    exact Nat.cast_le.mpr hx
  · change (Moments.cutoff (index b.u) : ℝ) * (|(fittedSource b p).width (first b)| * (R+1)) ≤ _
    rw [width_first]
    exact H₀ b h p hp reg

#print axioms powers_iff
#print axioms depth_order
#print axioms fitted_hierarchy
end OPAC038.Torus.Iterated.Fitted.Outside

