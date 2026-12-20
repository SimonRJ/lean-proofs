import QuantExteriorWeight
import QuantSeriesJet

/-! For every deletion set chosen by the fitted geometry, the clipped
fluctuation of the whole list with inserted zeros is exactly the
quantity in the volume comparison. This uses the original rank even
if an entire block disappears. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Saved
open Compact.Powers PhaseSum
variable {n m p : ℕ}

def statistic (L : ℝ) (x : Fin n → ℝ) :=
  (clipped (gaussian n (3*L)) n L x)^2

theorem unchanged {L : ℝ} {x : Fin n → ℝ} {y : Fin p → ℝ}
    (e : Fin p ≃ Fin n) (he : ∀ i, x (e i) = y i) :
    statistic L x = 1152 * PhaseSum.envelope p L y := by
  have hn : n = p := by simpa using Fintype.card_congr e.symm
  subst n
  have hs (j) : Compact.Powers.S (clippedPower L j) x = Compact.Powers.S (clippedPower L j) y := by
    unfold Compact.Powers.S
    rw [← e.sum_comp (fun i => clippedPower L j (x i))]
    simp only [he]
  simp only [statistic,PhaseSum.envelope,clipped,hs]
  ring

theorem changed {L : ℝ} (hl : 0 < L) {x : Fin n → ℝ} {y : Fin p → ℝ}
    (e : Fin p ⊕ Fin m ≃ Fin n)
    (keep : ∀ i, x (e (.inl i)) = y i) (gone : ∀ i, x (e (.inr i)) = 0) :
    statistic L x = (padded n m L y)^2 := by
  have hn : n = p + m := by simpa using Fintype.card_congr e.symm
  subst n
  have hs (j) : Compact.Powers.S (clippedPower L j) x =
      Compact.Powers.S (clippedPower L j) (pad m y) := by
    rw [pad_stat hl]
    unfold Compact.Powers.S
    rw [← e.sum_comp (fun i => clippedPower L j (x i)),Fintype.sum_sum_type]
    have h : clippedPower L j 0 = 0 := by
      simp [clippedPower,clip,min_eq_right hl.le,max_eq_right (neg_nonpos.mpr hl.le)]
    simp only [keep,gone,h,sum_const_zero,add_zero]
  simp only [statistic,padded,clipped,hs]

variable (g : Geometry a) (x : Circles a)

def list (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) :=
  (g.savedEntry x i v).re

def fluct (i : Index a) := statistic g.L (list g x i)

theorem original (i : Index a) (h : removed (a:=a) (g.deleted x) i = 0)
    {y : Fin p → ℝ} (e : Fin p ≃ Fin (a.fittedPlan.ks.get i))
    (hy : ∀ j, g.scaledEntry x i (e j) = y j) :
    fluct g x i = 1152 * PhaseSum.envelope p g.L y := by
  apply unchanged e
  intro j
  simp only [list,Geometry.savedEntry,if_neg (ExteriorProduct.del_none g x i h _),
    Complex.ofReal_re,hy]

theorem by_split (i : Index a) (h : p + removed (a:=a) (g.deleted x) i = a.fittedPlan.ks.get i)
    (y : Fin p → ℝ) (hy : ∀ j, g.scaledEntry x i
      ((splitLabels (a:=a) (g.deleted x) i h).symm (.inl j)) = y j) :
    fluct g x i = (padded (a.fittedPlan.ks.get i) (removed (a:=a) (g.deleted x) i) g.L y)^2 := by
  apply changed (by linarith only [g.large]) (splitLabels (a:=a) (g.deleted x) i h).symm
  · intro k
    have hk : (splitLabels (a:=a) (g.deleted x) i h).symm (.inl k) ∉ deletedIn a (g.deleted x) i :=
      fun b => splitLabels_kept (a:=a) (g.deleted x) i h k (mem_filter.mp b).2
    simp only [list,Geometry.savedEntry,if_neg hk,Complex.ofReal_re,hy]
  · intro k
    have hk : (splitLabels (a:=a) (g.deleted x) i h).symm (.inr k) ∈ deletedIn a (g.deleted x) i :=
      mem_filter.mpr ⟨mem_univ _,splitLabels_gone (a:=a) (g.deleted x) i h k⟩
    simp only [list,Geometry.savedEntry,if_pos hk,Complex.zero_re]

theorem later (i : Fin a.tail.length) :
    fluct g x i.succ = (g.laterData x i).fluct := by
  unfold Geometry.laterData
  dsimp only
  split
  · rename_i hz
    have ne : i.succ ≠ first a := Fin.succ_ne_zero _
    simp only [RetainedTerm.full,Ysq,coordinateEnvelope,if_neg ne]
    apply original g x i.succ hz (finCongr (suffix_size a i))
    intro j
    rw [Geometry.scaledEntry,Fin.cons_succ]
    rfl
  · let k := laterDim a i - removed (a:=a) (g.deleted x) i.succ
    let h := kept_eq (a:=a) (g.deleted x) i
    let e := splitLater (a:=a) (g.deleted x) i h
    let y : Fin k → ℝ := fun j => Clipped.rel (x i.succ (e.symm (.inl j))) / g.s i
    change fluct g x i.succ = (padded (laterDim a i) (removed (a:=a) (g.deleted x) i.succ) g.L y)^2
    have e' : laterDim a i = a.fittedPlan.ks.get i.succ := suffix_size a i
    rw [e']
    apply by_split g x i.succ (h.trans e') y
    intro j
    rw [Geometry.scaledEntry, Fin.cons_succ]
    rfl

theorem top_full (h : removed (a:=a) (g.deleted x) (first a) = 0) :
    fluct g x (first a) =
      (RetainedTerm.full a g.L (first a)
        (fun j => g.D.relative (x (first a)) j.succ / g.t)).fluct := by
  have ht := g.top_present x h
  have hp : (x (first a),0) ∈ g.D.core (fun _ => 1) := by
    refine ⟨ht.1,ht.2,?_⟩
    intro b; simp
  have tr := g.D.core_trace hp
  rw [Fin.sum_univ_succ] at tr
  simp only [RetainedTerm.full,Ysq,coordinateEnvelope,if_pos rfl]
  apply original g x (first a) h (finCongr (dim_top a))
  intro j
  change g.D.relative (x (first a)) j / g.t =
      restorePair (0,fun k => g.D.relative (x (first a)) k.succ / g.t) j
  cases j using Fin.cases with
  | zero =>
    rw [restorePair_zero]
    dsimp only
    rw [← sum_div,zero_div,zero_sub,← neg_div]
    congr 1
    exact eq_neg_of_add_eq_zero_left tr
  | succ j => simp

theorem top_weight : fluct g x (first a) = (g.firstData x).fluct := by
  unfold Geometry.firstData
  dsimp only
  split
  · exact top_full g x ‹_›
  · split
    · rename_i hz
      have e : 0 + removed (a:=a) (g.deleted x) (first a) = top a := by rw [zero_add,hz]
      change fluct g x (first a) = (padded (topDim a+1) (topDim a+1) g.L (0 : Vector 0))^2
      rw [dim_top]
      have aux := by_split g x (first a) e (0 : Vector 0) (fun j => Fin.elim0 j)
      rw [hz] at aux
      exact aux
    · rename_i ne
      have hp := partial_top_valid g.D g.radii (pack a x) (J:=g.deleted x) rfl ne
      dsimp only at hp
      rw [dif_pos hp]
      let y := topVector g.D (splitTop (a:=a) (g.deleted x) hp.1) g.t (x (first a))
      change fluct g x (first a) = (padded (topDim a+1) (removed (a:=a) (g.deleted x) (first a)) g.L y)^2
      rw [dim_top]
      exact by_split g x (first a) hp.1 y (fun _ => rfl)

theorem records_fluct (i : Index a) : fluct g x i = (g.records x i).fluct := by
  induction i using Fin.cases with
  | zero => exact top_weight g x
  | succ i => exact later g x i


#print axioms changed
#print axioms records_fluct
end Saved
end OPAC038.Torus.Iterated.Fitted.Outside

