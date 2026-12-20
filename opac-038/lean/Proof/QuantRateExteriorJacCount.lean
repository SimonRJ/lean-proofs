import QuantRateExteriorJacInc

/-! Sum the two different pointwise budgets over the actual physical
edge set by charging either the deleted numerator or the active
denominator. Only those two coordinates enter the counting estimate. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)
open scoped Classical

theorem live_cost {K : ℝ} (hk : 0 < K)
    (gone : ∀ e ∈ p.livePairs U x, e.1 ∈ p.deletedPositions U x →
      p.savedTotal U x e ≤ 1 / Saddle.T a.M ^ 6)
    (ret : ∀ e ∈ p.livePairs U x, e.1 ∉ p.deletedPositions U x →
      p.savedTotal U x e ≤ K*step a.M) :
    (∑ e ∈ p.livePairs U x, p.savedTotal U x e) ≤
      Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) +
        K*step a.M * √(a.M:ℝ) * p.liveCount U x := by
  let A := fun k => if k ∈ p.deletedPositions U x then 1 / Saddle.T a.M ^ 6 else (0:ℝ)
  let B := fun l => if p.activeEarlier U x l then K * step a.M else 0
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have sp := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have na (k) : 0 ≤ A k := by unfold A;split <;> positivity
  have nb (l) : 0 ≤ B l := by unfold B;split <;> positivity
  have b (e : Formula.Edge a) (he : e ∈ p.livePairs U x) :
      p.savedTotal U x e ≤ A e.1 + B e.2 := by
    by_cases h : e.1 ∈ p.deletedPositions U x
    · exact (gone e he h).trans ((show 1/Saddle.T a.M^6 = A e.1 by simp [A,h]).le.trans
        (le_add_of_nonneg_right (nb _)))
    have q := ((p.mem_livePairs U x).mp he).2.resolve_left h
    exact (ret e he h).trans ((show K * step a.M = B e.2 by simp [B,q]).le.trans
      (le_add_of_nonneg_left (na _)))
  refine (sum_le_sum b).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun e _ _ => add_nonneg (na e.1) (nb e.2))).trans ?_)
  rw [sum_add_distrib]
  apply add_le_add
  · rw [Fintype.sum_prod_type,sum_comm]
    have eq : (univ.filter fun k => k ∈ p.deletedPositions U x) = p.deletedPositions U x := by ext; simp
    simp only [A,← sum_filter,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (p.deleted_label_count U x)
    ring
  · have rk : (WindowLaw.rank a.row:ℝ) ≤ √(a.M:ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [sq]
      exact_mod_cast a.fit.upper
    rw [Fintype.sum_prod_type]
    simp only [B,←sum_filter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have c := mul_le_mul_of_nonneg_left
      (mul_le_mul rk (p.active_count U x) (by positivity) (by positivity))
      (show 0 ≤ K*step a.M by positivity)
    convert c using 1 <;> ring

theorem savedTotal_sum {K : ℝ} (hk : 0 < K)
    (within : ∀ e ∈ Pairs.incident (p.deletedPositions U x) (p.selected U x),
      p.savedTotal U x e ≤ 1)
    (gone : ∀ e ∈ p.livePairs U x, e.1 ∈ p.deletedPositions U x →
      p.savedTotal U x e ≤ 1 / Saddle.T a.M ^ 6)
    (ret : ∀ e ∈ p.livePairs U x, e.1 ∉ p.deletedPositions U x →
      p.savedTotal U x e ≤ K*step a.M) :
    p.withinChange U x / 2 + (∑ e ∈ p.livePairs U x, p.savedTotal U x e) ≤
      10^6*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) +
        K*step a.M * √(a.M:ℝ) * p.liveCount U x := by
  have hp : 0 ≤ Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [p.withinChange_le U x within,p.live_cost U x hk gone ret,hp]

#print axioms live_cost
#print axioms savedTotal_sum
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
