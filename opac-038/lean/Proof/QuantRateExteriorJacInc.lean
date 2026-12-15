import QuantRateRestoreBase
import QuantAngularCost
import QuantGap

/-! Combinatorial accounting of restored pair deficits. The right
endpoint of a live edge with retained numerator is itself charged to
the far or severe set of its own block. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem same_block_incident (e : Formula.Edge a)
    (h : e ∈ Pairs.incident (p.deletedPositions U x) (p.selected U x)) :
    (physicalLabel a e.1).1 = (physicalLabel a e.2).1 := by
  rw [deletedPositions,selected,incident_exact] at h
  exact (mem_filter.mp h).2.1

theorem actualTotal_nn (e : Formula.Edge a) : 0 ≤ p.actualTotal U x e := by
  unfold actualTotal Pairs.total Sweep.deficit
  apply sum_nonneg
  intro i _
  unfold Sweep.term Pairs.product
  exact div_nonneg (mul_nonneg (by positivity) (Kernel.nonneg _ _)) (by positivity)

theorem withinChange_le
    (within : ∀ e ∈ Pairs.incident (p.deletedPositions U x) (p.selected U x), p.savedTotal U x e ≤ 1) :
    p.withinChange U x / 2 ≤ Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) := by
  unfold withinChange
  have b := incident_uniform_bound a ((p.safe.widths.geom U).deleted x) 1 zero_le_one
    (fun e => p.savedTotal U x e - p.actualTotal U x e)
    (fun e h => (sub_le_self _ (p.actualTotal_nn U x e)).trans (within e h))
  exact (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem deleted_label_count :
    (p.deletedPositions U x).card * (WindowLaw.rank a.row:ℝ) * (1 / Saddle.T a.M ^ 6) ≤
      Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) := by
  let J := (p.safe.widths.geom U).deleted x
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  rw [deletedPositions,physicalDeleted_card,Iterated.price]
  have eq : (J.card:ℝ) * WindowLaw.rank a.row * (1/Saddle.T a.M^6) =
      ∑ _ ∈ J, (WindowLaw.rank a.row:ℝ)/Saddle.T a.M^6 := by
    rw [sum_const,nsmul_eq_mul];ring
  rw [eq]
  apply sum_le_sum
  intro q _
  rw [div_le_iff₀ (by positivity)]
  exact gap_rank a f q.1

open scoped Classical

theorem active_index (k : Fin (WindowLaw.rank a.row)) (h : p.activeEarlier U x k) :
    let z := Severe.dir p U x
    let P := Severe.centre (p.safe.widths.geom U) x
    k.val ∈ Severe.far a z P ∪ (range a.tail.length).biUnion (Severe.severe a z P) := by
  intro z P
  have q := Formula.position a k
  unfold activeEarlier at h
  generalize physicalLabel a k = l at q h
  rcases l with ⟨i,v⟩
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    change 0 + v.val = k.val at q
    have hk : k.val < N a := by rw [← q,zero_add]; exact v.isLt
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hk,by simpa only [if_pos rfl] using h⟩)
  | succ i =>
    have ne : i.succ ≠ first a := Fin.succ_ne_zero _
    have h' : (fittedSource a f).depth i.succ ≤ ‖z k.val - P‖ := by
      simpa only [if_neg ne] using h
    rw [depth_later] at h'
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨i.val,mem_range.mpr i.isLt,mem_filter.mpr ⟨(Severe.block_iff i k.val).mpr ⟨v,q⟩,?_⟩⟩
    rwa [Severe.d,dif_pos i.isLt]

theorem active_count :
    ((univ.filter (p.activeEarlier U x)).card:ℝ) ≤ p.liveCount U x := by
  let z := Severe.dir p U x
  let P := Severe.centre (p.safe.widths.geom U) x
  let A := Severe.far a z P
  let B := Severe.severe a z P
  have n : (univ.filter (p.activeEarlier U x)).card ≤
      A.card + Later.count B a.tail.length := by
    have h : (univ.filter (p.activeEarlier U x)).card ≤
        (A ∪ (range a.tail.length).biUnion B).card := by
      apply card_le_card_of_injOn Fin.val
      · exact fun k hk => p.active_index U x k (mem_filter.mp hk).2
      · exact Fin.val_injective.injOn
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  change _ ≤ (A.card:ℝ) + (Later.count B a.tail.length:ℝ)
  exact_mod_cast n

#print axioms same_block_incident
#print axioms withinChange_le
#print axioms deleted_label_count
#print axioms active_count
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
