import QuantRateQuietEdge

/- Uniform arbitrary logarithmic gain per quiet edge and its total
over all changed pairs. Only the earlier endpoint is deleted. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


theorem quiet_bound (R : ℝ) (hR : 10^6 ≤ R) {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R, ∀ U : Fields a R,
      ∀ x : Circles a, ∀ e ∈ p.quietPairs U x, |p.quietCost U x e| ≤ 1/(B*Saddle.T a.M^d) := by
  obtain ⟨m,hm⟩ := quiet_scale_gap (by linarith only [hR] : 1 ≤ R)
    (by positivity : 0 < 624*B) (d+12)
  refine ⟨m,?_⟩
  intro a ha f hf reg p U x e he
  have t := (mem_filter.mp ((p.mem_quietPairs U x).mp he).1).2.1
  obtain ⟨i,hi⟩ : ∃ i : Fin a.tail.length, (physicalLabel a e.1).1 = i.succ := by
    have q : ∀ k : Fin (a.tail.length+1), (physicalLabel a e.2).1 < k →
        ∃ i : Fin a.tail.length, k = i.succ := by
      intro k
      induction k using Fin.cases with
      | zero => exact fun h => False.elim ((not_lt.mpr (first_le a _)) h)
      | succ i => exact fun _ => ⟨i,rfl⟩
    exact q _ t
  have gap := hm a ha f hf reg i _ (t.trans_eq hi)
  have edge := p.quiet_edge U x reg e he i hi
  have ht : 0 < Saddle.T a.M := by linarith only [a.large]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (later_pos a i)
  rw [pow_add] at gap
  linarith only [gap,mul_le_mul_of_nonneg_right edge (show 0 ≤ B*Saddle.T a.M^d by positivity)]

theorem PreparedColumn.quiet_card (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) :
    ((p.quietPairs U x).card:ℝ) ≤
      Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) * Saddle.T a.M^6 := by
  let J := (p.safe.widths.geom U).deleted x
  have sub : p.quietPairs U x ⊆ univ ×ˢ physicalDeleted a J := by
    intro e he
    have h := (p.mem_quietPairs U x).mp he
    have g := (mem_filter.mp h.1).2.2
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      g.resolve_left (fun u => h.2.1 (mem_filter.mpr ⟨mem_univ _,u⟩))⟩⟩
  have count := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fin,physicalDeleted_card] at count
  refine ((Nat.cast_le (α:=ℝ)).mpr count).trans ?_
  rw [Nat.cast_mul,mul_comm (rank a.row:ℝ),← nsmul_eq_mul,←sum_const,Iterated.price,sum_mul]
  exact sum_le_sum fun j _ => gap_rank a f j.1

theorem quiet_sum_rate (R : ℝ) (hR : 10^6 ≤ R) {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R, ∀ U : Fields a R,
      ∀ x : Circles a, ∑ e ∈ p.quietPairs U x, |p.quietCost U x e| ≤
        Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) / (B*Saddle.T a.M^d) := by
  obtain ⟨m,hm⟩ := quiet_bound R hR hB (d+6)
  refine ⟨m,?_⟩
  intro a ha f hf reg p U x
  have ht : 0 < Saddle.T a.M := by linarith only [a.large]
  refine (sum_le_sum (hm a ha f hf reg p U x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (p.quiet_card U x) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

theorem quiet_sum (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R, ∀ U : Fields a R,
      ∀ x : Circles a, ∑ e ∈ p.quietPairs U x, p.quietCost U x e ≤
        10^6 * Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) := by
  obtain ⟨m,hm⟩ := quiet_sum_rate R hR (show 0 < (1:ℝ) by norm_num) 0
  refine ⟨m,?_⟩
  intro a ha f hf reg p U x
  have t := hm a ha f hf reg p U x
  rw [pow_zero,one_mul,div_one] at t
  refine (sum_le_sum (fun e _ => le_abs_self (p.quietCost U x e))).trans (t.trans ?_)
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)

#print axioms quiet_bound
#print axioms quiet_sum_rate
#print axioms quiet_sum
end OPAC038.Torus.Iterated.Fitted.Outside
