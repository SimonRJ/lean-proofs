import QuantAngularSparse

/-! Bounding the size of the remaining signed sum by the actual price
of deletions, including the diagonal and complete block erasures. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}



theorem physical_sum_real (a : Sample) (g : NameAt a → ℝ) :
    ∑ k, g (physicalLabel a k) = ∑ i, ∑ v, g ⟨i,v⟩ := by
  have h := Equiv.sum_comp (physicalEquiv a) g
  rw [Fintype.sum_sigma] at h
  exact h

theorem incident_card_bound (a : Sample) (J : Deleted a) :
    ((Pairs.incident (physicalDeleted a J) (crossPairs a J)).card:ℝ) ≤
      2 * Iterated.price (a:=a) J := by
  let b (i j : NameAt a) : ℝ := if i.1 = j.1 ∧ i ∈ J then 1 else 0
  have row (q : NameAt a) :
      ∑ k, b q (physicalLabel a k) =
        if q ∈ J then (Labels.size a.fittedPlan.ks q : ℝ) else 0 := by
    rw [physical_sum_real a (b q)]
    by_cases h : q ∈ J
    · simp [b,h,Labels.size]
    · simp [b,h]
  have tot : ∑ i, ∑ j, b (physicalLabel a i) (physicalLabel a j) = Iterated.price (a:=a) J := by
    simp_rw [row]
    rw [← sum_filter]
    change ∑ i ∈ physicalDeleted a J, (Labels.size a.fittedPlan.ks (physicalEquiv a i):ℝ) = _
    have ht : ∑ i ∈ (physicalDeleted a J).image (physicalEquiv a),
          (Labels.size a.fittedPlan.ks i:ℝ) =
        ∑ i ∈ physicalDeleted a J, (Labels.size a.fittedPlan.ks (physicalEquiv a i):ℝ) := by
      rw [sum_image (physicalEquiv a).injective.injOn]
    rw [← ht]
    have eq : (physicalDeleted a J).image (physicalEquiv a) = J := by
      ext q
      constructor
      · intro hq
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
        exact (mem_filter.mp hk).2
      · intro hq
        obtain ⟨k,rfl⟩ := (physicalEquiv a).surjective q
        exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩
    rw [eq]; rfl
  have rev : ∑ i, ∑ j, b (physicalLabel a j) (physicalLabel a i) = Iterated.price (a:=a) J := by
    rw [sum_comm]
    exact tot
  rw [incident_exact, two_mul, ← tot]
  have r : ∑ i, ∑ j, b (physicalLabel a j) (physicalLabel a i) =
      ∑ i, ∑ j, b (physicalLabel a i) (physicalLabel a j) := rev.trans tot.symm
  conv_rhs => rhs; rw [← r]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [← Finset.sum_boole,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [b]
  by_cases h : (physicalLabel a i).1 = (physicalLabel a j).1
  · by_cases hi : physicalLabel a i ∈ J <;> by_cases hj : physicalLabel a j ∈ J <;>
      simp [h,hi,hj]
  · simp [h,Ne.symm h]

theorem incident_uniform_bound (a : Sample) (J : Deleted a)
    (B : ℝ) (hb : 0 ≤ B) (F : Pairs.Edge (WindowLaw.rank a.row) → ℝ)
    (h : ∀ e ∈ Pairs.incident (physicalDeleted a J) (crossPairs a J), F e ≤ B) :
    ∑ e ∈ Pairs.incident (physicalDeleted a J) (crossPairs a J), F e ≤
      2 * Iterated.price (a:=a) J * B := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (incident_card_bound a J) hb

#print axioms incident_card_bound
#print axioms incident_uniform_bound
end OPAC038.Torus.Iterated.Fitted.Outside
