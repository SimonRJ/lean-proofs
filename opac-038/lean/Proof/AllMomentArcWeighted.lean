import AllMomentArcGrid

/-! Uniform relative lower bound on the angular prefixes. The loss
parameter m must be fixed when defining the tests. -/
noncomputable section
open Finset Real MeasureTheory
namespace OPAC038.Tilt.AllMoment
open Arc Chord Comparison
variable {m L N H K j : ℕ} {R q : ℝ} {f : ℕ → ℕ}

theorem complement {i : ℕ} (hi : i ≤ m) (hm : 0 < m) : 0 ≤ 1-(i:ℝ)/m :=
  sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hi))

theorem weighted (z : C) (hL : 0 < L) (hm : 0 < m) (near : m*j ≤ L)
    (h : -(∑ i ∈ range j, 2*(coeff m z j i)^2) - R ≤
      ∑ i ∈ range j, coeff m z j i * (signal L f i - center (number L i))) :
    (1-2/(m:ℝ)) * (∑ i ∈ range j, coeff m z j i) ≤
      ∑ i ∈ range j, coeff m z j i * signal L f i + R := by
  have v : ∑ i ∈ range j, ((1-2/(m:ℝ)) * coeff m z j i) ≤
      ∑ i ∈ range j, (coeff m z j i * center (number L i) - 2*(coeff m z j i)^2) := by
    apply sum_le_sum
    intro i hi
    have p := coeff_bound z hm (mem_range.mp hi)
    have b : number L i ≤ 1/(m:ℝ) := by
      rw [number, div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast (Nat.mul_le_mul_left m (show i+1 ≤ j from mem_range.mp hi)).trans near
    have a := center_lower (show 0 < number L i by unfold number;positivity)
    have u : 1-1/(m:ℝ) ≤ center (number L i) := by linarith only [a,b]
    have c : 2*coeff m z j i ≤ 1/(m:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [p.2]
    rw [show 2/(m:ℝ) = 2*((1:ℝ)/m) by ring]
    linarith only [mul_le_mul_of_nonneg_left u p.1,mul_le_mul_of_nonneg_right c p.1]
  rw [← mul_sum,sum_sub_distrib] at v
  simp only [mul_sub,sum_sub_distrib] at h
  linarith only [v,h]

theorem scaled (z : C) (hm : 100 ≤ m) (hj : m ≤ j)
    (cost : 16*(m:ℝ)^2*R ≤ (j:ℝ))
    (h : (1-2/(m:ℝ)) * (∑ i ∈ range j, coeff m z j i) ≤
      ∑ i ∈ range j, coeff m z j i * signal L f i + R) :
    (1-19/(m:ℝ))*Arc.total z j ≤ ∑ i ∈ range j, clipped m z i * signal L f i := by
  have u := total_pos z (show 0 < j by omega)
  have p : 0 < m := by omega
  have t : 0 < j := by omega
  have d : 0 < normFactor m z j := by unfold normFactor; positivity
  have v : R ≤ normFactor m z j * (Arc.total z j/m) := by
    unfold normFactor
    rw [show (j:ℝ)/(16*m*Arc.total z j)*(Arc.total z j/m) = (j:ℝ)/(16*m^2) by field_simp; ring]
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact cost
  simp only [coeff,mul_assoc,← Finset.mul_sum] at h
  have r : (1-2/(m:ℝ))*(∑ i ∈ range j, clipped m z i) ≤
      ∑ i ∈ range j, clipped m z i * signal L f i + Arc.total z j/m := by
    apply le_of_mul_le_mul_left _ d
    rw [mul_left_comm,mul_add]
    exact h.trans (add_le_add le_rfl v)
  have c : 0 ≤ 1-2/(m:ℝ) := by simpa using complement (show 2 ≤ m by omega) p
  have y := (mul_le_mul_of_nonneg_left (clip_total z p hj) c).trans r
  have a : (1-18/(m:ℝ))*Arc.total z j ≤ (1-2/(m:ℝ))*((1-16/(m:ℝ))*Arc.total z j) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ u.le
    rw [show 18/(m:ℝ) = 2/m + 16/m by ring]
    linarith only [show (0:ℝ) ≤ 2/(m:ℝ)*(16/(m:ℝ)) by positivity]
  rw [show (1-19/(m:ℝ))*Arc.total z j =
      (1-18/(m:ℝ))*Arc.total z j - Arc.total z j/m by ring]
  exact sub_le_iff_le_add.mpr (a.trans y)

#print axioms weighted
#print axioms scaled
end OPAC038.Tilt.AllMoment
