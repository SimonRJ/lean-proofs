import QuantFrameHigh
import QuantExteriorIdentity
import QuantAngularTrace

/-! Recover all saved power factors from the two bands and the top
height. The single fixed point already removed in the low band is
accounted for by the same multiplicity function as in the fitted source. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


namespace PreparedColumn
open ExteriorProduct Tilt.Moments

theorem powers_product (a : Sample) (f : ℕ → ℕ) (S : ℕ → ℂ) :
    (∏ k ∈ Outlier.band (index a.u) (standard a.M), ‖S k‖ ^ f k) *
    (∏ i ∈ range (standard a.M), ‖S (i+1)‖ ^ Sweep.cycles f (i+1)) =
    ∏ k : ↥(powers a f), ‖S k.val‖ ^ Sweep.cycles f k.val := by
  have h := band_in_support a
  let B (k : ℕ) := ‖S k‖ ^ Sweep.cycles f k
  have t : ∏ k ∈ powers a f, B k = ∏ k ∈ Ico 1 (cutoff (index a.u)+1), B k := by
    apply prod_subset
    · intro k hk
      have z := mem_Icc.mp (mem_filter.mp hk).1
      exact mem_Ico.mpr ⟨z.1, Nat.lt_succ_of_le z.2⟩
    · intro k hk hn
      have z := mem_Ico.mp hk
      have eq : Sweep.cycles f k = 0 := by
        by_contra! ne
        apply hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨z.1,Nat.le_of_lt_succ z.2⟩,Nat.pos_of_ne_zero ne⟩
      simp [B,eq]
  rw [prod_coe_sort (powers a f) B,t,
    ← prod_Ico_consecutive _ (by omega : 1 ≤ standard a.M+1) (by omega),
    mul_comm]
  congr 1
  · rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel]
    simp only [B,add_comm 1]
  · apply prod_congr rfl
    intro k hk
    have hk' := (mem_Ico.mp hk).1
    have hn := Bands.cutoff_pos a
    simp only [B,Sweep.cycles,if_neg (by omega : k ≠ 1)]

variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem reference_sums (k : ℕ) :
    (∑ i, p.referenceTop U x i ^ k) + ∑ i, p.laterB U x i ^ k = p.savedSums U x k := by
  let g := p.safe.widths.geom U
  let T (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) := (fittedNode f U i (g.savedEntry x i v))^k
  change _ = ∑ i : Fin (a.tail.length+1), ∑ v, T i v
  rw [Fin.sum_univ_succ]
  congr 1
  let z := fun q : Σ i : Fin a.tail.length, Fin (laterDim a i) => (p.referenceLater U x q.1 q.2)^k
  have h := Equiv.sum_comp (byBlock a) z
  rw [Fintype.sum_sigma] at h
  apply h.trans
  apply sum_congr rfl
  intro i _
  exact Equiv.sum_comp (finCongr (suffix_size a i)) (T i.succ)

theorem reference_height :
    let g := p.safe.widths.geom U
    Real.exp (-(a.x:ℝ) * ∑ i, Outlier.replace (p.frameRad U x) (g.frameI x) i) =
      (∏ i : Fin (N a), ‖(p.referenceTop U x i ^ a.x)⁻¹‖) := by
  intro g
  rw [Finset.mul_sum,Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [← p.frame_reference U x i,norm_inv,norm_pow,Shift.node,Complex.norm_exp,
    neg_mul,Real.exp_neg,Real.exp_nat_mul]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    mul_zero,zero_mul,sub_zero,add_zero]
  rfl

theorem reference_product (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a) :
    p.highReference s.U x * p.savedTrace s.U x =
      (∏ i : Fin (N a), ‖(p.referenceTop s.U x i ^ a.x)⁻¹‖) *
      ‖ExteriorProduct.powerTerm s p.safe.widths x‖ := by
  rw [highReference,topWeight,mul_assoc,reference_height]
  congr 1
  rw [rawProduct,savedTrace,powerTerm,norm_prod]
  simp_rw [norm_pow]
  refine Eq.trans ?_ (powers_product a f (p.savedSums s.U x))
  congr 1
  apply prod_congr rfl
  intro k _
  simp_rw [p.frame_reference s.U x]
  rw [p.reference_sums s.U x k]

#print axioms powers_product
#print axioms reference_sums
#print axioms reference_height
#print axioms reference_product
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
