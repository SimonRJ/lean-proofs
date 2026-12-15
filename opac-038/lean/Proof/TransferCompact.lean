import SliceFitted

/-!
# Finite products of compact reference integrals

The indices of Comparison are the sum of block sizes times deletion
counts, the weighted deleted mass, and the full reference mass. Each
generator is one of the actual compact estimates at fitted sizes.
These statements have no contour assumption.
-/

noncomputable section
open MeasureTheory Real
namespace OPAC038.Shift
open Tilt Compact.Slice

inductive CompactComparison (a : Sample) : ℝ → ℝ → ℝ → Prop where
  | common {K : ℝ} (nn : 0 ≤ K) : CompactComparison a 0 K K
  | box {k p m : ℕ} {R t : ℝ} (hk : k ∈ a.fittedPlan.ks)
      (eq : p+m = k) (pos : 1 ≤ m)
      (big : 10^6 ≤ R) (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
      CompactComparison a ((k:ℝ)*m)
        (∫ x in cube p R, Compact.Slice.weight k x * exp (t*(padded k m R x)^2))
        (∫ x in cube k (R/64), Compact.Slice.weight k x)
  | trace {d m : ℕ} {R s t : ℝ}
      (eq : d+1+m = Saddle.startBlock a.M) (pos : 1 ≤ m)
      (near : 9*Saddle.startBlock a.M ≤ 10*(d+1))
      (big : 10^6 ≤ R) (hs : |s| ≤ R*m) (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
      CompactComparison a (((Saddle.startBlock a.M):ℝ)*m)
        (exp (s^2/2) * (∫ v in level d s R, Compact.Slice.weight (Saddle.startBlock a.M) (restorePair (s,v)) *
          exp (t*(padded (Saddle.startBlock a.M) m R (restorePair (s,v)))^2)))
        (∫ v in sectionBox ((Saddle.startBlock a.M)-1) (R/32), Compact.Slice.weight (Saddle.startBlock a.M) (restorePair (0,v)))
  | product {w v X Y A B : ℝ} (h : CompactComparison a w X A)
      (g : CompactComparison a v Y B) : CompactComparison a (w+v) (X*Y) (A*B)
  | add {w X Y A B : ℝ} (h : CompactComparison a w X A)
      (g : CompactComparison a w Y B) : CompactComparison a w (X+Y) (A+B)

variable {a : Sample} {w X A : ℝ}

theorem CompactComparison.estimate (h : CompactComparison a w X A) :
    0 ≤ X ∧ 0 ≤ A ∧ X ≤ exp (4*w)*A := by
  induction h with
  | common nn => exact ⟨nn,nn,by simp⟩
  | box hk eq pos big lo hi =>
    refine ⟨integral_nonneg fun _ => mul_nonneg (Compact.Slice.weight_nonneg _ _) (exp_pos _).le,
      integral_nonneg fun _ => Compact.Slice.weight_nonneg _ _,?_⟩
    rw [← mul_assoc (4:ℝ)]
    exact a.block_box hk eq pos big lo hi
  | trace eq pos near big hs lo hi =>
    refine ⟨mul_nonneg (exp_pos _).le (integral_nonneg fun _ =>
        mul_nonneg (Compact.Slice.weight_nonneg _ _) (exp_pos _).le),
      integral_nonneg fun _ => Compact.Slice.weight_nonneg _ _,?_⟩
    rw [← mul_assoc (4:ℝ)]
    exact a.top_slice eq pos near big hs lo hi
  | product _ _ left right =>
    refine ⟨mul_nonneg left.1 right.1, mul_nonneg left.2.1 right.2.1,?_⟩
    apply (mul_le_mul left.2.2 right.2.2 right.1
      (mul_nonneg (exp_pos _).le left.2.1)).trans
    rw [mul_add, Real.exp_add]
    exact le_of_eq (by ring)
  | add _ _ left right =>
    refine ⟨add_nonneg left.1 right.1,add_nonneg left.2.1 right.2.1,?_⟩
    rw [mul_add]
    exact add_le_add left.2.2 right.2.2

/-- A comparison on a given region requires an upper bound by the
deleted reference and a lower bound for the core by the full reference,
in the same units. Jacobians and the remaining factors must be included. -/
def CompactBridge (a : Sample) (w : ℝ) (actual : ENNReal) (core : ℝ) : Prop :=
  ∃ X A : ℝ, CompactComparison a w X A ∧ actual ≤ ENNReal.ofReal X ∧ A ≤ core

theorem CompactBridge.cap {actual : ENNReal} {core : ℝ} (h : CompactBridge a w actual core) :
    actual ≤ ENNReal.ofReal (exp (4*w)*core) := by
  obtain ⟨X,A,cmp,hx,ha⟩ := h
  exact hx.trans (ENNReal.ofReal_le_ofReal
    (cmp.estimate.2.2.trans (mul_le_mul_of_nonneg_left ha (exp_pos _).le)))

end OPAC038.Shift
