import FittedSafe

/-! Real coordinates of the padded list in each physical block. The first
block uses the chosen centre, the other angles are relative already. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Clipped
variable {a : Sample} {R C : ℝ}

namespace Geometry
variable (g : Geometry a) (x : Circles a)

def scaledEntry : (i : Index a) → Fin (a.fittedPlan.ks.get i) → ℝ :=
  Fin.cons (α := fun i : Fin (a.tail.length+1) => Fin (a.fittedPlan.ks.get i) → ℝ)
    (fun v => g.D.relative (x (first a)) (Fin.cast (dim_top a).symm v) / g.t)
    (fun i v => rel (x i.succ (Fin.cast (suffix_size a i).symm v)) / g.s i)

def savedEntry (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) : ℂ :=
  if v ∈ deletedIn a (g.deleted x) i then 0 else (g.scaledEntry x i v : ℂ)

theorem kept_bound (i : Index a) (v : Fin (a.fittedPlan.ks.get i))
    (hv : v ∉ deletedIn a (g.deleted x) i) : |g.scaledEntry x i v| < g.L := by
  have ne : (⟨i,v⟩ : NameAt a) ∉ g.deleted x := fun t => hv (mem_filter.mpr ⟨mem_univ _,t⟩)
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    let k := Fin.cast (dim_top a).symm v
    have hn : topKey a k ∉ g.deleted x := by simpa [topKey,k,first] using ne
    have h := ((top_kept_iff g.D g.radii (pack a x) (J:=g.deleted x) rfl k).mp hn).2
    rw [pack_apply,g.db] at h
    change |rel (x (first a) k-g.D.centre (x (first a))) / g.t| < g.L
    rw [abs_div,abs_of_pos g.ht,div_lt_iff₀ g.ht,abs_rel,← dist_eq_norm,mul_comm g.L]
    exact h
  | succ i =>
    have h := (suffix_kept_iff g.D g.radii (pack a x) (J:=g.deleted x) rfl i v).mp ne
    rw [suffixIndex,pack_later,radii,scales,Equiv.apply_symm_apply,dist_zero_right] at h
    rw [scaledEntry,Fin.cons_succ,abs_div,abs_of_pos (g.hs i),div_lt_iff₀ (g.hs i),
      abs_rel,mul_comm g.L]
    exact h

theorem saved_bound (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) :
    ‖g.savedEntry x i v‖ ≤ g.L := by
  rw [savedEntry]
  split
  · rw [norm_zero]; linarith only [g.large]
  · rename_i h
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (g.kept_bound x i v h).le

theorem small_coeff (hc : 0 < C) (sm : Small a (chargeConstant C)) :
    C * step a.M ≤ 1/4608 := by
  have ub := sm.local_bound
  have re : 0 ≤ err a (chargeConstant C) :=
    mul_nonneg (charge_pos hc).le (sq_nonneg _)
  unfold Fitted.u chargeConstant at ub
  unfold chargeConstant at re
  have q : (2:ℝ)*100001*(500000*1152*C*step a.M) ≤ 1/3 :=
    (le_add_of_nonneg_right re).trans ub
  let K : ℝ := 2*100001*(500000*1152)
  apply le_of_mul_le_mul_left _ (show 0 < K by unfold K; norm_num)
  calc
    _ = (2:ℝ)*100001*(500000*1152*C*step a.M) := by unfold K; ring
    _ ≤ 1/3 := q
    _ ≤ _ := by unfold K; norm_num

theorem all_fluct : 0 ≤ g.fluctTotal x :=
  sum_nonneg fun i _ => (g.records x i).fluct_nn

theorem fluct_coeff (hc : 0 < C) (sm : Small a (chargeConstant C)) (v : ℝ) (hv : 0 ≤ v) :
    C * step a.M * v ≤ v/4608 :=
  (mul_le_mul_of_nonneg_right (small_coeff hc sm) hv).trans_eq (by ring)

#print axioms kept_bound
#print axioms saved_bound
#print axioms small_coeff
end Geometry
end OPAC038.Torus.Iterated.Fitted.Outside

