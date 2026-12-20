import QuantRateRadialConvertBase
import QuantRateExteriorDriftSum

/-! Reindex both the radial first variation and the exact difference
of two radial traces on the same deleted labels and active powers.
Every inactive frequency vanishes, including the singleton when its
only occurrence has already been removed. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Tilt.Growth Coupled
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem active_low_sum (reg : Sweep.Regular (index a.u) a.M f) (F : ℕ → ℝ)
    (zero : ∀ k, Sweep.cycles f k = 0 → F k = 0) :
    (∑ i ∈ range (standard a.M), F (i+1)) =
      ∑ k : ↥(powers a f), if standard a.M < k.val then (0:ℝ) else F k.val := by
  have e : (∑ i ∈ range (standard a.M), F (i+1)) =
      ∑ k ∈ Ico 1 (standard a.M + 1), F k := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    simp only [add_comm 1]
  rw [e,sum_coe_sort (powers a f) (fun k => if standard a.M < k then (0:ℝ) else F k)]
  simp_rw [← ite_not (standard a.M < _),not_lt]
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro k hk
    obtain ⟨h,d⟩ := mem_filter.mp hk
    exact mem_Ico.mpr ⟨((powers_iff reg k).mp h).1,Nat.lt_succ_of_le d⟩
  · intro k hk hn
    rw [mem_filter,powers_iff reg] at hn
    rw [mem_Ico] at hk
    exact zero _ (by omega)

theorem deleted_sum (a : Sample) (J : Deleted a) (F : NameAt a → ℝ) :
    (∑ i ∈ physicalDeleted a J, F (physicalLabel a i)) = ∑ q ∈ J, F q := by
  have h : (physicalDeleted a J).image (physicalEquiv a) = J := by
    ext q
    constructor
    · intro hq
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hk).2
    · intro hq
      obtain ⟨k,rfl⟩ := (physicalEquiv a).surjective q
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩
  exact (sum_image (f:=F) (physicalEquiv a).injective.injOn).symm.trans
    (congrArg (fun I => ∑ q ∈ I, F q) h)

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def radialUnit (l : NameAt a) (k : ℕ) :=
  (Sweep.cycles f k:ℝ) * ((exp (-(k:ℝ)*p.labelExponent U x l) -
    exp (-(k:ℝ)*p.savedExponent U x l)) *
    (Damping.radial (p.physicalRadius U x) (p.physicalAngle U x) k +
      Damping.radial (p.savedRadius U x) (0 : T (WindowLaw.rank a.row)) k)) /
    ‖p.savedSums U x k‖^2 / 2

theorem saved_node_norm (i : Fin (WindowLaw.rank a.row)) :
    ‖Damping.node (p.savedRadius U x) 0 i‖ = exp (-p.savedExponent U x (physicalLabel a i)) := by
  rw [p.saved_node,savedPhysicalNode]
  rw [norm_mul,p.phase_unit,one_mul]
  exact p.replaced_norm U x (physicalLabel a i)

theorem radial_label_eq (reg : Sweep.Regular (index a.u) a.M f)
    (i : Fin (WindowLaw.rank a.row)) :
    Pairs.radialLabel (p.physicalRadius U x) (p.savedRadius U x)
      (p.physicalAngle U x) (0 : T (WindowLaw.rank a.row)) f (standard a.M) i / 2 =
      ∑ k : ↥(powers a f), if standard a.M < k.val then (0:ℝ) else
        p.radialUnit U x (physicalLabel a i) k.val := by
  rw [← active_low_sum reg (p.radialUnit U x (physicalLabel a i))
    (by intro k hk; simp [radialUnit,hk]),Pairs.radialLabel,sum_div]
  apply sum_congr rfl
  intro j _
  have q : ‖Damping.node (p.physicalRadius U x) (p.physicalAngle U x) i‖ =
      exp (-p.labelExponent U x (physicalLabel a i)) := p.physicalNode_norm U x i
  rw [radialUnit,p.saved_power_norm,p.saved_node_norm,q,← Real.exp_nat_mul,← Real.exp_nat_mul,
    mul_neg,mul_neg]
  simp only [neg_mul]

theorem radial_change_eq (reg : Sweep.Regular (index a.u) a.M f) :
    p.radialChange U x / 2 = ∑ l ∈ (p.safe.widths.geom U).deleted x,
      ∑ k : ↥(powers a f), if standard a.M < k.val then (0:ℝ) else p.radialUnit U x l k.val := by
  rw [radialChange,sum_div,← deleted_sum a _ (fun l =>
    ∑ k : ↥(powers a f), if standard a.M < k.val then (0:ℝ) else p.radialUnit U x l k.val)]
  exact sum_congr rfl fun i _ => p.radial_label_eq U x reg i

private theorem pref_cancel {D : ℝ} (hd : 0 < D) (c u A B v k E : ℝ) :
    c*(u*A)/B/2 + v*(c*k*E/D) =
      c*(u*(D*A/(2*B))+k*v*E)/D := by
  by_cases b : B = 0
  · rw [b]; simp;ring
  · field_simp
    ring

theorem radial_eq (_hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    p.radialChange U x / 2 +
      (∑ l ∈ (p.safe.widths.geom U).deleted x, p.radialShift U x l * driftPower a f l.1) =
      ∑ l ∈ (p.safe.widths.geom U).deleted x, ∑ k : ↥(powers a f),
        if standard a.M < k.val then (0:ℝ) else p.radialTerm U x l k := by
  rw [p.radial_change_eq U x reg,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [driftPower,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : standard a.M < k.val
  · simp [hk]
  · simp only [if_neg hk,radialTerm,radialUnit,ratioPref]
    exact pref_cancel (physical_aligned_pos k) _ _ _ _ _ _ _

#print axioms active_low_sum
#print axioms radial_label_eq
#print axioms radial_change_eq
#print axioms radial_eq
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
