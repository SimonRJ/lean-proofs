import OutsidePush

/-!
# Deleted-angle balance relative to the retained mean

For fixed deleted angles, the clipped pivot differs from the retained
mean by a unique scalar shift as long as the retained coordinates are
inside the linear clipping region. The shift needs no Jacobian because
it is determined before integrating the free slice variables.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {d p m : ℕ} {b t R v : ℝ}

def deletedSum (b : ℝ) (Y : T m) (x : ℝ) :=
  ∑ i, Clipped.psi b (Mollify.pick Y i + x)

def equilibrium (p : ℕ) (b : ℝ) (Y : T m) (x : ℝ) :=
  (p:ℝ) * x + deletedSum b Y x

theorem deletedSum_le (h : Clipped.Cut b) (Y : T m) (x : ℝ) :
    |deletedSum b Y x| ≤ (m:ℝ) * b := by
  unfold deletedSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := univ) (fun i _ => Clipped.cap h (Mollify.pick Y i + x)))

theorem equilibrium_strict (h : Clipped.Cut b) (few : m < p) (Y : T m) :
    StrictMono (equilibrium p b Y) := by
  intro x y hxy
  have slope : ∀ i, -(y-x) ≤
      Clipped.psi b (Mollify.pick Y i+y) - Clipped.psi b (Mollify.pick Y i+x) := by
    intro i
    have w := Clipped.psi_change h (Mollify.pick Y i+y) (Mollify.pick Y i+x)
    rw [add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr hxy.le)] at w
    exact (abs_le.mp w).1
  have z := sum_le_sum (s:=univ) (fun i _ => slope i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  have f : (m:ℝ) < p := by exact_mod_cast few
  unfold equilibrium deletedSum
  linarith only [z,mul_pos (sub_pos.mpr f) (sub_pos.mpr hxy)]

theorem shift_exists (h : Clipped.Cut b) (few : m < p) (Y : T m) :
    ∃ x, equilibrium p b Y x = 0 := by
  have c : Continuous (equilibrium p b Y) :=
    (continuous_const.mul continuous_id').add
      (continuous_finset_sum _ fun _ _ => (Clipped.psi_cont h).comp
        (continuous_const.add continuous_id'))
  have f : (m:ℝ) < p := by exact_mod_cast few
  have bounds : (0:ℝ) ∈ Set.Icc (equilibrium p b Y (-b)) (equilibrium p b Y b) := by
    have a := (abs_le.mp (deletedSum_le h Y (-b))).2
    have z := (abs_le.mp (deletedSum_le h Y b)).1
    unfold equilibrium
    constructor <;> linarith only [a,z,mul_lt_mul_of_pos_right f h.pos]
  obtain ⟨x,_,eq⟩ := intermediate_value_Icc (neg_le_self h.pos.le) c.continuousOn bounds
  exact ⟨x,eq⟩

def offset (h : Clipped.Cut b) (few : m < p) (Y : T m) :=
  (shift_exists h few Y).choose

theorem offset_spec (h : Clipped.Cut b) (few : m < p) (Y : T m) :
    equilibrium p b Y (offset h few Y) = 0 :=
  (shift_exists h few Y).choose_spec

theorem offset_unique (h : Clipped.Cut b) (few : m < p) {Y : T m} {x : ℝ}
    (eq : equilibrium p b Y x = 0) : x = offset h few Y :=
  (equilibrium_strict h few Y).injective (eq.trans (offset_spec h few Y).symm)

theorem offset_measurable (h : Clipped.Cut b) (few : m < p) :
    Measurable (offset h few) := by
  refine measurable_of_Iio fun x => ?_
  have c : Measurable (fun Y : T m => equilibrium p b Y x) :=
    measurable_const.add (Finset.measurable_sum _ fun i _ =>
      (Clipped.psi_cont h).measurable.comp
        (((measurable_pi_apply i).comp Mollify.pick_meas).add_const _))
  have s : offset h few ⁻¹' Set.Iio x = {Y | 0 < equilibrium p b Y x} := by
    ext Y
    change offset h few Y < x ↔ 0 < equilibrium p b Y x
    rw [← (equilibrium_strict h few Y).lt_iff_lt,offset_spec]
  rw [s]
  exact measurableSet_lt measurable_const c

def clipAngle (t : ℝ) (h : Clipped.Cut b) (few : m < p) (i : Fin m) (Y : T m) :=
  Clipped.psi b (Mollify.pick Y i + offset h few Y) / t

theorem clipped_trace_eq (t : ℝ) (h : Clipped.Cut b) (few : m < p) (Y : T m) :
    deletedTrace (clipAngle t h few) Y = (p:ℝ) * offset h few Y / t := by
  unfold deletedTrace clipAngle
  rw [← Finset.sum_div,← neg_div]
  have eq := offset_spec h few Y
  unfold equilibrium deletedSum at eq
  congr 1
  linarith only [eq]

theorem balanced_slice {a : Sample}
    (ht : 0 < t) (h : Clipped.Cut (t*R)) (few : m < d+1)
    (eq : d+1+m = top a) (pos : 1 ≤ m)
    (near : 9*top a ≤ 10*(d+1)) (big : 10^6 ≤ R)
    (lo : 0 ≤ v) (hi : v ≤ 1/2304) :
    Control a ((top a:ℝ)*m) (sliceMass (top a) R) ((volume : Measure (T m)).prod volume)
      (fun y : T m × Vector d => slice (top a) d m R v
        (((d+1:ℕ):ℝ) * offset h few y.1 / t) y.2) := by
  simp_rw [← clipped_trace_eq t h few]
  refine clipped_slice (clipAngle t h few) ?_ ?_ eq pos near big lo hi
  · intro i
    exact ((Clipped.psi_cont h).measurable.comp
      (((measurable_pi_apply i).comp Mollify.pick_meas).add (offset_measurable h few))).div_const t
  · intro i Y
    rw [clipAngle,abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm R t]
    exact Clipped.cap h _

open Stage.Volume Compact.Slice
variable {k : ℕ}

theorem restore_offset (t : ℝ) (h : Clipped.Cut b) (few : m < d+1) (Y : T m)
    (x : Vector d) (i : Fin (d+1)) :
    restorePair (0,x) i + offset h few Y / t =
    restorePair (deletedTrace (clipAngle t h few) Y,x) i := by
  rw [clipped_trace_eq]
  have hd : (d:ℝ) + 1 ≠ 0 := by positivity
  have eq : ((d+1:ℕ):ℝ) * offset h few Y / t / ((d:ℝ)+1) = offset h few Y / t := by
    rw [Nat.cast_add,Nat.cast_one,div_right_comm,mul_div_cancel_left₀ _ hd]
  cases i using Fin.cases with
  | zero =>
    simp only [restorePair_zero,zero_div,eq]
    ring
  | succ i => simp only [restorePair_succ,zero_div,add_zero,eq]

def shiftedPivot (t : ℝ) (h : Clipped.Cut b) (few : m < d+1) (z : Raw d m) : UnitAddCircle :=
  spin t (z.1,z.2.2) - ↑(offset h few z.2.1)

theorem injectTop_formula (e : Fin k ≃ Fin (d+1) ⊕ Fin m) (ht : 0 < t)
    (h : Clipped.Cut b) (few : m < d+1) (z : Raw d m) :
    injectTop e t z =
    join e ((fun i => ↑(t * restorePair (deletedTrace (clipAngle t h few) z.2.1,z.2.2) i) +
      shiftedPivot t h few z),
      fun i => ↑(Mollify.pick z.2.1 i + offset h few z.2.1) + shiftedPivot t h few z) := by
  rw [injectTop,retained_eq]
  apply congrArg (join e)
  refine Prod.ext ?_ ?_
  · funext i
    simp only [centred,Clipped.turns,shiftedPivot,restore_stretch,← restore_offset,
      mul_add,mul_div_cancel₀ _ ht.ne',AddCircle.coe_add]
    abel
  · funext i
    have w : (↑(Mollify.pick z.2.1 i) : UnitAddCircle) = z.2.1 i :=
      congrFun (Mollify.picked _) i
    simp only [Pi.add_apply,shiftedPivot,AddCircle.coe_add,w]
    abel

/-- In the linear region the retained and deleted coordinates are
exactly balanced about the resulting pivot, without an error term. -/
theorem restored_balance (ht : 0 < t) (h : Clipped.Cut (t*R)) (few : m < d+1)
    (Y : T m) (x : Vector d)
    (inside : x ∈ level d (deletedTrace (clipAngle t h few) Y) R) :
    (∑ i, Clipped.psi (t*R)
      (t * restorePair (deletedTrace (clipAngle t h few) Y,x) i)) +
      deletedSum (t*R) Y (offset h few Y) = 0 := by
  have bound := cube_iff.mp inside
  have id : ∀ i, Clipped.psi (t*R)
      (t * restorePair (deletedTrace (clipAngle t h few) Y,x) i) =
      t * restorePair (deletedTrace (clipAngle t h few) Y,x) i := by
    intro i
    apply Clipped.local_eq h
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (bound i) ht.le
  simp_rw [id]
  rw [← mul_sum,sum_restorePair]
  simp only [clipped_trace_eq]
  rw [mul_div_cancel₀ _ ht.ne']
  exact offset_spec h few Y

#print axioms restore_offset
#print axioms injectTop_formula
#print axioms restored_balance

#print axioms equilibrium_strict
#print axioms offset_unique
#print axioms offset_measurable
#print axioms clipped_trace_eq
#print axioms balanced_slice
end OPAC038.Torus.Iterated.Fitted.Outside
