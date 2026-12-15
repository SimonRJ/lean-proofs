import CompactPhaseLaw
import KernelTransfer
import ShiftLength

/-!
# The product law at the actual fitted dimensions

On the cofinal samples, a fixed multiple of the step on each centred slice
and a fixed multiple of its square on each unsigned error suffice, with no
assumption on moments, normalising constants or a smallness threshold.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Torus.Iterated.Fitted
open Tilt Tilt.Growth Tilt.Sweep Shift WindowLaw PhaseSum Compact.Slice
variable (a : Sample)
abbrev blocks := a.fittedPlan.ks.length
def first : Fin (blocks a) := ⟨0,by
  change 0 < a.ks.length
  simp [Sample.ks]⟩
def dim (i : Fin (blocks a)) :=
  a.fittedPlan.ks.get i - if i = first a then 1 else 0

theorem dim_top : dim a (first a) + 1 = Saddle.startBlock a.M := by
  have h := a.all_large (k:=Saddle.startBlock a.M) List.mem_cons_self
  rw [dim,if_pos rfl]
  change Saddle.startBlock a.M - 1 + 1 = _
  omega

theorem dim_pos (i : Fin (blocks a)) (h : i ≠ first a) : 1 ≤ dim a i := by
  rw [dim,if_neg h,Nat.sub_zero]
  exact le_trans (by norm_num : 1 ≤ 16) (a.all_large (List.get_mem _ _))

abbrev Coord (i : Fin (blocks a)) := Fin (dim a i) → ℝ
abbrev Product := (i : Fin (blocks a)) → Coord a i

def u (B : ℝ) := B * step a.M
def err (B : ℝ) := B * step a.M ^ 2

structure Small (B : ℝ) : Prop where
  local_bound : 2*100001*u a B+err a B ≤ 1/3
  budget :
    (7*(∑ _ : Fin (blocks a), err a B) + 18*(blocks a : ℝ)*(2*100001*u a B)^2)
      *(exp 180*180) ≤ 1/2

theorem eventually_small (B : ℝ) (hb : 0 < B) :
    ∃ q : ℕ, ∀ a : Sample, q ≤ a.u → Small a B := by
  let c := 3 * (2*100001*B+B)
  let d := 2*(7*B+18*(2*100001*B)^2)*(exp 180*180)
  have cp : 0 < c := by unfold c; positivity
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨q,hq⟩ := block_square_small
    (show 0 < min (1/c^2) (1/d) from lt_min (by positivity) (by positivity))
  refine ⟨q,?_⟩
  intro b h
  have bound : (blocks b:ℝ)*(step b.M)^2 < min (1/c^2) (1/d) :=
    hq _ _ _ h b.S.toSampling _ b.g (Saddle.analyticHeights b.h b.S.toSampling b.g)
  obtain ⟨t,w⟩ := lt_min_iff.mp bound
  have len : (1:ℝ) ≤ blocks b := by exact_mod_cast (show 1 ≤ blocks b from Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (first b).isLt))
  have v : step b.M^2 < 1/c^2 :=
    lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg _) len) t
  have v1 : step b.M * c < 1 := by
    rw [lt_div_iff₀ (by positivity),← mul_pow] at v
    nlinarith only [v,sq_nonneg (step b.M*c-1)]
  have upper : step b.M ≤ 1 := by
    have p := step_small (Saddle.initial b.h) b.S.toSampling
    linarith only [p.2]
  have pos := (step_small (Saddle.initial b.h) b.S.toSampling).1
  refine ⟨?_,?_⟩
  · unfold c at v1
    unfold u err
    linarith only [v1,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left upper pos.le) hb.le]
  · rw [lt_div_iff₀ dp] at w
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold d at w
    unfold u err
    linarith only [w]

variable {Ω : Type} [MeasureSpace Ω]
/-- The unknowns here are the local slices, residual and actual pushforward.
    The distribution itself is prescribed by the block list and the trace. -/
structure Formula (B : ℝ) (F : Ω → ℂ) (C : Set Ω) (X : ℝ) where
  R : ℝ
  large : 10^6 ≤ R
  A : Set (Coord a (first a))
  inner : sectionBox (dim a (first a)) (R/32) ⊆ A
  outer : A ⊆ sectionBox (dim a (first a)) R
  slice : (i : Fin (blocks a)) → Coord a i → ℂ
  Z : Product a → ℂ
  meas : ∀ i, Measurable (slice i)
  measZ : Measurable Z
  local_error : ∀ i x, ‖slice i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) R i x
  residual : ∀ x, 100001 * ‖Z x - ∑ i,
      centre (coordinateLaw (dim a) (first a) A R i) (slice i) (x i)‖ ≤
      ∑ i, err a B * (coordinateEnvelope (dim a) (first a) R i (x i) + 180)
  eq_re : (∫ x in C, F x).re =
      X * (∫ x, Complex.exp (Z x) ∂Measure.pi (coordinateLaw (dim a) (first a) A R)).re
  eq_norm : (∫ x in C, ‖F x‖) =
      X * (∫ x, ‖Complex.exp (Z x)‖ ∂Measure.pi (coordinateLaw (dim a) (first a) A R))

variable {a} {B X : ℝ} {F : Ω → ℂ} {C : Set Ω}

def Formula.central (h : Formula a B F C X) (hb : 0 < B) (sm : Small a B) :
    Central F C X := by
  let μ := coordinateLaw (dim a) (first a) h.A h.R
  let Y := coordinateEnvelope (dim a) (first a) h.R
  have laws (i) : Reference (μ i) (Y i) :=
    coordinate_reference _ _ _ _ h.large h.inner h.outer (dim_pos a) i
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (laws i).prob
  have pos := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have hn : 0 ≤ u a B := by unfold u;positivity
  have hp : 0 ≤ err a B := by unfold err;positivity
  let e := fun _ : Fin (blocks a) => err a B
  let p := fun _ : Fin (blocks a) => 2*100001*u a B+err a B
  let y := fun (i : Fin (blocks a)) (x : Coord a i) => Y i x + 180
  let s := fun i => centre (μ i) (h.slice i)
  let K := fun _ : Fin (blocks a) => exp 180*180
  have cap : charge e p K ≤ 1/2 :=
    (charge_le (d:=2*100001*u a B) (K:=exp 180*180) (by positivity) (by positivity)
      e (fun _ => hp) (fun _ => sm.local_bound)).trans sm.budget
  have test (i) : Bounds (μ i) (s i) (y i) 100001 (e i) (p i) (K i) :=
    centre_bounds (μ i) (h.slice i) (Y i) (by norm_num : (0:ℝ) ≤ 180) hn (by norm_num)
      hp sm.local_bound (h.meas i) (laws i).measurable (laws i).nonneg
      (laws i).integrable (laws i).bound (h.local_error i)
  obtain ⟨hi,t⟩ := full_mgf μ s y e p K 100001 h.Z (by norm_num) test h.measZ h.residual
  have ie : Integrable (fun x => Complex.exp (h.Z x)) (Measure.pi μ) := by
    apply hi.mono' (Complex.continuous_exp.measurable.comp h.measZ).aestronglyMeasurable
    filter_upwards with x
    exact (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by linarith only [norm_nonneg (h.Z x)]))
  have et : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  exact ⟨Product a,inferInstance,Measure.pi μ,inferInstance,h.Z,ie,hi,
    by linarith only [t,exp_le_exp.mpr cap,et],h.eq_re,h.eq_norm⟩

end OPAC038.Torus.Iterated.Fitted
