import FittedCore

/-! An arbitrary central accuracy from the original slice formula. Increase
the exponential-moment parameter before selecting the sample. -/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Torus.Iterated.Fitted
open Tilt Tilt.Growth Tilt.Sweep Shift WindowLaw PhaseSum Compact.Slice
variable {a : Sample} {B X K : ℝ} {Ω : Type} [MeasureSpace Ω] {F : Ω → ℂ} {C : Set Ω}


theorem amplified_difference (hK : 1 ≤ K) (z : ℂ) :
    K*‖Complex.exp z - 1‖ ≤ 3 * Real.exp (100001*K*‖z‖) := by
  have p : 0 < K := by linarith
  let x := ‖z‖
  have n : 0 ≤ x := norm_nonneg z
  have e := Real.exp_pos x
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) e.le
  have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (K*x)) e.le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at a
  rw [← Real.exp_add] at b
  have c : exp (K*x+x) ≤ exp (100001*K*x) :=
    Real.exp_le_exp.mpr (by linarith only [n,mul_le_mul_of_nonneg_right hK n])
  have d : ‖Complex.exp z-1‖ ≤ 3*(exp x - 1) := Dominance.exp_difference z
  change K * _ ≤ 3 * Real.exp (100001*K*x)
  linarith only [b,c,e,mul_le_mul_of_nonneg_left d p.le,mul_le_mul_of_nonneg_left a p.le]

theorem amplified_integral {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (Z : Y → ℂ) (hK : 1 ≤ K)
    (hi : Integrable (fun y => Complex.exp (Z y)) ν)
    (he : Integrable (fun y => Real.exp (100001*K * ‖Z y‖)) ν)
    (small : (∫ y, Real.exp (100001*K * ‖Z y‖) ∂ν) ≤ 10) :
    K * |(∫ y, Complex.exp (Z y) ∂ν).re - 1| ≤ 30 := by
  have ho : Integrable (fun _ : Y => (1 : ℂ)) ν := integrable_const _
  have hd : Integrable (fun y => ‖Complex.exp (Z y) - 1‖) ν := (hi.sub ho).norm
  have err : (∫ y, K * ‖Complex.exp (Z y) - 1‖ ∂ν) ≤
      ∫ y, 3 * Real.exp (100001*K * ‖Z y‖) ∂ν :=
    integral_mono (hd.const_mul K) (he.const_mul (3 : ℝ))
      (fun y => amplified_difference hK (Z y))
  rw [integral_const_mul,integral_const_mul] at err
  have b := norm_integral_le_integral_norm (μ := ν) (fun y => Complex.exp (Z y) - 1)
  rw [integral_sub hi ho,show (∫ _y : Y, (1:ℂ) ∂ν) = 1 by simp] at b
  have d := Complex.abs_re_le_norm ((∫ y, Complex.exp (Z y) ∂ν)-1)
  rw [Complex.sub_re,Complex.one_re] at d
  exact ((mul_le_mul_of_nonneg_left (d.trans b) (by linarith : 0 ≤ K)).trans err).trans
    (by linarith only [small])

theorem Formula.approx (h : Formula a B F C X) (hb : 0 < B) (hx : 0 ≤ X)
    (hK : 1 ≤ K) (sm : Small a (K*B)) :
    K * |(∫ x in C, F x).re - X| ≤ 30 * X := by
  let μ := coordinateLaw (dim a) (first a) h.A h.R
  let Y := coordinateEnvelope (dim a) (first a) h.R
  have laws (i) : Reference (μ i) (Y i) :=
    coordinate_reference _ _ _ _ h.large h.inner h.outer (dim_pos a) i
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (laws i).prob
  have pos := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have pk : 0 < K := by linarith
  have hn : 0 ≤ u a B := by unfold u;positivity
  have hp : 0 ≤ err a (K*B) := by unfold err;positivity
  let e := fun _ : Fin (blocks a) => err a (K*B)
  let p := fun _ : Fin (blocks a) => 2*100001*u a (K*B)+err a (K*B)
  let y := fun (i : Fin (blocks a)) (x : Coord a i) => Y i x + 180
  let s := fun i => centre (μ i) (h.slice i)
  let H := fun _ : Fin (blocks a) => exp 180*180
  have cap : charge e p H ≤ 1/2 :=
    (charge_le (d:=2*100001*u a (K*B)) (K:=exp 180*180)
      (by unfold u;positivity) (by positivity)
      e (fun _ => hp) (fun _ => sm.local_bound)).trans sm.budget
  have shift : 2*100001*u a (K*B) = 2*(100001*K)*u a B := by unfold u;ring
  have cut := sm.local_bound
  rw [shift] at cut
  have test (i) : Bounds (μ i) (s i) (y i) (100001*K) (e i) (p i) (H i) := by
    unfold p
    rw [shift]
    exact centre_bounds (μ i) (h.slice i) (Y i) (by norm_num : (0:ℝ) ≤ 180) hn (by positivity)
      hp cut (h.meas i) (laws i).measurable (laws i).nonneg
      (laws i).integrable (laws i).bound (h.local_error i)
  have res : Residual s y e (100001*K) h.Z := by
    intro x
    have r := mul_le_mul_of_nonneg_left (h.residual x) pk.le
    rw [mul_sum] at r
    simp only [e,y,s,μ,Y,err] at r ⊢
    simpa only [mul_assoc,mul_left_comm,mul_comm] using r
  obtain ⟨hi,t⟩ := full_mgf μ s y e p H (100001*K) h.Z (by positivity) test h.measZ res
  have ie : Integrable (fun x => Complex.exp (h.Z x)) (Measure.pi μ) := by
    apply hi.mono' (Complex.continuous_exp.measurable.comp h.measZ).aestronglyMeasurable
    filter_upwards with x
    exact (Complex.norm_exp_le_exp_norm _).trans
      (exp_le_exp.mpr (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))
  have et : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have a₁ := amplified_integral (Measure.pi μ) h.Z hK ie hi
    (by linarith only [t,exp_le_exp.mpr cap,et])
  rw [h.eq_re,← mul_sub_one,abs_mul,abs_of_nonneg hx]
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left a₁ hx).trans_eq (mul_comm _ _)

#print axioms amplified_difference
#print axioms amplified_integral
#print axioms Formula.approx
end OPAC038.Torus.Iterated.Fitted
