import BlockCoordinates

/-!
# From one pointwise density identity to both compact integrals
A single identity on the open coordinate box suffices. Integrability
of the candidate weighted exponential is a consequence of the local
estimates and the numerical budget. The boundary carries no mass.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted
open Compact.Slice Shift WindowLaw PhaseSum Stage.ClippedProduct Stage.Volume Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable (a : Sample)
abbrev topDim := dim a (first a)
abbrev Angles := Input (topDim a + 1) (tail a)
theorem rank_eq : rank a.row = topDim a + 1 + tail a := by
  rw [topDim,dim_top]
  exact split_rank a

structure LocalLog (B L : ℝ) (A : Set (Coord a (first a))) where
  large : 10^6 ≤ L
  slice : (i : Fin (blocks a)) → Coord a i → ℂ
  Z : Product a → ℂ
  meas : ∀ i, Measurable (slice i)
  measZ : Measurable Z
  local_error : ∀ i x, ‖slice i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) L i x
  residual : ∀ x, 100001 * ‖Z x - ∑ i,
      centre (coordinateLaw (dim a) (first a) A L i) (slice i) (x i)‖ ≤
      ∑ i, err a B * (coordinateEnvelope (dim a) (first a) L i (x i) + 180)

variable {a} {B L : ℝ} {A : Set (Coord a (first a))}

def LocalLog.value (h : LocalLog a B L A) (x : Product a) :=
   jointWeight a x • Complex.exp (h.Z x)

theorem LocalLog.integrable (h : LocalLog a B L A) (hb : 0 < B) (sm : Small a B)
    (inner : sectionBox (topDim a) (L/32) ⊆ A)
    (outer : A ⊆ sectionBox (topDim a) L) :
    IntegrableOn h.value (region a A L) := by
  have hp := (Tilt.Growth.step_small (Tilt.Saddle.initial a.h) a.S.toSampling).1
  have hu : 0 ≤ u a B := by unfold u; positivity
  have he : 0 ≤ err a B := by unfold err; positivity
  have p := (core_from_blocks (dim a) (first a) A L h.large inner outer (dim_pos a)
    h.slice (fun _ => err a B) (u a B) h.Z hu (fun _ => he) (fun _ => sm.local_bound)
    h.meas h.local_error h.measZ h.residual sm.budget).1
  have eq := block_integral a A L h.large inner outer (fun x => Complex.exp (h.Z x))
  change (∫ x in region a A L, h.value x) = _ at eq
  by_contra hn
  have z := congrArg Complex.re eq
  rw [integral_undef hn, Complex.zero_re, Complex.smul_re,smul_eq_mul] at z
  exact (ne_of_gt (mul_pos (partition_pos a A L h.large inner outer)
    (by linarith only [p]))) z.symm

theorem LocalLog.norm_eq (h : LocalLog a B L A) (x : Product a) :
    ‖h.value x‖ = jointWeight a x * ‖Complex.exp (h.Z x)‖ := by
  have pos : 0 ≤ jointWeight a x := by
    apply prod_nonneg
    intro i _
    unfold blockWeight
    split <;> exact weight_nonneg _ _
  rw [value,norm_smul,Real.norm_eq_abs,abs_of_nonneg pos]

theorem open_ae {j : ℕ} (L : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Compact.Slice.cube j L)), ∀ k, |y k| < L := by
  let V := Set.univ.pi (fun _ : Fin j => Set.Ioo (-L) L)
  have e : (volume : Measure (Fin j → ℝ)).restrict V =
      volume.restrict (Compact.Slice.cube j L) :=
    Measure.restrict_congr_set (Measure.pi_Ioo_ae_eq_pi_Icc
      (μ:=fun _ : Fin j => (volume : Measure ℝ)) (f:=fun _ => -L) (g:=fun _ => L))
  rw [← e]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo) :
    MeasurableSet V)] with y hy
  exact fun k => abs_lt.mpr (hy k (Set.mem_univ _))

theorem integrate_match {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (e : Fin (tail a) ≃ Key (laterDim a)) (mA : MeasurableSet A)
    (g : Product a → G) (hg : IntegrableOn g (region a A L)) (c : ℝ)
    (E : (Fin (tail a) → ℝ) → Coord a (first a) → UnitAddCircle → G)
    (he : ∀ y, (∀ k, |y k| < L) → ∀ x ∈ A, ∀ b, E y x b = c • g ((coords a e).symm (x,y))) :
    (∫ y in Compact.Slice.cube (tail a) L, ∫ x in A, ∫ b, E y x b) =
      c • (∫ z in region a A L, g z) := by
  rw [← coords_integral a e A L g hg, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [open_ae L] with y hy
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mA] with x hx
  rw [show E y x = (fun _ => c • g ((coords a e).symm (x,y))) from funext (he y hy x hx),
    integral_const]
  simp

#print axioms LocalLog.integrable
#print axioms integrate_match
end OPAC038.Torus.Iterated.Fitted
