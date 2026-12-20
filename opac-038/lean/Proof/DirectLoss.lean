import OutsideNormalise
import SpinGood
/-!
# The direct pointwise exterior estimate
A deleted configuration may be pulled back with any measurable volume
domination. Only the density on its own tile is tested. The majorants,
integrability, the cost of all unchanged blocks, and summation are derived.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Compact.Slice
variable {Ω : Type} [MeasureSpace Ω] {a : Sample} {J : Deleted a}
variable {S : Set (Coord a (first a))} {R c : ℝ} {F : Ω → ℂ} {s : Set Ω}

def Loss (a : Sample) (J : Deleted a) (S : Set (Coord a (first a)))
    (R c : ℝ) (F : Ω → ℂ) (s : Set Ω) : Prop :=
  MeasurableSet s ∧
    ∃ (Y : Type) (_mY : MeasurableSpace Y) (μ : Measure Y) (_hp : IsProbabilityMeasure μ)
      (E : Fin (blocks a) → Type) (_mE : ∀ i, MeasurableSpace (E i))
      (πm : (i : Fin (blocks a)) → Measure (E i)) (_sigma : ∀ i, SigmaFinite (πm i))
      (H : (i : Fin (blocks a)) → E i → ℝ) (α : Fin (blocks a) → ℝ)
      (κ : ℝ) (φ : Y × ((i : Fin (blocks a)) → E i) → Ω),
      (∀ i, Block a (a.fittedPlan.ks.get i) (removed (a:=a) J i) (πm i) (H i) (α i)) ∧
      (∀ i, Baseline a S R i (α i)) ∧ 0 < κ ∧
      AEMeasurable φ (μ.prod (Measure.pi πm)) ∧
      volume.restrict s ≤ ENNReal.ofReal κ • Measure.map φ (μ.prod (Measure.pi πm)) ∧
      ∀ᵐ y ∂(μ.prod (Measure.pi πm)),
        φ y ∈ s → κ * ‖F (φ y)‖ ≤
          exp (-(11/2)*Iterated.price (a:=a) J) * (c * ∏ i, H i (y.2 i))

def major (a : Sample) (J : Deleted a) (F : Ω → ℂ) (s : Set Ω) (z : Ω) : ℝ :=
  s.indicator (fun w => exp (6 * Iterated.price (a:=a) J) * ‖F w‖) z

theorem bill {w M c : ℝ} {b : ℕ} (hm : 0 ≤ M) (hc : 0 ≤ c)
    (h : exp (w/2)*180^b ≤ exp w) :
    exp (6*w)*(exp (-(11/2)*w)*(c*M)) ≤ exp w*((c/180^b)*M) := by
  rw [← mul_assoc,← exp_add,show 6*w + -(11/2)*w = w/2 by ring]
  calc
    _ = exp (w/2)*180^b*((c/180^b)*M) := by
      rw [mul_assoc (exp _),← mul_assoc (180^b:ℝ),mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem Loss.source (h : Loss a J S R c F s) (hc : 0 ≤ c) (hf : Measurable F)
    (hj : J ∈ Labels.choices (Labels.Label a.fittedPlan.ks)) :
    SourceTile a J S R c (major a J F s) := by
  obtain ⟨hs,Y,mY,μ,hp,E,mE,πm,sig,H,α,κ,φ,bl,bas,hκ,map,cover,test⟩ := h
  letI := mY
  letI := hp
  letI := mE
  letI := sig
  refine ⟨s,hs,fun z hz => Set.indicator_of_not_mem hz _,?_,
    (measurable_const.mul hf.norm).indicator hs,Y,mY,μ,hp,E,mE,πm,sig,H,α,κ,φ,
    bl,bas,hκ,map,cover,?_⟩
  · intro z
    unfold major
    by_cases v : z ∈ s
    · rw [Set.indicator_of_mem v]
      positivity
    rw [Set.indicator_of_not_mem v]
  filter_upwards [test] with y hy
  have pos : 0 ≤ ∏ i, H i (y.2 i) :=
    prod_nonneg (fun i _ => ((bl i).control (List.get_mem _ _)).nn _)
  unfold major
  by_cases z : φ y ∈ s
  · rw [Set.indicator_of_mem z,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hy z) (exp_pos _).le).trans
      (bill pos hc (moment_overhead hj))
  rw [Set.indicator_of_not_mem z,mul_zero]
  positivity

theorem exterior_of_loss {C : Set Ω} (big : 10^6 ≤ R) (hc : 0 ≤ c)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) R)
    (hf : Measurable F) (tiles : Deleted a → Set Ω)
    (loss : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), Loss a J S R c F (tiles J))
    (cover : ∀ᵐ z, z ∈ Cᶜ → ∃ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), z ∈ tiles J) :
    Nonempty (Exterior a F C (c * partitionProduct a S R)) := by
  have h := fun J hj => ((loss J hj).source hc hf hj).tile big hc inner outer
  refine ⟨⟨fun J => major a J F (tiles J),fun J hj => (h J hj).bound.1,
    fun J hj => (h J hj).bound.2.1,?_,fun J hj => (h J hj).bound.2.2⟩⟩
  filter_upwards [cover] with z hz
  intro hzc
  obtain ⟨J,hj,v⟩ := hz hzc
  refine ⟨J,hj,?_⟩
  rw [major,Set.indicator_of_mem v,← mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]

theorem tail_of_loss {C : Set Ω} (big : 10^6 ≤ R) (hc : 0 ≤ c)
    (inner : sectionBox (dim a (first a)) (R/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) R)
    (hm : MeasurableSet C) (hf : Measurable F) (hi : Integrable F)
    (tiles : Deleted a → Set Ω)
    (loss : ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), Loss a J S R c F (tiles J))
    (cover : ∀ᵐ z, z ∈ Cᶜ → ∃ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), z ∈ tiles J) :
    (∫ z in Cᶜ, ‖F z‖) ≤ 2/(a.M : ℝ)^2 * (c * partitionProduct a S R) := by
  obtain ⟨h⟩ := exterior_of_loss big hc inner outer hf tiles loss cover
  exact h.bound hm hi (mul_nonneg hc (partition_pos a S R big inner outer).le)

#print axioms Loss.source
#print axioms exterior_of_loss
#print axioms tail_of_loss
end OPAC038.Torus.Iterated.Fitted.Outside
