import RealScaling

/-!
# Identifying the actual scaled domains
The top slice contains the inner trace box and is contained in the
outer trace box. For all the other coordinates we may replace the
strict intervals by the compact cube without changing either integral.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.Volume
open Clipped ClippedProduct Compact.Slice WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {d j : ℕ}

theorem restore_stretch (t : ℝ) (x : R d) (k : Fin (d+1)) :
    restorePair (0,stretch (fun _ => t) x) k = t * restorePair (0,x) k := by
  cases k using Fin.cases with
  | zero => simp [stretch,mul_sum]
  | succ i => simp [stretch]

def traceRegion (D : Input (d+1) j) (t : ℝ) :=
  stretch (fun _ => t) ⁻¹' topDomain D

theorem trace_boxes (D : Input (d+1) j) {t L : ℝ} (ht : 0 < t) (hb : D.b = t * L) :
    sectionBox d (L/32) ⊆ traceRegion D t ∧
    traceRegion D t ⊆ sectionBox d L := by
  constructor
  · intro x hx
    let X := restorePair (0,stretch (fun _ => t) x)
    have sm (k : Fin (d+1)) : |X k| ≤ D.b/32 := by
      dsimp only [X]
      rw [restore_stretch,abs_mul,abs_of_pos ht,hb,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (cube_iff.mp hx k) ht.le
    have h := D.small_source (w:=fun _ => 1) (X:=X) (Y:=0)
      (sum_restorePair _) sm (by intro k; simp)
    exact ⟨h.2.1,h.2.2.1⟩
  · intro x hx
    apply cube_iff.mpr
    intro k
    have v : |restorePair (0,stretch (fun _ => t) x) k| < D.b := hx.2 k
    rw [restore_stretch,abs_mul,abs_of_pos ht,hb] at v
    exact (lt_of_mul_lt_mul_left v ht.le).le

theorem later_cube (s : R j) (hs : ∀ k, 0 < s k) (L : ℝ) :
    (volume : Measure (R j)).restrict
      (stretch s ⁻¹' laterDomain (fun k => s k * L)) =
       volume.restrict (Compact.Slice.cube j L) := by
  have e : stretch s ⁻¹' laterDomain (fun k => s k * L) =
      Set.univ.pi (fun _ : Fin j => Set.Ioo (-L) L) := by
    ext y
    change (∀ k, |s k * y k| < s k * L) ↔ _
    constructor
    · intro h k _
      have v := h k
      rw [abs_mul,abs_of_pos (hs k)] at v
      exact abs_lt.mp (lt_of_mul_lt_mul_left v (hs k).le)
    · intro h k
      rw [abs_mul,abs_of_pos (hs k)]
      exact mul_lt_mul_of_pos_left (abs_lt.mpr (h k (Set.mem_univ _))) (hs k)
  rw [e]
  apply Measure.restrict_congr_set
  exact Measure.pi_Ioo_ae_eq_pi_Icc (μ:=fun _ : Fin j => (volume : Measure ℝ))
    (f:=fun _ => -L) (g:=fun _ => L)

theorem compact_joint (a : Shift.Sample) (f : ℕ → ℕ) (D : Input (d+1) j)
    (eq : rank a.row = d+1+j)
    (L t : ℝ) (s : R j) (ht : 0 < t) (hs : ∀ k, 0 < s k)
    (hb : D.b = t * L) (hw : ∀ k, s k * L ≤ 1/2) :
    let F := Fitted.rawF a f D eq
    let m := ((d:ℝ)+1) * (∏ i, s i) * t^d
    let E := fun (Y : R j) (x : R d) (b : UnitAddCircle) =>
      F (centred (stretch (fun _ => t) x) b,turns (stretch s Y))
    let A := traceRegion D t
    let C := D.core (fun k => s k * L)
    sectionBox d (L/32) ⊆ A ∧ A ⊆ sectionBox d L ∧
    (∫ z in C, F z) = m • (∫ Y in Compact.Slice.cube j L, ∫ x in A, ∫ b, E Y x b) ∧
    (∫ z in C, ‖F z‖) = m • (∫ Y in Compact.Slice.cube j L, ∫ x in A, ∫ b, ‖E Y x b‖) := by
  have e := fitted_joint a f D eq _ hw t s ht hs
  dsimp only at e
  rw [later_cube s hs L] at e
  exact ⟨(trace_boxes D ht hb).1,(trace_boxes D ht hb).2,e⟩

#print axioms trace_boxes
#print axioms later_cube
#print axioms compact_joint
end OPAC038.Torus.Iterated.Stage.Volume
