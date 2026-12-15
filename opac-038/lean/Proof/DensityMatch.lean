import PointwiseCore

/-!
# Applying the core calculation to the fitted test
Both integral identities now follow from the same pointwise factorisation.
The analytic estimates for the precise transport and exterior are open.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {B L : ℝ}

/-- The complete scalar factor, with the positive pointwise constant
    separated from the angular volume. -/
def massScale (a : Sample) (t : ℝ) (s : Fin (tail a) → ℝ) (c : ℝ) :=
  (((topDim a : ℝ)+1) * (∏ i, s i) * t^(topDim a)) * c

def pulled (a : Sample) (f : ℕ → ℕ) (D : Angles a) (t : ℝ) (s : Fin (tail a) → ℝ)
    (y : Fin (tail a) → ℝ) (x : Coord a (first a)) (b : UnitAddCircle) :=
  rawF a f D (rank_eq a) (Stage.Volume.centred (stretch (fun _ => t) x) b,turns (stretch s y))

/-- A purely pointwise statement. Later boundary faces are excluded. -/
def Factors (f : ℕ → ℕ) (D : Angles a) (t : ℝ) (s : Fin (tail a) → ℝ) (c : ℝ)
    (e : Fin (tail a) ≃ Key (laterDim a)) (h : LocalLog a B L (traceRegion D t)) :=
  ∀ y, (∀ k, |y k| < L) → ∀ x ∈ traceRegion D t, ∀ b,
    pulled a f D t s y x b = c • h.value ((coords a e).symm (x,y))

def from_factors (f : ℕ → ℕ) (D : Angles a)
    (t : ℝ) (s : Fin (tail a) → ℝ) (c : ℝ) (e : Fin (tail a) ≃ Key (laterDim a))
    (h : LocalLog a B L (traceRegion D t)) (hb : 0 < B) (sm : Small a B)
    (ht : 0 < t) (hs : ∀ i, 0 < s i) (hc : 0 < c)
    (db : D.b = t * L) (hw : ∀ i, s i * L ≤ 1/2) (hf : Factors f D t s c e h) :
    RawFormula a B (rawF a f D (rank_eq a)) (D.core (fun i => s i * L)) (massScale a t s c) := by
  have v := compact_joint a f D (rank_eq a) L t s ht hs db hw
  have inn := v.1
  have out := v.2.1
  have p := v.2.2.1
  have q := v.2.2.2
  have m : MeasurableSet (traceRegion D t) :=
    (stretch_emb (s:=fun _ => t) (fun _ => ht)).measurable (top_measurable D)
  have hi := h.integrable hb sm inn out
  have cx := integrate_match e m h.value hi c (pulled a f D t s) hf
  have ab := integrate_match e m (fun z => ‖h.value z‖) hi.norm c
    (fun y x b => ‖pulled a f D t s y x b‖) (by
      intro y hy x hx b
      dsimp only
      rw [hf y hy x hx b,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_eq_mul])
  refine ⟨L,h.large,traceRegion D t,inn,out,h.slice,h.Z,h.meas,h.measZ,h.local_error,
    h.residual,?_,?_⟩
  · unfold pulled at cx
    rw [p,cx,smul_smul,Complex.smul_re,smul_eq_mul]
    rfl
  · unfold pulled at ab
    rw [q,ab,smul_smul,smul_eq_mul]
    simp only [h.norm_eq,massScale]

set_option maxHeartbeats 900000 in
theorem pointwise_test (f : ℕ → ℕ) (D : Angles a)
    (t : ℝ) (s : Fin (tail a) → ℝ) (c : ℝ) (e : Fin (tail a) ≃ Key (laterDim a))
    (h : LocalLog a B L (traceRegion D t)) (hb : 0 < B) (sm : Small a B)
    (ht : 0 < t) (hs : ∀ i, 0 < s i) (hc : 0 < c)
    (db : D.b = t * L) (ds : D.Small) (dn : D.b ≤ 1/2000)
    (hw : ∀ i, s i * L ≤ 1/2000) (hf : Factors f D t s c e h)
    (ext : remaining a (D.core (fun i => s i * L))
      (massScale a t s c * partitionProduct a (traceRegion D t) L) (residual_at a f D (rank_eq a))) :
    coordinateTest a f B (N a) (tail a) := by
  have n : N a = topDim a + 1 := (dim_top a).symm
  rw [n]
  have hp : 0 < ∏ i, s i := prod_pos fun i _ => hs i
  have pos : 0 < massScale a t s c := by unfold massScale; positivity
  refine ⟨D,rank_eq a,(fun i => s i * L),massScale a t s c,ds,dn,hw,pos,?_⟩
  have hw2 (i) : s i * L ≤ 1/2 := (hw i).trans (by norm_num)
  refine ⟨from_factors f D t s c e h hb sm ht hs hc db hw2 hf,?_⟩
  exact ext

#print axioms from_factors
#print axioms pointwise_test
end OPAC038.Torus.Iterated.Fitted
