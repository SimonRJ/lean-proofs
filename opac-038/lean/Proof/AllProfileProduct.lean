import AllProfileRounded
import AllProfileRoundedWindow
import ReferenceNodes

/-! Reference geometry implies the original product inequality at a
nearest-square cutoff without a sampling hypothesis. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.Tilt.ExactDegree.Rounded
open Sweep Obstruction Pairs Damping Torus Chord
variable {n M r : ℕ} {ρ σ : Radii} {x y : T r} {R a : ℝ}

theorem geometry_charge (h : Facts n M) (hr : 0 < r)
    (bound : Pairs.cap σ y (standard M)) {e : Edge r}
    (g : Pairs.Geometry M ρ x σ y e a R) : Charged M ρ x (power σ y) e a R := by
  obtain ⟨l,w⟩ := abs_le.mp g.later
  obtain ⟨v,z⟩ := abs_le.mp g.earlier
  have p : 0 ≤ (M:ℝ)^a := by positivity
  have low : (M:ℝ)^a ≤ 2*attenuation ρ x e := by
    unfold attenuation;linarith only [l,v,p]
  have high : attenuation ρ x e ≤ 2*(M:ℝ)^a := by
    unfold attenuation;linarith only [w,z,p]
  have win := window_of_gap h.one g.lower g.upper low high
  have cut := (band_cut h.one h.large h.reach win).1
  exact ⟨g.lower,g.upper,low,high,by unfold attenuation distance;linarith only [l,z,p],
    by unfold distance;linarith only [w,v,p],g.positive,
    separated_band hr g.positive bound cut g.spread⟩

theorem product_of_paid (h : Facts n M) {f : ℕ → ℕ} (hp : Paid M f) : ProductBound M f := by
  intro r hr rank ρ σ x y bound core P orient a R g
  exact charged_product hp hr rank (reference_of_nodes bound core) P orient a R
    (fun e he => geometry_charge h hr bound (g e he))

#print axioms geometry_charge
#print axioms product_of_paid
end OPAC038.Tilt.ExactDegree.Rounded

