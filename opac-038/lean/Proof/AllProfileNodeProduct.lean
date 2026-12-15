import AllProfileTrade
import AllProfileNodePayment

/-! Product inequality for the actual deformed reference. Each charged
pair is assigned its later block. Any uncharged terms retain their
full nonpositive contribution, and actual power sums may vanish. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.Sweep Tilt.Damping Torus Tilt.ExactDegree Tilt.Pairs
open Coupled Reduction WindowLaw Tilt.Layout
variable {f : ℕ → ℕ} {n r : ℕ} {γ D : ℝ} {t : List ℕ} {e : ℕ → List ℕ}

def assigned (s : FiniteSource (Labels n t) (↥(active n f)))
    (v : Labels n t → Disk D) (ρ : Radii) (X : T r)
    (i : Fin (B n :: t).length) (p : Edge r) : Prop :=
  ∃ j : Labels n t, j < i.succ ∧ ∃ x y : ℂ, ‖x‖ ≤ D ∧ ‖y‖ ≤ D ∧
    Tilt.Pairs.depth ρ X p.1 = nodeDepth s v i.succ x ∧
    Tilt.Pairs.depth ρ X p.2 = nodeDepth s v j y

def pairReserve (γ : ℝ) (s : FiniteSource (Labels n t) (↥(active n f)))
    (i : Fin (B n :: t).length) (z : Tilt.Arc.C) :=
  paymentFactor (tolerance γ) * (V z (s.depth i.succ) +
    M n/(s.previous i.succ)^2 * Tilt.Sweep.U z (s.depth i.succ))

theorem node_product (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    (∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      e n = Fit.shape (N n) (B n) x y (expand (rest n t))) ∧
    ∀ f, Profile n f → rejected n f = false →
    ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
    (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
    ∀ u v : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
    let s := source n t (e n) f
    let A := deformed n t (e n) f laws u
    let r := rank (e n)
    ∀ (ρ : Radii) (X : T r) (P : Finset (Edge r)) (i : Edge r → Fin (B n :: t).length),
    (∀ p ∈ P, assigned s v ρ X (i p) p) →
    low ρ X f A (lowEnd n) * (∏ p ∈ P, factor ρ X p)^2 ≤
      exp (Tilt.Pairs.base ρ X f A (lowEnd n) -
        (∑ p ∈ (both P)ᶜ, Tilt.Pairs.total ρ X f A (lowEnd n) p) -
        2 * ∑ p ∈ P, pairReserve γ s (i p) (angle ρ X p)) := by
  filter_upwards [ready hg hu,node_payment hg hu spec hd,node_bounds hg hu hd,
    deformed_trace hg hu hd] with n h p b a
  obtain ⟨t,chain,shape,pay⟩ := p
  refine ⟨t,chain,shape,?_⟩
  intro f hf ok laws _ supp u v bu bv s A r ρ X P i edges
  obtain ⟨x,y,_,_,g⟩ := shape
  have eq : r = N n+B n+t.sum := by unfold r; rw [g,chain_rank]
  have hr : 0 < r := by rw [eq];unfold N;positivity
  have ref := trace_reference h (a t chain (e n) f hf ok laws supp u bu) eq
  apply trade_product ρ X f A hr ref P (fun p => pairReserve γ s (i p) (angle ρ X p))
  intro q hq
  obtain ⟨j,lt,X₁,X₂,a₁,a₂,e₁,e₂⟩ := edges q hq
  obtain ⟨l,m⟩ := b t chain (e n) f hf ok (i q) j lt v bv X₁ X₂ a₁ a₂
  have pd : 0 < s.depth (i q).succ :=
    depth_pos (L:=t.length+1) (l:=(i q).val+1) h (by omega)
  have w : tolerance γ * s.depth (i q).succ / 4 ≤ s.depth (i q).succ / 4 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left pd.le
      (by unfold tolerance;linarith only [hg])) (by norm_num)
  constructor
  · rw [distance,e₁,e₂]
    change |nodeDepth s v (i q).succ X₁ - s.depth (i q).succ| ≤ s.depth (i q).succ/4 at l
    change |nodeDepth s v j X₂| ≤ tolerance γ * s.depth (i q).succ/4 at m
    linarith only [pd,w,(abs_le.mp l).1,(abs_le.mp m).2]
  · rw [Tilt.Pairs.total,← at_ratio,← at_product,distance,attenuation,e₁,e₂]
    exact pay f hf ok laws supp u v bu bv (i q) j lt X₁ X₂ a₁ a₂ (angle ρ X q)

#print axioms node_product
end OPAC038.AllScale

