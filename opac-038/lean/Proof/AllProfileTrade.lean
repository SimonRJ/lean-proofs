import AllProfileRadialPair
import ChargedProduct

/-! The full low-frequency squared product with a variable reserve.
Strict depth order automatically gives disjoint orientations. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.AllScale
open Tilt.Sweep Tilt.Damping Torus Tilt.Chord Tilt.ExactDegree
open Tilt.Pairs
variable {n r K : ℕ} {t : List ℕ} {γ : ℝ}

theorem trace_reference (h : Ready γ n) {S : ℕ → ℂ} (near : NearTrace γ n t S)
    (rank : r = N n+B n+t.sum) : reference S (lowEnd n) r := by
  intro k kl ku
  obtain ⟨p,b⟩ := near k kl ku
  have cap : 1+tolerance γ ≤ 101/100 := by unfold tolerance;linarith only [h.pos]
  refine ⟨p,b.trans ?_⟩
  rw [ceiling,rank]
  exact mul_le_mul cap (radial_total h t k) (radial_positive n t k).le (by norm_num)

theorem trade_product (ρ : Radii) (x : T r) (f : ℕ → ℕ) (A : ℕ → ℂ) (hr : 0 < r)
    (ref : reference A K r) (P : Finset (Edge r)) (cost : Edge r → ℝ)
    (point : ∀ e ∈ P, 0 < distance ρ x e ∧
      Tilt.Comparison.weylLog (angle ρ x e) (Tilt.Pairs.ratio ρ x e) + cost e ≤ Tilt.Pairs.total ρ x f A K e) :
    low ρ x f A K * (∏ e ∈ P, factor ρ x e)^2 ≤
      exp (Tilt.Pairs.base ρ x f A K - (∑ e ∈ (both P)ᶜ, Tilt.Pairs.total ρ x f A K e) -
        2 * ∑ e ∈ P, cost e) := by
  have orient : Disjoint P (P.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro e he hm
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
    have q := (point v.swap he).1
    have w := (point v hv).1
    simp only [distance,Prod.fst_swap,Prod.snd_swap] at q w
    linarith only [q,w]
  let w := fun e => Tilt.Comparison.weylLog (angle ρ x e) (Tilt.Pairs.ratio ρ x e)
  have weyl : ∏ e ∈ P, factor ρ x e = exp (∑ e ∈ P, w e) := by
    rw [exp_sum]
    apply Finset.prod_congr rfl
    intro e he
    apply factor_eq
    rw [← at_ratio,exp_lt_one_iff]
    exact neg_lt_zero.mpr (point e he).1
  have trade : (∑ e ∈ P, w e) + (∑ e ∈ P, cost e) ≤ ∑ e ∈ P, Tilt.Pairs.total ρ x f A K e := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun e he => (point e he).2
  refine le_trans (mul_le_mul_of_nonneg_right (relative ρ x f A K hr ref) (sq_nonneg _)) ?_
  rw [weyl,← exp_nat_mul,← exp_add,exp_le_exp,Tilt.Pairs.split ρ x f A K P orient]
  push_cast
  linarith only [trade]

#print axioms trace_reference
#print axioms trade_product
end OPAC038.AllScale

