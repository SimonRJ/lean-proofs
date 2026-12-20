import AllProfileRadialBand
import AllProfilePair
import AllComparison

/-! At every Section 2 row all near-aligned power sums meet both
the full-rank and the local-band ceilings in the one-pair estimate. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Reduction WindowLaw
variable {γ : ℝ} {e : ℕ → List ℕ}

def NearTrace (γ : ℝ) (n : ℕ) (t : List ℕ) (S : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n →
    0 < ‖S k‖ ∧ ‖S k‖ ≤ (1+tolerance γ)*radialSum n t k

theorem section_pair (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) :
    ∀ᶠ n : ℕ in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
    rank (e n) = N n+B n+t.sum →
    ∀ f, Profile n f → rejected n f = false → ∀ S : ℕ → ℂ, NearTrace γ n t S →
    ∀ i : Fin (B n :: t).length, let d := depth n (t.length+1) (i.val+1)
    ∀ q b : ℝ, d/2 ≤ q → q ≤ 2*d → (1-tolerance γ)*q ≤ b → b ≤ 2*d →
    ∀ z : Tilt.Arc.C, weylLog z (exp (-b)) + paymentFactor (tolerance γ) *
      (V z d + M n/(before n t i:ℝ)^2 * Tilt.Sweep.U z d) ≤
        deficit z (exp (-q)) f S (lowEnd n) := by
  have h := rank_asymptotic hg hu (spec.mono fun _ h => h.1)
  have main := pair_uniform hg hu (fun n => rank (e n)) h
  have p : 0 ≤ 1+tolerance γ := by unfold tolerance;linarith
  have a : 1+tolerance γ ≤ 8/5 := by unfold tolerance;linarith
  filter_upwards [ready hg hu,main,radial_band hg hu] with n h g r
  intro t chain eq f hf ok S close i d q b lo hi sep cap z
  have ip : 1 ≤ i.val+1 := by omega
  have rp : 0 < (before n t i:ℝ) := by exact_mod_cast (valid h chain i).1.R_pos
  apply g f hf ok d q b _ (radii h ip i.isLt).1 (depth_upper h ip i.isLt)
    lo hi sep cap rp S _ _ z
  · intro k kl ku
    obtain ⟨pos,x⟩ := close k kl ku
    change 0 < ‖S k‖ ∧ ‖S k‖ ≤ (1+tolerance γ)*(rank (e n):ℝ)
    rw [eq]
    exact ⟨pos,x.trans (mul_le_mul_of_nonneg_left (radial_total h t k) p)⟩
  · intro k kl ku lower _
    have b := r t chain i k lower
    exact (close k kl ku).2.trans ((mul_le_mul a b (radial_positive n t k).le
      (by norm_num)).trans_eq (by ring))

#print axioms section_pair
end OPAC038.AllScale

