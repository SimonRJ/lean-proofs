import QuantPairCancel

/-! Assembly for the later gradient. The two unresolved power inputs
are named separately. No estimate for any pair or height is assumed. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

def LaterPowerJet (R : ℝ) : Prop :=
  ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M → ∀ f, Profile a.n f →
    Sweep.Regular (index a.u) a.M f →
    ∀ (i : Fin a.tail.length) (z : ℂ), ‖z‖ ≤ 40*R →
       let s := fittedSource a f
       ‖(∑ k, s.num k i.succ z / s.P (laws a R) (0 : Index a → Disk R) k) -
          powerJet a f i z‖ ≤ 1/16

theorem gradient_assembly {z h H p j P c l C : ℂ}
    (hh : ‖h-H‖ ≤ 1/32) (hp : ‖p-j‖ ≤ 1/16) (hj : ‖j-P‖ ≤ 1/32)
    (hc : ‖c-l‖ ≤ 1/32) (hl : ‖l-C‖ ≤ 1/32) (eq : z+H+P+C = 0) :
    ‖z+h+p+c‖ ≤ 3/16 := by
  have d : z+h+p+c = h-H + ((p-j)+(j-P)) + ((c-l)+(l-C)) := by
    linear_combination eq
  rw [d]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hh ((norm_add_le _ _).trans (add_le_add hp hj))))
    ((norm_add_le _ _).trans (add_le_add hc hl))).trans ?_)
  norm_num

theorem fitted_gradient_later (H : ScalarMoments) (R : ℝ) (hR : 10^6 ≤ R)
    (P : LaterPowerJet R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Fin a.tail.length) (z : ℂ), ‖z‖ ≤ 40*R →
          ‖(fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) i.succ z‖ ≤ 1/4 := by
  obtain ⟨m₁,h₁⟩ := fitted_height_cost R hR
  obtain ⟨m₂,h₂⟩ := P
  obtain ⟨m₃,h₃⟩ := scalar_to_jet H R hR
  obtain ⟨m₄,h₄⟩ := fitted_pair_gradient R hR
  obtain ⟨m₅,h₅⟩ := fitted_pair_taylor R hR
  refine ⟨m₁+m₂+m₃+m₄+m₅,?_⟩
  intro a am bd f hf reg i z hz
  have u := gradient_assembly (h₁ a (by omega) f i z hz)
    (h₂ a (by omega) bd f hf reg i z hz) (h₃ a (by omega) f hf reg i z hz)
    (h₄ a (by omega) bd f hf reg i.succ z hz) (h₅ a (by omega) i z hz)
    (fitted_jet_cancel a f i z)
  unfold FiniteSource.gradient
  simp only [neg_mul,neg_div] at u
  rw [sub_eq_add_neg]
  exact u.trans (by norm_num)

#print axioms gradient_assembly
#print axioms fitted_gradient_later
end OPAC038.Torus.Iterated.Fitted.Outside

