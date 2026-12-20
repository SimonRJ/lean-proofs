import QuantRateDeficitPoints
import QuantRateExteriorJacCount

/-! Aggregate saved angular deficits. Pairs with the later endpoint
replaced and those with only an earlier active endpoint are charged
separately. The estimate holds for every configuration. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Coupled Chord
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

private theorem deficit_index {j : Index a} (h : j ≠ first a) :
    ∃ i : Fin a.tail.length, j = i.succ := by
  change Fin (a.tail.length+1) at j
  induction j using Fin.cases with
  | zero => exact False.elim (h rfl)
  | succ i => exact ⟨i,rfl⟩

theorem savedTotal_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a),
        p.withinChange s.U x / 2 + (∑ e ∈ p.livePairs s.U x, p.savedTotal s.U x e) ≤
          10^6*Iterated.price (a:=a) ((p.safe.widths.geom s.U).deleted x) +
            K*step a.M * √(a.M:ℝ) * p.liveCount s.U x := by
  have hr : 0 < R+1 := by linarith
  let K := 160000*(R+1)^2
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨m₀,H₀⟩ := Severe.fit_uniform (D:=1) (K:=0) le_rfl le_rfl
  obtain ⟨m₁,H₁⟩ := fitted_gap (show 0 < 20*(R+1) by positivity) 9
  obtain ⟨m₂,H₂⟩ := later_step_small (1000*(R+1))
  obtain ⟨m₃,H₃⟩ := later_step_small K
  obtain ⟨m₄,H₄⟩ := QuantLog.phase_step_sq (40*R) (by linarith)
  refine ⟨K,kp,m₀+m₁+m₂+m₃+m₄,?_⟩
  intro a am f hf reg p s x
  have fit := H₀ a (by omega)
  have ord (e : Formula.Edge a) (he : e ∈ p.livePairs s.U x) :
      ∃ i : Fin a.tail.length, (physicalLabel a e.1).1 = i.succ ∧
        (physicalLabel a e.2).1 < i.succ := by
    have lt : (physicalLabel a e.2).1 < (physicalLabel a e.1).1 :=
      (mem_filter.mp (p.live_sub s.U x he)).2.1
    have ni := ((first_le a _).trans_lt lt).ne'
    obtain ⟨i,h⟩ := deficit_index ni
    exact ⟨i,h,lt.trans_eq h⟩
  apply p.savedTotal_sum s.U x kp
  · intro e he
    have eq := p.same_block_incident s.U x e he
    by_cases h : (physicalLabel a e.1).1 = first a
    · exact p.saved_top s.U x hf reg (H₂ a (by omega)) (H₄ a (by omega) f hf reg) e h (eq.symm.trans h)
    obtain ⟨i,hi⟩ := deficit_index h
    exact (p.saved_later s.U x reg fit i e hi (eq.symm.trans hi).le).trans (H₃ a (by omega))
  · intro e he hd
    obtain ⟨i,hi,hj⟩ := ord e he
    exact p.saved_gone x s reg (fun j l h => (H₁ a (by omega) f hf reg j l h).1) i e hi hj hd
  · intro e he _
    obtain ⟨i,hi,hj⟩ := ord e he
    exact p.saved_later s.U x reg fit i e hi hj.le

#print axioms savedTotal_uniform
end OPAC038.Torus.Iterated.Fitted.Outside

