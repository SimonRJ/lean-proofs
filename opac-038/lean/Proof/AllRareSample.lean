import AllRareSampleChain
import AllTail

/-! An increasing sequence of fitted rows with vanishing exceptional
fraction. The two cutoffs can be prescribed separately at every step. -/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Sweep
open Singletons

open Filter Topology

theorem rare_sample (k : ℕ) (hk : 1000 ≤ k) (A B : ℕ) :
    ∃ a : Shift.Sample, B ≤ a.n ∧ A ≤ a.u ∧
      k*((columns a.n).filter (reject (index a.u))).length ≤ p a.n :=
  rare_sample_of joint_tail_sharp k hk A B

theorem rare_sequence
    (m q : ℕ → ℕ) :
    ∃ a : ℕ → Shift.Sample,
      StrictMono (fun k => (a k).n) ∧
      (∀ k, m k ≤ (a k).M ∧ q k ≤ (a k).u) ∧
      Tendsto (fun k => (a k).n) atTop atTop ∧
      Tendsto (fun k => (a k).u) atTop atTop ∧
      Tendsto (fun k => (a k).M) atTop atTop ∧
      Tendsto (fun k => Limit.pct (a k).n
        ((columns (a k).n).filter (reject (index (a k).u))).length) atTop (𝓝 0) :=
  rare_sequence_of joint_tail_sharp m q

#print axioms rare_sample
#print axioms rare_sequence
end OPAC038.Tilt.Sweep
