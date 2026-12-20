import AllRareSampleBridge
import FixedPointLimit

/-! Diagonal selection with simultaneous cutoffs for each requested
accuracy. The degrees increase strictly even for nonmonotone requests. -/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Sweep
open Singletons

open Filter Topology

theorem rare_sequence_of
    (tail : ∀ d : ℕ, (∑ x ∈ Finset.univ.filter (fun x : Box (width d) => reject d (decode x) = true),
      law (scale d) x) ≤ 1/(2000*((d:ℝ)+1)))
    (m q : ℕ → ℕ) :
    ∃ a : ℕ → Shift.Sample,
      StrictMono (fun k => (a k).n) ∧
      (∀ k, m k ≤ (a k).M ∧ q k ≤ (a k).u) ∧
      Tendsto (fun k => (a k).n) atTop atTop ∧
      Tendsto (fun k => (a k).u) atTop atTop ∧
      Tendsto (fun k => (a k).M) atTop atTop ∧
      Tendsto (fun k => Limit.pct (a k).n
        ((columns (a k).n).filter (reject (index (a k).u))).length) atTop (𝓝 0) := by
  have step (k t : ℕ) : ∃ a : Shift.Sample, t < a.n ∧
      max k (m k) ≤ a.M ∧ max k (q k) ≤ a.u ∧
      Limit.pct a.n ((columns a.n).filter (reject (index a.u))).length ≤ 1/((k:ℝ)+1) := by
    let l := max k (m k)
    obtain ⟨a,hn,hu,small⟩ := rare_sample_of tail (1000+k) (by omega) (max k (q k))
      (t+l*l+l+1)
    have hm : l ≤ a.M := by
      by_contra! bad
      have h := a.S.toSampling.upperSquare
      have z := Nat.mul_le_mul bad.le bad.le
      omega
    refine ⟨a,by omega,hm,hu,?_⟩
    rw [Limit.pct,div_le_div_iff₀ (Limit.positive_p _) (by positivity),one_mul,mul_comm]
    have r := Nat.mul_le_mul_right ((columns a.n).filter (reject (index a.u))).length
      (show k+1 ≤ 1000+k by omega)
    exact_mod_cast r.trans small
  choose pick pass using step
  let a : ℕ → Shift.Sample := Nat.rec (motive:=fun _ => Shift.Sample)
    (pick 0 0) (fun k prev => pick (k+1) prev.n)
  have inc : StrictMono (fun k => (a k).n) := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (pass (k+1) (a k).n).1
  have ok (k : ℕ) :
      max k (m k) ≤ (a k).M ∧ max k (q k) ≤ (a k).u ∧
      Limit.pct (a k).n ((columns (a k).n).filter (reject (index (a k).u))).length ≤
        1/((k:ℝ)+1) := by
    cases k with
    | zero => exact (pass 0 0).2
    | succ k => exact (pass (k+1) (a k).n).2
  refine ⟨a,inc,fun k => ⟨(le_max_right _ _).trans (ok k).1,
    (le_max_right _ _).trans (ok k).2.1⟩,inc.tendsto_atTop,
    tendsto_atTop_mono (fun k => (le_max_left _ _).trans (ok k).2.1) tendsto_id,
    tendsto_atTop_mono (fun k => (le_max_left _ _).trans (ok k).1) tendsto_id,?_⟩
  have h : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have v : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun k => by unfold Limit.pct; positivity) (fun k => (ok k).2.2)

#print axioms rare_sequence_of
end OPAC038.Tilt.Sweep
