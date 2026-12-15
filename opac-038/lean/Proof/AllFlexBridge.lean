import AllFlexSelectSampling
import AllFlexColumns
import AllFlexDiagonal
import AllFlexRank
import AllFlexPayoff

/-! Quantifier order in the comparison at every degree. For fixed ε the
uniform threshold can depend on the full scale function. A diagonal
choice of the scale function first yields an ordinary threshold in n.
Only then do we choose an error tending to zero. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

open Tilt Tilt.Sweep Tilt.ExactDegree

def ScaleComparison : Prop :=
  ∀ (σ : ScaleData) (ε : ℝ), 0 < ε →
    ∃ m q : ℕ, ∀ u n M : ℕ, m ≤ M → q ≤ u → Flex.Sampling σ (index u) n M →
      ∃ row : List ℕ, Valid n row ∧ row.getLast? = some 1 ∧
        16*M ≤ 25*(rank row * rank row) ∧ 200*(rank row)^2 ≤ 129*M ∧
        (rank row:ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1 ∧
        ∀ f, Profile n f → Flex.Admissible σ (index u) M f →
          ∃ X : ℝ, 0 < X ∧ |(A n row f:ℝ) - X| ≤ ε*X ∧
            |(B n row f:ℝ) - (rank row:ℝ)^2*(A n row f:ℝ)| ≤ ε*√(n:ℝ)*X

def AtDegree (n : ℕ) (ε : ℝ) (row : List ℕ) : Prop :=
  (Valid n row ∧ row.getLast? = some 1) ∧
  (∃ M : ℕ, Obstruction.Nearest n M ∧ 16*M ≤ 25*(rank row * rank row) ∧
    (rank row:ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1) ∧
  ∀ f, Profile n f → excluded n f = false → 1 ≤ f 1 ∧ CentralComparison n row f ε

theorem at_degree (h : ScaleComparison) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ n in atTop, ∃ row, AtDegree n ε row := by
  apply select_sampling
  intro σ
  obtain ⟨m,q,H⟩ := h σ ε hp
  filter_upwards [eventually_at_scale σ admissible,eventually_ge_atTop q,
    eventually_at_scale σ (eventually_ge_atTop (m*m+m+1))] with u accept hu big
  intro n M eq S
  have mm : m ≤ M := by
    by_contra! g
    have b := big n eq
    have t := S.upperSquare
    have y := Nat.mul_le_mul g.le g.le
    omega
  obtain ⟨row,v,l,lo,_,hi,r⟩ := H u n M mm hu S
  refine ⟨row,⟨v,l⟩,⟨M,⟨S.lowerSquare,S.upperSquare⟩,lo,hi⟩,?_⟩
  intro f hf ok
  have aux := accept n eq σ (index u) M eq S f hf ok
  refine ⟨aux.singleton,?_⟩
  unfold CentralComparison
  rw [abs_of_pos hp]
  exact r f hf aux

theorem transfer (h : ScaleComparison) :
    ∃ e : ℕ → List ℕ, (∀ᶠ n in atTop, Valid n (e n) ∧ (e n).getLast? = some 1) ∧
      Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (16/25:ℝ)) ∧
      UniformComparison e := by
  obtain ⟨ε,e,small,v⟩ := choose_rows AtDegree (at_degree h)
  refine ⟨e,v.mono (fun n a => a.2.1),flex_rank (fun n => rank (e n)) ?_,
    excluded,ε,excluded_rare,small,?_⟩
  · exact v.mono (fun n a => a.2.2.1)
  exact v.mono (fun n a => a.2.2.2)

#print axioms transfer
end OPAC038.Limit
