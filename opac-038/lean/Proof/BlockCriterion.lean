import PartitionTail

/-!
# Interface for the actual rows

No real logarithms or integrals occur here. A recipe records the integer
block parameters, with their size and spacing conditions. The heights
from the paper would be a particular choice of the function h.
-/
namespace OPAC038.BlockCriterion
open Reduction Singletons PartitionTail

structure Recipe (M : Nat) where
  u : Nat
  v : Nat
  N : Nat
  L : Nat
  h : Nat → Nat
  scale : 2 ≤ M
  denom : 0 < v
  small : 1000*u ≤ v
  base : v ≤ u*N
  start : 25*(N*N) < 16*M
  crossing : Blocks.FirstCrossing M u v N L
  bottom : 1 < h L
  decreasing : ∀ i, 1 ≤ i → i < L → h (i+1) < h i
  room : 1 + Blocks.laterWeight u v N h L + N*h 1 + N ≤ M*M

variable {M : Nat}

def candidate (r : Recipe M) : Candidate M :=
  fromBlocks r.h r.scale r.denom r.small r.base r.start r.crossing
    r.bottom r.decreasing r.room

theorem square_window (r : Recipe M) :
    M*M ≤ size (candidate r) + M ∧ size (candidate r) ≤ M*M+M := by
  have h := Blocks.construction r.h r.scale r.denom r.small r.base
    r.start r.crossing r.bottom r.decreasing r.room
  obtain ⟨_,_,_,_,_,a,b,_⟩ := h
  have hN : 0 < r.N := by
    have he := r.base
    have hv := r.denom
    by_cases hz : r.N = 0
    · rw [hz, Nat.mul_zero] at he
      omega
    · omega
  have le := Nat.mul_le_mul_right r.N (show 1 ≤ r.N from hN)
  have hs := r.start
  rw [Nat.one_mul] at le
  let n := (Blocks.shape M r.u r.v r.N r.h r.L).sum
  change M*M ≤ n+M ∧ n ≤ M*M+M
  change 2 * (M*M) ≤ 2*n+r.N at a
  change 2 * n ≤ 2*(M*M)+r.N at b
  constructor <;> omega

theorem block_window (r : Recipe M) (hm : 1000000000000000000 ≤ M) :
    let n := size (candidate r)
    535 * p n ≤ 1000 * ((columns n).filter (window (cut M))).length :=
  singleton_mass M _ hm (square_window r).1 (square_window r).2

/-- This is the precise remaining sparsity condition for the block route.
The failure count is computed from integer coefficients, not an arbitrary
input predicate on cycle types. It includes zeros. -/
def BlockEstimate : Prop :=
  ∀ B : Nat, ∃ M, B ≤ M ∧ ∃ r : Recipe M,
    1000 * loss (candidate r) ≤ 35 * p (size (candidate r))

theorem reduce_blocks (h : BlockEstimate) : SparseLoss := by
  intro B
  obtain ⟨M,b,r,hc⟩ := h B
  have w := square_window r
  exact ⟨M,b,candidate r,w.1,w.2,hc⟩

/-- CONDITIONAL. The hypothesis is explicit and not discharged in the project. -/
theorem disproof_of_block_estimate (h : BlockEstimate) : ¬ EventualMaximum :=
  disproof_of_sparse_loss (reduce_blocks h)

end OPAC038.BlockCriterion
