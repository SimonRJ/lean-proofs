import AllTestsBase
import AllAccepted

/-! One explicit exceptional set for every degree. On its complement,
all clipped tests for precisions 0,...,n hold simultaneously as well as
all the chord, prefix and one-coordinate tests. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

open Limit

def grid (n : ℕ) : Tests n → Fin n → ℝ :=
  Sum.elim (Chord.weights (lengthScale n) n)
    (fun p => AllMoment.angular n p.1.val p.2)

def checked (n : ℕ) := padded (grid n)

def rejected := exceptions grid

theorem grid_bound (n : ℕ) (j : Tests n) (i : Fin n) : |grid n j i| ≤ 1/2 := by
  rcases j with j|⟨m,j⟩
  · exact Chord.weights_bound j i
  · exact AllMoment.angular_bound n m.val j i

theorem null_fraction : Tendsto (badShare rejected) atTop (𝓝 0) :=
  rare grid grid_bound

theorem clean (f : ℕ → ℕ) (h : rejected n f = false) :
    1 ≤ f 1 ∧ passes (lengthScale n) (family (checked n)) f :=
  (good_iff grid n f).mp h

theorem chord_cover (n : ℕ) (j : Chord.Ix (lengthScale n)) :
    ∃ i, checked n i = Chord.weights (lengthScale n) n j :=
  ⟨.inl (.inl j),rfl⟩

theorem arc_pass {m : ℕ} (hm : m ≤ n) (f : ℕ → ℕ) (ok : rejected n f = false)
    (v : AllMoment.ArcIndex n) :
    |test (lengthScale n) (AllMoment.angular n m v) f| ≤
      variance (AllMoment.angular n m v) + budget (Index (More (Tests n) n) n) :=
  (clean f ok).2 (.inr (.inl (.inr (⟨m,Nat.lt_succ_of_le hm⟩,v))))

#print axioms null_fraction
#print axioms arc_pass
end OPAC038.Tilt.ExactDegree
