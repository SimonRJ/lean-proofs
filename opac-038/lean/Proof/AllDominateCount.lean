import AllDominateBase

/-! Union bound over a growing range and a fixed range of part sizes. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Singletons Limit
variable {n : ℕ}


def manyOver (B : ℝ) : ℕ → (ℕ → ℕ) → Bool
  | 0, _ => false
  | k+1, f => manyOver B k f || over B (k+1) f

theorem manyOver_ok {B : ℝ} (hB : 0 ≤ B) (K : ℕ) {f : ℕ → ℕ} (ok : manyOver B K f = false) :
    ∀ k : ℕ, k ≤ K → (k:ℝ)*f k ≤ B := by
  induction K with
  | zero =>
    intro k hk
    rw [show k = 0 by omega,Nat.cast_zero,zero_mul]
    exact hB
  | succ K ih =>
    rw [manyOver,Bool.or_eq_false_iff] at ok
    intro k hk
    by_cases e : k = K+1
    · subst k
      simpa [over] using ok.2
    exact ih ok.1 k (by omega)

theorem union_length (a b : (ℕ → ℕ) → Bool) :
    ((columns n).filter (fun f => a f || b f)).length ≤
      ((columns n).filter a).length + ((columns n).filter b).length := by
  exact Typical.union _ _ _ _ (by intro f _ hp hb;simpa [hb] using hp)

theorem manyOver_count (hn : 0 < n) (rat : RatioBound n) {B : ℝ} (hB : 0 ≤ B)
    (K : ℕ) : (((columns n).filter (manyOver B K)).length : ℝ) ≤
      (p n:ℝ) * (K * (2 * exp (-(1-1/4)*B/lengthScale n))) := by
  induction K with
  | zero =>
    have e : manyOver B 0 = (fun _ => false) := by funext;rw [manyOver]
    simp [e]
  | succ K ih =>
    have e : manyOver B (K+1) = (fun f => manyOver B K f || over B (K+1) f) := by
      funext;rw [manyOver]
    rw [e]
    have g := (Nat.cast_le (α:=ℝ)).mpr (union_length (n:=n) (manyOver B K) (over B (K+1)))
    rw [Nat.cast_add] at g
    refine g.trans ((add_le_add ih (over_count hn rat hB (Nat.succ_pos K))).trans_eq ?_)
    push_cast;ring

def spikeBad (n : ℕ) (f : ℕ → ℕ) : Bool :=
  manyOver (3*lengthScale n*log (n:ℝ)) n f ||
    manyOver (lengthScale n*log (n:ℝ)/10^6) (4*10^10) f

theorem spike_ok (f : ℕ → ℕ) (pf : Profile n f) (ok : spikeBad n f = false) :
    (∀ k : ℕ, (k:ℝ)*f k ≤ 3*lengthScale n*log (n:ℝ)) ∧
    (∀ k : ℕ, k ≤ 4*10^10 → (k:ℝ)*f k ≤ lengthScale n*log (n:ℝ)/10^6) := by
  rw [spikeBad,Bool.or_eq_false_iff] at ok
  have l := log_natCast_nonneg n
  refine ⟨?_,manyOver_ok (by positivity) _ ok.2⟩
  intro k
  rcases le_or_gt k n with le|gt
  · exact manyOver_ok (by positivity) _ ok.1 _ le
  rw [pf.2.1 k gt,Nat.cast_zero,mul_zero]
  positivity

#print axioms manyOver_count
#print axioms spike_ok
end OPAC038.Tilt.ExactDegree
