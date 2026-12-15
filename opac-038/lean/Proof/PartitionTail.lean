import Euler
import Abel
import Binomial
import Harmonic
import Divisor
import TailCore
import Consequences

/-!
# Elementary partition tail and one remaining coefficient comparison

These bounds are uniform in n in the indicated square window. They need no
asymptotic formula for p(n). The final two results are implications. No
assertion is made that the required small loss has been established.
-/
namespace OPAC038.PartitionTail

open Moment Singletons Reduction

private theorem mono_total (f : Nat → Nat) (a b : Nat) (h : a ≤ b) :
    total a f ≤ total b f := by
  induction b with
  | zero => have eq : a = 0 := Nat.eq_zero_of_le_zero h
            simp [eq]
  | succ b ih =>
    by_cases le : a ≤ b
    · rw [total]
      exact Nat.le_trans (ih le) (Nat.le_add_right _ _)
    · have eq : a = b+1 := by omega
      simp [eq]

def slack : Nat := 1000000000000000000

theorem divisor_bounds (m : Nat) :
    1644 * tri m ≤ 1000 * total m sigma + slack ∧
    1000 * total m sigma ≤ 1646 * tri m + slack := by
  rw [Divisor.prefix]
  have hlo : total 4096 (fun i => tri (m/i)) ≤ total m (fun i => tri (m/i)) := by
    by_cases h : 4096 ≤ m
    · exact mono_total _ _ _ h
    · have he : total 4096 (fun i => tri (m/i)) = total m (fun i => tri (m/i)) := by
        apply Divisor.extend _ (by omega)
        intro i hi
        rw [Nat.div_eq_of_lt hi]
        rfl
      exact Nat.le_of_eq he
  have hhi := Divisor.tail_bound m 4096 (by decide)
  obtain ⟨a,b⟩ := Harmonic.bounds m
  unfold slack
  constructor <;> omega

theorem moment_bounds (n : Nat) :
    1644 * S n ≤ 1000 * (n+slack) * p n ∧
    1000 * n * p n ≤ 1646 * S n + 1000 * slack * p n :=
  Abel.sandwich slack (fun m => (divisor_bounds m).1)
    (fun m => (divisor_bounds m).2) Euler.euler n

/-- A strict majority window after a shift of floor(3M/5)+1.
Only the integer size conditions below are required. -/
theorem shifted (M n : Nat) (hM : 1000000000000000000 ≤ M)
    (hn : M*M ≤ n+M) (hn' : n ≤ M*M+M) :
    1000 * p (n-(3*M/5+1)) ≤ 464 * p n :=
  TailCore.bound M n slack (by omega) hM hn hn' moment_bounds
    (Binomial.ratio M (by omega))

def threshold := slack

/-- At least 53.5 percent of all columns in the square window have the
required fixed-point count. The theorem is about columns, not their signs. -/
theorem singleton_mass (M n : Nat) (hM : threshold ≤ M)
    (hn : M*M ≤ n+M) (hn' : n ≤ M*M+M) :
    535 * p n ≤ 1000 * ((columns n).filter (window (cut M))).length := by
  have h0 : 1000000000000000000 ≤ M := by
    unfold threshold slack at hM
    omega
  have sq := Nat.mul_le_mul_right M (show 5 ≤ M by omega)
  have he : cut M < n := by unfold cut; omega
  have hol : NoOnes.bound (3*1000) ≤ n := by
    have sq' := Nat.mul_le_mul_right M h0
    have cert : NoOnes.bound (3*1000) ≤ 100000000000000000 * 1000000000000000000 := by
      decide
    omega
  have lo : 1000 * p n ≤ 1000 * p (n-1) + p n := by
    have a := NoOnes.noOnes_bound n 3000 (by decide) hol
    have b : ((columns n).filter NoOnes.noOnes).length + p (n-1) = p n := by
      rw [← atLeast_count n 1 (by omega) (by omega)]
      exact NoOnes.splitOnes (columns n)
    omega
  have up := shifted M n h0 hn hn'
  rw [window_count n (cut M) he]
  unfold cut
  omega

/-- Any candidate with at most 3.5 percent of all columns lost from
this window beats sign. No independence or asymptotic hypothesis. -/
theorem wins {M : Nat} (c : Candidate M) (hM : threshold ≤ M)
    (hn : M*M ≤ size c + M) (hn' : size c ≤ M*M+M)
    (hloss : 1000 * loss c ≤ 35 * p (size c)) :
    signCount (size c) < count c := by
  have h0 : 3 ≤ M := by unfold threshold slack at hM; omega
  have big : M ≤ size c := c.large
  have hd : cut M < size c := by unfold cut; omega
  have h := singleton_mass M (size c) hM hn hn'
  rw [window_count (size c) (cut M) hd] at h
  have tr := transfer_exact (size c) (cut M) c.row hd c.last
  have strict : 2 * signCount (size c) < p (size c) :=
    SignRow.sign_lt_half _ (by omega)
  unfold loss at hloss
  unfold count
  omega

/-- The remaining mathematical obligation in this coefficient model.
It asserts a supply of rows with few failed coefficient comparisons. -/
def SparseLoss : Prop :=
  ∀ B : Nat, ∃ M : Nat, B ≤ M ∧ ∃ c : Candidate M,
    M*M ≤ size c + M ∧ size c ≤ M*M+M ∧ 1000 * loss c ≤ 35 * p (size c)

/-- Conditional reduction, not an unconditional disproof. -/
theorem disproof_of_sparse_loss (sparse : SparseLoss) : ¬ EventualMaximum := by
  rintro ⟨B,maximal⟩
  obtain ⟨M,hm,c,lo,hi,budget⟩ := sparse (B+threshold)
  have h := wins c (by omega) lo hi budget
  have big : M ≤ size c := c.large
  exact Nat.not_lt_of_le (maximal (size c) (by omega) c.row c.valid) h

end OPAC038.PartitionTail
