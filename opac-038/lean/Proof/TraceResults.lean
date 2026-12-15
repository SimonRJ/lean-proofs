import FixedPointLimit
import LimitContour
import FittedEstimates

/-!
# Trace statements and a one-sided alternative
The exact statement about irreducible rows is unconditional. The
all-degree sign limit and both routes to a disproof retain hypotheses.
-/
noncomputable section
open Topology Filter Real Equiv
namespace OPAC038
open SignCharacter WindowLaw Character Reduction Singletons
open Torus.Iterated.Fitted

theorem trace_row (n : ℕ) (hn : 0 < n) (row : List ℕ) (hv : Valid n row) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, LinearMap.trace ℂ V (ρ g) = (Character.value n row (profile g) : ℂ)) ∧
      Nat.card {C : Classes n // (LinearMap.trace ℂ V (ρ (representative C))).re < 0} =
        negCount n row := by
  obtain ⟨V,add,mod,fd,ρ,nt,si,tr⟩ := frobenius_irreducible n hn row hv
  exact ⟨V,add,mod,fd,ρ,Schur.simple_of_subspaces ρ nt si,tr,Schur.count_iff row ρ tr⟩

theorem genuine_win {n : ℕ} (hn : 0 < n) (row : List ℕ) (hv : Valid n row)
    (lt : signCount n < negCount n row) : Schur.Winning n := by
  obtain ⟨V,add,mod,fd,ρ,nt,si,tr⟩ := frobenius_irreducible n hn row hv
  refine ⟨V,add,mod,fd,ρ,nt,si,?_,?_⟩
  · intro g; rw [tr,Complex.intCast_im]
  · rwa [Schur.count_iff row ρ tr,signCount_eq]

namespace Limit
/-- An actual class margin. The assumptions only concern a single
   lower coefficient comparison on the selected window. -/
def oneSided (n d : ℕ) (row : List ℕ) (bad : P → Bool) : Prop :=
  row.getLast? = some 1 ∧ ∀ f, Profile n f → 1 ≤ f 1 → f 1 ≤ d →
    bad f = false → 0 ≤ A n row f ∧ (d:ℤ) * A n row f < B n row f

theorem oneSided.count {n d : ℕ} {row : List ℕ} {bad : P → Bool}
    (c : oneSided n d row bad) :
    fixedWindow n d ≤ ((columns n).filter bad).length + negCount n row := by
  rw [fixed_count]
  apply Typical.union
  intro f hf w ok
  obtain ⟨lo,hi⟩ := of_decide_eq_true w
  obtain ⟨pos,lt⟩ := c.2 f ((mem_columns n f).mp hf) lo hi ok
  apply decide_eq_true
  rw [WindowLaw.identity n row f c.1 lo]
  exact sub_neg.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hi : (f 1:ℤ) ≤ d) pos) lt)

theorem allowance {k : ℕ → ℕ}
    (hk : Tendsto (fun n => (k n:ℝ)/√n) atTop (𝓝 (16/25))) :
    ∀ᶠ n in atTop, 100000 * signCount n + 5993 * p n < 100000 * fixedWindow n (k n) := by
  have a := (sign_limit.const_mul (100000:ℝ)).add_const (5993:ℝ)
  have b := (fixed_limit hk).const_mul (100000:ℝ)
  have gt : (100000:ℝ) * (1/2) + 5993 < 100000 * predicted (16/25) :=
    by linarith only [six_decimal.1]
  filter_upwards [a.eventually_lt b gt] with n h
  simp only [odd_eq,total_eq] at h
  have hp := positive_p n
  have u := mul_lt_mul_of_pos_right h hp
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne',mul_assoc (100000:ℝ) _ (p n:ℝ),
      div_mul_cancel₀ _ hp.ne'] at u
  exact_mod_cast u

/-- A fixed exceptional proportion strictly below the proved window
    margin suffices even on a sparse unbounded sequence of degrees. -/
theorem sparse_wins {k : ℕ → ℕ}
    (hk : Tendsto (fun n => (k n:ℝ)/√n) atTop (𝓝 (16/25)))
    (h : ∀ b, ∃ n ≥ b, ∃ row bad, Valid n row ∧ oneSided n (k n) row bad ∧
      100000 * ((columns n).filter bad).length ≤ 5993 * p n) :
    (∀ b, ∃ n ≥ b, Schur.Winning n) ∧ ¬EventualMaximum := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (allowance hk)
  have witness (b : ℕ) : ∃ n ≥ b, 0 < n ∧ ∃ row, Valid n row ∧ signCount n < negCount n row := by
    obtain ⟨n,hn,row,bad,hv,side,loss⟩ := h (b+N+1)
    have m := hN n (by omega)
    have t := side.count
    exact ⟨n,by omega,by omega,row,hv,by omega⟩
  constructor
  · intro b
    obtain ⟨n,hn,pos,row,hv,lt⟩ := witness b
    exact ⟨n,hn,genuine_win pos row hv lt⟩
  · rintro ⟨n₀,b⟩
    obtain ⟨n,hn,_,row,hv,lt⟩ := witness n₀
    exact not_le_of_gt lt (b n hn row hv)

theorem chart_conclusion {e : ℕ → List ℕ} (h : Charts e (16/25)) :
    Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop
      (𝓝 (1 - exp (-(π/√6 * (16/25))))) ∧
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, Schur.Winning n) ∧ ¬ EventualMaximum := by
  obtain ⟨a,b⟩ := row_limits h.asymptotic
  exact ⟨a,b,eventual_winners h.asymptotic,h.disproof cumulative_law⟩

#print axioms trace_row
#print axioms allowance
#print axioms sparse_wins
#print axioms chart_conclusion
end Limit
end OPAC038
