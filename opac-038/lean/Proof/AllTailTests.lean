import AllTailCharge

/-! A polynomial improvement in the number of simultaneous tests. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.Tail
variable {N L : ℕ}

variable {ι : Type} [Fintype ι]

theorem multiple_tests (h : 0 < L) (a : ι → Fin N → ℝ)
    (ha : ∀ j i, |a j i| ≤ 1/2) :
    (∑ x ∈ Finset.univ.filter (fun x : Box N => fails L a (decode x) = true),
      law L x) ≤ 1/(4000*exp (budget ι/8)) := by
  classical
  let F := fun (x : Box N) j => powerCharge L (a j) x + powerCharge L (-(a j)) x
  let s := Finset.univ.filter (fun x : Box N => fails L a (decode x) = true)
  have pos (x : Box N) (j : ι) : 0 ≤ F x j :=
    add_nonneg (power_nonneg h _ _) (power_nonneg h _ _)
  have c (b : Fin N → ℝ) (x : Box N) (hb : variance b + budget ι < score L b x) :
      law L x * exp (9/8*budget ι) ≤ powerCharge L b x :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (law_nonneg h x)
  have p (x : Box N) (hx : x ∈ s) : law L x * exp (9/8*budget ι) ≤ ∑ j, F x j := by
    have e := (mem_filter.mp hx).2
    simp only [fails,decide_eq_true_eq,passes, test,decode_part] at e
    push_neg at e
    obtain ⟨j,hj⟩ := e
    apply le_trans _ (Finset.single_le_sum (fun i _ => pos x i) (Finset.mem_univ j))
    change variance (a j) + budget ι < |score L (a j) x| at hj
    rcases lt_abs.mp hj with left | right
    · exact (c _ x left).trans (le_add_of_nonneg_right (power_nonneg h _ _))
    · have u : variance (-a j) = variance (a j) := by simp [variance]
      have v : score L (-a j) x = -score L (a j) x := by
        simp [score,Finset.sum_neg_distrib]
      exact (c (-a j) x (by rw [u,v];linarith)).trans
        (le_add_of_nonneg_left (power_nonneg h _ _))
  have b : (∑ x ∈ s, law L x) * exp (9/8*budget ι) ≤ ∑ _ : ι, (1+1:ℝ) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum p).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro j _
    refine (sum_le_univ_sum_of_nonneg (s:=s) (fun x => pos x j)).trans ?_
    unfold F
    rw [Finset.sum_add_distrib]
    exact add_le_add (power_total h _ (ha j))
      (power_total h _ (by intro i; simpa using ha j i))
  have e : exp (9/8*budget ι) = 8000*((Fintype.card ι:ℝ)+1)*exp (budget ι/8) := by
    rw [show 9/8*budget ι = budget ι + budget ι/8 by ring,exp_add]
    exact congrArg (fun t => t * exp (budget ι/8))
      (Real.exp_log (by positivity : 0 < 8000*((Fintype.card ι:ℝ)+1)))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((Fintype.card ι:ℝ)+1))
  refine le_trans (b:=(∑ x ∈ s, law L x) * exp (9/8*budget ι)) ?_ (b.trans ?_)
  · rw [e]
    exact le_of_eq (by ring)
  · simp only [Finset.sum_const,card_univ,nsmul_eq_mul]
    linarith

#print axioms multiple_tests
end OPAC038.Tilt.Tail
