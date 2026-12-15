import Concentration

/-! A union bound that counts distinct test functions only. The larger
index type specifies the tail exponent. It can repeat the original rows. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

variable {ι : Type} [Fintype ι]

theorem sparse_tests {J : Type} [Fintype J] (h : 0 < L) (a : ι → Fin N → ℝ)
    (ha : ∀ j i, |a j i| ≤ 1/2) (b : J → Fin N → ℝ)
    (cov : ∀ j, ∃ i, b j = a i) :
    (∑ x ∈ Finset.univ.filter (fun x : Box N => fails L b (decode x) = true),
      law L x) * exp (budget J) ≤ 2 * (Fintype.card ι:ℝ) := by
  classical
  let F := fun (x : Box N) j => charge L (a j) x + charge L (-(a j)) x
  let s := Finset.univ.filter (fun x : Box N => fails L b (decode x) = true)
  have pos (x : Box N) (j : ι) : 0 ≤ F x j :=
    add_nonneg (charge_pos h _ _) (charge_pos h _ _)
  have c (b : Fin N → ℝ) (x : Box N) (hb : variance b + budget J < score L b x) :
      law L x * exp (budget J) ≤ charge L b x :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (law_nonneg h x)
  have p (x : Box N) (hx : x ∈ s) : law L x * exp (budget J) ≤ ∑ j, F x j := by
    have e := (mem_filter.mp hx).2
    simp only [fails,decide_eq_true_eq,passes, test,decode_part] at e
    push_neg at e
    obtain ⟨j,hj⟩ := e
    obtain ⟨i,hi⟩ := cov j
    apply le_trans _ (Finset.single_le_sum (fun j _ => pos x j) (Finset.mem_univ i))
    rw [hi] at hj
    change variance (a i) + budget J < |score L (a i) x| at hj
    rcases lt_abs.mp hj with left | right
    · exact (c _ x left).trans (le_add_of_nonneg_right (charge_pos h _ _))
    · have u : variance (-a i) = variance (a i) := by simp [variance]
      have v : score L (-a i) x = -score L (a i) x := by
        simp [score,Finset.sum_neg_distrib]
      exact (c (-a i) x (by rw [u,v];linarith)).trans
        (le_add_of_nonneg_left (charge_pos h _ _))
  have last : (∑ x ∈ s, law L x) * exp (budget J) ≤ ∑ _ : ι, (1+1:ℝ) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum p).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro j _
    refine (sum_le_univ_sum_of_nonneg (s:=s) (fun x => pos x j)).trans ?_
    unfold F
    rw [Finset.sum_add_distrib]
    exact add_le_add (charge_total h _ (ha j))
      (charge_total h _ (by intro i; simpa using ha j i))
  simpa only [sum_const,card_univ,nsmul_eq_mul,one_add_one_eq_two,mul_comm] using last

theorem sparse_family {J : Type} [Fintype J] (hl : 0 < L) (hn : n ≤ N)
    (a : ι → Fin N → ℝ) (ha : ∀ j i, |a j i| ≤ 1/2)
    (b : J → Fin N → ℝ) (cov : ∀ j, ∃ i, b j = a i) :
    (((columns n).filter (fails L b)).length:ℝ) * (Z L N * exp (-((n:ℝ)/L))) *
      exp (budget J) ≤ 2 * (Fintype.card ι:ℝ) := by
  rw [← fiber _ _ hn]
  refine le_trans ?_ (sparse_tests hl a ha b cov)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
  · exact fun x _ _ => law_nonneg hl x

#print axioms sparse_family
end OPAC038.Tilt.ExactDegree
