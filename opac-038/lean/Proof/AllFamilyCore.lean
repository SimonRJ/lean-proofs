import AllTestCount

/-! A polynomial enlargement of the test family makes the exceptional
probability small enough for conditioning. The added tests have zero
coefficients and the union bound counts them at most once. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

variable {ι : Type} [Fintype ι]

abbrev MoreAt (ι : Type) [Fintype ι] (n d : ℕ) :=
  ι ⊕ Fin ((Fintype.card (Index ι n)+1)*(n+1)^d)

abbrev More (ι : Type) [Fintype ι] (n : ℕ) := MoreAt ι n 4097

def paddedAt (d : ℕ) (a : ι → Fin n → ℝ) : MoreAt ι n d → Fin n → ℝ :=
  Sum.elim a (fun _ _ => 0)

def padded (a : ι → Fin n → ℝ) := paddedAt 4097 a

theorem covered (d : ℕ) (a : ι → Fin n → ℝ) (j : Index (MoreAt ι n d) n) :
    ∃ i : Option (Index ι n), family (paddedAt d a) j =
        (fun i => Option.elim i (fun _ : Fin n => (0:ℝ)) (family a)) i := by
  rcases j with (j|i|k)
  · exact ⟨some (.inl j),by cases j <;> rfl⟩
  · exact ⟨some (.inr i),rfl⟩
  · exact ⟨none,rfl⟩

theorem padded_bound (d : ℕ) (a : ι → Fin n → ℝ) (ha : ∀ j i, |a j i| ≤ 1/2)
    (hl : 0 < L) :
    (((columns n).filter (fails L (family (paddedAt d a)))).length:ℝ) *
      (Z L n * exp (-((n:ℝ)/L))) * ((n:ℝ)+1)^d ≤ 1 := by
  let t := Fintype.card (Index ι n)
  let A := (((columns n).filter (fails L (family (paddedAt d a)))).length:ℝ) *
      (Z L n * exp (-((n:ℝ)/L)))
  have zp : 0 ≤ Z L n := prod_nonneg fun i _ =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (freq_pos hl i).le))
  have nn : 0 ≤ A := by unfold A;positivity
  have h := sparse_family hl (le_refl n)
    (fun i : Option (Index ι n) => Option.elim i (fun _ : Fin n => (0:ℝ)) (family a))
    (by rintro (_|j) i; norm_num; exact legal a ha j i) (family (paddedAt d a)) (covered d a)
  rw [budget,Real.exp_log (by positivity),Fintype.card_option,Nat.cast_add,Nat.cast_one] at h
  have w : ((t:ℝ)+1)*((n:ℝ)+1)^d ≤ (Fintype.card (Index (MoreAt ι n d) n):ℝ) := by
    have b : (t+1)*(n+1)^d ≤ Fintype.card (Index (MoreAt ι n d) n) := by
      simp only [Index,MoreAt,Fintype.card_sum,Fintype.card_fin]
      unfold t Index
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega
    exact_mod_cast b
  have q := mul_le_mul_of_nonneg_left (show
      2*(((t:ℝ)+1)*((n:ℝ)+1)^d) ≤ 8000*((Fintype.card (Index (MoreAt ι n d) n):ℝ)+1) by
        linarith only [w,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Index (MoreAt ι n d) n))]) nn
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*((t:ℝ)+1))
  refine (le_of_eq ?_).trans ((q.trans h).trans_eq (one_mul _).symm)
  change A * _ * _ = _
  ring

#print axioms padded_bound
end OPAC038.Tilt.ExactDegree
