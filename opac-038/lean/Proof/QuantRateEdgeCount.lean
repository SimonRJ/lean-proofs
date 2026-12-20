import QuantRateExteriorPay

/-! Averaging a directed edge estimate over every earlier position.
The touched-edge sum is charged to the two endpoints; a shared
deleted edge needs no exclusion or division by a vanishing factor. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume ExteriorProduct
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {n : ℕ}

theorem edge_before_count (a : Sample) (i : Fin a.tail.length) :
    (((univ.filter (fun q : NameAt a => q.1 < i.succ)).card:ℕ):ℝ) =
      (laterBefore a i:ℝ) := by
  rw [← fitted_previous]
  calc
    _ = ∑ _q ∈ univ.filter (fun q : NameAt a => q.1 < i.succ), (1:ℝ) := by simp
    _ = _ := by
      rw [sum_filter,Fintype.sum_sigma,sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j < i.succ <;> simp [h]

theorem edge_average {ι : Type} [Fintype ι] (D : Finset ι)
    (G : ι → ℝ) (nn : ∀ q, 0 ≤ G q) {t r N : ℝ}
    (ht : 0 < t) (hn : 0 < N) (c : (D.card:ℝ) = t)
    (h : ∀ q ∈ D, r ≤ Real.exp (500000 + t/(16*N) * G q)) :
    r ≤ Real.exp (500000 + (∑ q, G q)/(16*N)) := by
  by_cases hr : 0 < r
  · rw [← Real.log_le_iff_le_exp hr]
    have e := sum_le_sum (s:=D) (fun q hq => (Real.log_le_iff_le_exp hr).mpr (h q hq))
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,c,← mul_sum] at e
    apply le_of_mul_le_mul_left _ ht
    refine e.trans ?_
    rw [mul_add]
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun q _ _ => nn q))
      (show 0 ≤ t/(16*N) by positivity)).trans_eq ?_
    ring
  · exact le_trans (not_lt.mp hr) (Real.exp_pos _).le

theorem edge_block {τ : ℝ} (ht : 0 < τ) (hn : 0 < n)
    (B : Finset (Fin n)) (A : Fin n → ℂ) (Q : Fin n → ℝ) (nn : ∀ i, 0 ≤ Q i)
    (edge : ∀ i j, i ≠ j → i ∈ B ∨ j ∈ B →
      ‖1 - A i / A j‖ / τ ≤ Real.exp (500000 + (Q i + Q j) / (16*(n:ℝ)))) :
    edgeRatios τ B A ≤ Real.exp (10^6 * ((n:ℝ)*B.card) + (∑ i, Q i)/8) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let cost := fun i => (if i ∈ B then (500000:ℝ) else 0) + Q i/(16*(n:ℝ))
  have cp (i) : 0 ≤ cost i := by
    have := nn i
    unfold cost
    split <;> positivity
  have bound (i j : Fin n) :
      (if i ≠ j ∧ (i ∈ B ∨ j ∈ B) then ‖1 - A i / A j‖ / τ else 1) ≤
        Real.exp (cost i + cost j) := by
    split
    · rename_i h
      refine (edge i j h.1 h.2).trans (Real.exp_le_exp.mpr ?_)
      have h' : (500000:ℝ) ≤ (if i ∈ B then (500000:ℝ) else 0) +
          (if j ∈ B then (500000:ℝ) else 0) := by
        rcases h.2 with hi|hj
        · rw [if_pos hi]
          split <;> norm_num
        · rw [if_pos hj]
          split <;> norm_num
      rw [add_div]
      unfold cost
      linarith only [h']
    · exact Real.one_le_exp_iff.mpr (add_nonneg (cp _) (cp _))
  have total : ∑ i, cost i = (B.card:ℝ)*500000 + (∑ i, Q i)/(16*(n:ℝ)) := by
    unfold cost
    rw [sum_add_distrib,← sum_div,← sum_filter]
    simp
  have s : (∑ i, ∑ j, (cost i + cost j)) = 10^6 * ((n:ℝ)*B.card) + (∑ i, Q i)/8 := by
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,total]
    field_simp
    <;> ring
  rw [← s,Real.exp_sum,edgeRatios]
  apply prod_le_prod (fun _ _ => prod_nonneg fun _ _ => by split <;> positivity)
  intro i _
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ _ => by split <;> positivity) (fun j _ => bound i j)

theorem edge_aggregation {a : Sample} (J : Deleted a) (τ : Index a → ℝ) (V : NodeList a)
    (G : NameAt a → NameAt a → ℝ) (pos : ∀ i, 0 < τ i) (nonneg : ∀ v u, 0 ≤ G v u)
    (edge : ∀ (i : Fin a.tail.length) (u v : Fin (a.fittedPlan.ks.get i.succ)), u ≠ v →
      u ∈ deletedIn a J i.succ ∨ v ∈ deletedIn a J i.succ →
      ∀ q : NameAt a, q.1 < i.succ →
      ‖1 - V i.succ u / V i.succ v‖ / τ i.succ ≤
        Real.exp (500000 + ((laterBefore a i:ℝ) / (16 * (laterDim a i:ℝ))) *
          (G ⟨i.succ,u⟩ q + G ⟨i.succ,v⟩ q))) :
    (∏ i ∈ Finset.univ.erase (first a), ExteriorProduct.edgeRatios (τ i) (deletedIn a J i) (V i)) ≤
      Real.exp (10^6 * Iterated.price (a:=a) J + (∑ v, ∑ q, G v q)/8) := by
  let Q := fun (i : Index a) (u : Fin (a.fittedPlan.ks.get i)) => ∑ q, G ⟨i,u⟩ q
  have nn (i u) : 0 ≤ Q i u := sum_nonneg fun _ _ => nonneg _ _
  let E := fun i : Index a => 10^6 * ((a.fittedPlan.ks.get i:ℝ) * removed (a:=a) J i) +
    (∑ u, Q i u)/8
  have en (i) : 0 ≤ E i := add_nonneg (by positivity)
    (div_nonneg (sum_nonneg fun u _ => nn i u) (by norm_num))
  have eq : ∑ i, E i = 10^6 * Iterated.price (a:=a) J + (∑ v, ∑ q, G v q)/8 := by
    unfold E Q
    rw [price_eq,sum_add_distrib,← sum_div,← mul_sum,Fintype.sum_sigma]
  have sub : ∑ i ∈ univ.erase (first a), E i ≤ ∑ i, E i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => en i)
  rw [← eq]
  refine le_trans ?_ (Real.exp_le_exp.mpr sub)
  rw [Real.exp_sum]
  refine prod_le_prod (fun i _ => ?_) ?_
  · have tp := pos i
    unfold edgeRatios
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> positivity
  intro i hi
  have hi' := (mem_erase.mp hi).1
  clear hi
  have card : (deletedIn a J i).card = removed (a:=a) J i := by
    rw [← card_deleted,Fintype.card_subtype]
    rfl
  unfold E
  rw [← card]
  apply edge_block (pos i) (fitted_size_pos a i) (deletedIn a J i) (V i) (Q i) (nn i)
  clear card
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim (hi' rfl)
  | succ i =>
    intro u v ne hit
    have bp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
    have np : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
    have e := edge_average (univ.filter (fun q : NameAt a => q.1 < i.succ))
      (fun q => G ⟨i.succ,u⟩ q + G ⟨i.succ,v⟩ q)
      (fun q => add_nonneg (nonneg _ _) (nonneg _ _)) bp np
      (edge_before_count a i) (fun q hq => edge i u v ne hit q (mem_filter.mp hq).2)
    rw [sum_add_distrib,suffix_size] at e
    exact e

#print axioms edge_aggregation
end OPAC038.Torus.Iterated.Fitted.Outside

