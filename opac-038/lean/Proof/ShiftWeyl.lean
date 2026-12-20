import ShiftCost
import ShiftChord

/-!
# Top Weyl factors at the clipped pivot

Each directed factor meeting an outlier is normalised by one top length.
The larger offset pays for the pair. This avoids taking the logarithm
of a potentially vanishing factor.
-/

noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Tilt.Moments Tilt.Sweep Tilt.Growth Torus Clipped Outlier

variable {u n M N : ℕ} {f : ℕ → ℕ} {H x : ℝ}

def price (M : ℕ) (X : Fin N → ℝ) (I : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ I then 0 else 100 + 2*log (1+2*scaled M (X i))

theorem price_nn (M : ℕ) (X : Fin N → ℝ) (I : Finset (Fin N)) (i : Fin N) :
    0 ≤ price M X I i := by
  have p : 0 ≤ scaled M (X i) := by unfold scaled;positivity
  have a : 0 ≤ log (1+2*scaled M (X i)) := log_nonneg (by linarith)
  unfold price
  split <;> positivity

theorem price_exp (S : Sampling (index u) n M) (x : ℝ) :
    192*|x|/radius M 1 ≤ exp (100+2*log (1+2*scaled M x)) := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  have np : 0 < (Saddle.startBlock M:ℝ) := by unfold Saddle.startBlock;positivity
  have p : 0 ≤ scaled M x := by unfold scaled;positivity
  have a : 0 ≤ log (1+2*scaled M x) := log_nonneg (by linarith)
  have b : 192*|x|/radius M 1 = 192*scaled M x := by
    unfold radius scaled
    field_simp
    ring
  rw [b]
  apply le_trans _ (exp_le_exp.mpr (show 100+log (1+2*scaled M x) ≤
    100+2*log (1+2*scaled M x) by linarith only [a]))
  rw [Real.exp_add,Real.exp_log (by positivity)]
  linarith only [p,mul_le_mul_of_nonneg_right (Real.add_one_le_exp 100)
    (show 0 ≤ 1+2*scaled M x by positivity)]

theorem price_pair (S : Sampling (index u) n M) (X : Fin N → ℝ) (I : Finset (Fin N))
    (out : ∀ i, i ∉ I ↔ radius M H < |X i|) (i j : Fin N) (hit : i ∉ I ∨ j ∉ I) :
    64*(|X i-X j|+radius M H)/radius M 1 ≤ exp (price M X I i + price M X I j) := by
  have a : ∃ k, k ∉ I ∧ |X i| ≤ |X k| ∧ |X j| ≤ |X k| ∧
      price M X I k ≤ price M X I i + price M X I j := by
    rcases le_total |X i| |X j| with c|c
    · refine ⟨j,?_,c,le_rfl,le_add_of_nonneg_left (price_nn _ _ _ _)⟩
      exact hit.elim (fun e => (out j).mpr (lt_of_lt_of_le ((out i).mp e) c)) id
    · refine ⟨i,?_,le_rfl,c,le_add_of_nonneg_right (price_nn _ _ _ _)⟩
      exact hit.elim id (fun e => (out i).mpr (lt_of_lt_of_le ((out j).mp e) c))
  obtain ⟨k,hk,hi,hj,le⟩ := a
  apply le_trans _ (exp_le_exp.mpr le)
  rw [price,if_neg hk]
  apply le_trans _ (price_exp S (X k))
  apply div_le_div_of_nonneg_right _ (by unfold radius;positivity)
  linarith only [hi,hj,(out k).mp hk,abs_sub (X i) (X j)]

theorem price_sum (M : ℕ) (X : Fin N → ℝ) (I : Finset (Fin N)) :
    (∑ i, ∑ j, (price M X I i + price M X I j)) =
    200*(Iᶜ.card:ℝ)*N + 4*(N:ℝ)*(∑ i ∈ Iᶜ, log (1+2*scaled M (X i))) := by
  have total : (∑ i, price M X I i) =
      (Iᶜ.card:ℝ)*100 + 2*(∑ i ∈ Iᶜ, log (1+2*scaled M (X i))) := by
    have a : ∑ i ∈ I, price M X I i = 0 := sum_eq_zero fun i hi => by simp [price,hi]
    have b : (∑ i ∈ Iᶜ, price M X I i) =
        (∑ i ∈ Iᶜ, (100+2*log (1+2*scaled M (X i)))) :=
      sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
    rw [← sum_add_sum_compl I (price M X I),a,zero_add,b,
      sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum]
  simp_rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,total]
  ring

theorem price_budget (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M)) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    (∑ i, ∑ j, (price M X I i + price M X I j)) + exponent (index u) (standard M) f R X I ≤
      -((Iᶜ.card:ℝ)*Saddle.startBlock M*H^2)/16777216 := by
  intro R I X
  rw [price_sum]
  have a : exponent (index u) (standard M) f R X I +
      4 * (Saddle.startBlock M:ℝ) * (∑ i ∈ Iᶜ, log (1+2*scaled M (X i))) ≤
        -((Iᶜ.card:ℝ)*Saddle.startBlock M*H^2)/8388608 :=
    weyl_payment h S hf g large size U
  have b : 200*16777216 ≤ H^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) large 2]
  linarith only [a,mul_le_mul_of_nonneg_left b
    (show 0 ≤ (Iᶜ.card:ℝ)*Saddle.startBlock M by positivity)]

/-- Directed factors with distinct endpoints, at least one outside I.
    On a pair with both endpoints in I the multiplier is one. -/
def touched (M : ℕ) (X s a : Fin N → ℝ) (I : Finset (Fin N)) :=
  ∏ i, ∏ j, if i ≠ j ∧ (i ∉ I ∨ j ∉ I)
    then ‖1 - node X s a i / node X s a j‖ / radius M 1 else 1

theorem touched_nonneg (M : ℕ) (X s a : Fin N → ℝ) (I : Finset (Fin N)) :
    0 ≤ touched M X s a I := by
  unfold touched radius
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> positivity

theorem touched_bound (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (X s a : Fin N → ℝ) (I : Finset (Fin N))
    (out : ∀ i, i ∉ I ↔ radius M H < |X i|)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000) :
    touched M X s a I ≤ exp (∑ i, ∑ j, (price M X I i + price M X I j)) := by
  have r : 0 ≤ radius M 1 := by unfold radius;positivity
  rw [touched,Real.exp_sum]
  apply prod_le_prod (fun _ _ => prod_nonneg fun _ _ => by split <;> positivity)
  intro i _
  rw [Real.exp_sum]
  apply prod_le_prod (fun _ _ => by split <;> positivity)
  intro j _
  split
  · next v =>
      exact (div_le_div_of_nonneg_right (node_pair h S pos size X s a hs ha i j) r).trans
        (price_pair S X I out i j v.2)
  · exact Real.one_le_exp_iff.mpr (add_nonneg (price_nn _ _ _ _) (price_nn _ _ _ _))

/-- The logarithmic drift pays for the actual directed factors at the
    clipped pivot, leaving an explicit negative exponent. -/
theorem narrow_weyl (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M))
    (s a : Fin (Saddle.startBlock M) → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    touched M X s a I * exp (exponent (index u) (standard M) f R X I) ≤
      exp (-((Iᶜ.card:ℝ)*Saddle.startBlock M*H^2)/16777216) := by
  intro R I X
  have out (i) : i ∉ I ↔ radius M H < |X i| := by
    simp only [I,inside,mem_filter,mem_univ,true_and,not_le,X,offsets,abs_rel,← dist_eq_norm]
    rfl
  have b := touched_bound h S (by linarith : 0 < H) size X s a I out hs ha
  apply (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (price_budget h S hf g large size U)

end OPAC038.Shift

