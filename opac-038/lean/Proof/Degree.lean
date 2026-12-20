import Tilt

/-!
# Selecting a degree without a local limit theorem

Compare geometric parameters with their doubles and halves. The explicit
window L²/16 ≤ n ≤ 8L² carries most of the finite weight. Restriction
to a degree is exactly uniform on the multiplicity profiles.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons
variable {N L : ℕ}

def ratio (L N : ℕ) := ∏ i : Fin N, (1+exp (-freq L i))

theorem geom_identity (L N : ℕ) :
    (exp (1/(L:ℝ))-1) * (∑ i : Fin N, exp (-freq L i)) =
      1 - exp (-((N:ℝ)/L)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    change (exp (1/(L:ℝ))-1) * (∑ i : Fin n, exp (-freq L i)) +
      (exp (1/(L:ℝ))-1) * exp (-((↑(n+1:ℕ):ℝ)/L)) = _
    rw [ih,sub_mul,← exp_add,Nat.cast_succ,show 1/(L:ℝ) + -(((n:ℝ)+1)/L) =
      -((n:ℝ)/L) by ring]
    ring

theorem ratio_upper (h : 0 < L) (N : ℕ) : ratio L N ≤ exp L := by
  have e : (0:ℝ) < L := by positivity
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(L:ℝ)))
    (show 0 ≤ ∑ i : Fin N, exp (-freq L i) from
      Finset.sum_nonneg (fun _ _ => (exp_pos _).le))
  have b : 1/(L:ℝ) * (∑ i : Fin N, exp (-freq L i)) ≤ 1 := by
    linarith only [a,geom_identity L N,exp_pos (-((N:ℝ)/L))]
  rw [one_div,inv_mul_le_iff₀ e,mul_one] at b
  refine le_trans ?_ (exp_le_exp.mpr b)
  rw [exp_sum]
  apply Finset.prod_le_prod (fun i _ => by positivity)
  intro i _
  rw [add_comm]
  exact add_one_le_exp _

theorem ratio_lower (h : 2 ≤ L) (big : L ≤ N) :
    exp ((L:ℝ)/8) ≤ ratio L N := by
  have le : (2:ℝ) ≤ L := by exact_mod_cast h
  have e : (0:ℝ) < L := by linarith
  have a : exp (1/(L:ℝ))-1 ≤ 2/L := by
    have z : 1/(L:ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ e]; linarith
    have u := (abs_le.mp (abs_exp_sub_one_sub_id_le
      (show |1/(L:ℝ)| ≤ 1 by rw [abs_of_pos (by positivity)]; linarith))).2
    rw [show (2:ℝ)/L = 2 * (1/L) by ring]
    nlinarith [show 0 < 1/(L:ℝ) by positivity]
  have b : 1/2 ≤ 1 - exp (-((N:ℝ)/L)) := by
    have j : 1 ≤ (N:ℝ)/L := (one_le_div e).mpr (by exact_mod_cast big)
    have u := mul_le_mul_of_nonneg_right (add_one_le_exp ((N:ℝ)/L))
      (exp_pos (-((N:ℝ)/L))).le
    rw [← exp_add,add_neg_cancel,exp_zero] at u
    nlinarith [mul_le_mul_of_nonneg_right j (exp_pos (-((N:ℝ)/L))).le]
  have l := mul_le_mul_of_nonneg_right a
    (show 0 ≤ ∑ i : Fin N, exp (-freq L i) from Finset.sum_nonneg (fun _ _ => (exp_pos _).le))
  rw [geom_identity,div_mul_eq_mul_div] at l
  have u := (le_div_iff₀ e).mp (b.trans l)
  apply le_trans (b := exp (∑ i : Fin N, exp (-freq L i)/2))
  · rw [exp_le_exp,← Finset.sum_div]; linarith only [u]
  rw [exp_sum]
  refine Finset.prod_le_prod (fun i _ => (exp_pos _).le) ?_
  intro i _
  have v : exp (-freq L i) ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (freq_pos (by omega) i).le)
  have m := exp_pos (-freq L i)
  have z : |exp (-freq L i)/2| ≤ 1 := by rw [abs_of_pos (by positivity)];linarith
  nlinarith [(abs_le.mp (abs_exp_sub_one_sub_id_le z)).2]

theorem Z_double (L N : ℕ) : Z L N = Z (2*L) N * ratio (2*L) N := by
  unfold Z ratio
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [mul_comm (1-_) (1+_),← sq_sub_sq,one_pow, pow_two,← exp_add]
  unfold freq
  push_cast
  ring_nf

theorem Z_nonneg (h : 0 < L) (N : ℕ) : 0 ≤ Z L N :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (freq_pos h i).le))

theorem mass_upper (h : 0 < L) (N : ℕ) : ∑ x : Box N, law L x ≤ 1 := by
  simpa [score,variance] using
    (transform (N:=N) h (fun _ => 0) (by intro i; norm_num))

theorem large_degree (h : 0 < L) (x : Box N) (high : 8*L^2 ≤ deg x) :
    law L x ≤ exp (-(L:ℝ)/16) * law (2*L) x := by
  have a : (8:ℝ)*L^2 ≤ deg x := by exact_mod_cast high
  have b : (0:ℝ) < L := by positivity
  rw [law_formula,law_formula,Z_double,mul_assoc,mul_left_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (Z_nonneg (by omega) _)
  refine (mul_le_mul_of_nonneg_right (ratio_upper (by omega : 0<2*L) N)
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  push_cast
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a b.le, pow_nonneg b.le 3]

theorem small_degree {K : ℕ} (h : 2 ≤ L) (half : L = 2*K) (big : L ≤ N)
    (x : Box N) (low : 16*deg x ≤ L^2) :
    law L x ≤ exp (-(L:ℝ)/16) * law K x := by
  have a : (16:ℝ)*deg x ≤ (L:ℝ)^2 := by exact_mod_cast low
  have e : (0:ℝ) < L := by positivity
  have v : (K:ℝ) = (L:ℝ)/2 := by rw [half]; push_cast; ring
  have z : Z K N = Z L N * ratio L N := by rw [Z_double K,← half]
  rw [law_formula,law_formula,z,mul_assoc,mul_left_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (Z_nonneg (by omega) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ratio_lower h big) (exp_pos _).le) (exp_pos _).le)
  rw [v,← exp_add,← exp_add,exp_le_exp]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a e.le]

def band (L n : ℕ) : Prop := L^2 ≤ 16*n ∧ n ≤ 8*L^2

theorem band_mass {K : ℕ} (h : 2 ≤ L) (half : L = 2*K) (size : N = 8*L^2) :
    1 - (N+2:ℝ)*exp (-(L:ℝ)/16) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Box N => decide (L^2 ≤ 16*deg x ∧ deg x ≤ 8*L^2)),
        law L x := by
  have hp : 0<L := by omega
  have big : L ≤ N := by have := Nat.le_self_pow (by decide : 2 ≠ 0) L; omega
  have b : (N:ℝ) = 8*(L:ℝ)^2 := by exact_mod_cast size
  have a := mass_lower (N:=N) hp (D:=(L:ℝ)/16) (by nlinarith [sq_nonneg (L:ℝ)])
  rw [← neg_div] at a
  let P := fun x : Box N => decide (L^2 ≤ 16*deg x ∧ deg x ≤ 8*L^2) = true
  let c := exp (-(L:ℝ)/16)
  have small (x : Box N) (hx : ¬P x) :
      law L x ≤ c * law K x + c * law (2*L) x := by
    simp only [P,decide_eq_true_eq] at hx
    by_cases t : 16*deg x ≤ L^2
    · exact (small_degree h half big x t).trans (le_add_of_nonneg_right
        (mul_nonneg (exp_pos _).le (law_nonneg (by omega) _)))
    · exact (large_degree hp x (by omega)).trans (le_add_of_nonneg_left
        (mul_nonneg (exp_pos _).le (law_nonneg (by omega) _)))
  have t := Finset.sum_filter_add_sum_filter_not Finset.univ P (law L)
  have u : ∑ x ∈ Finset.univ.filter (fun x => ¬P x), law L x ≤ c*1+c*1 := by
    refine (Finset.sum_le_sum fun x hx => small x (mem_filter.mp hx).2).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have piece (j : ℕ) (hj : 0 < j) :
        c * ∑ x ∈ Finset.univ.filter (fun x => ¬P x), law j x ≤ c*1 :=
      mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg (law_nonneg hj)).trans
        (mass_upper hj N)) (exp_pos _).le
    exact add_le_add (piece K (by omega)) (piece (2*L) (by omega))
  change 1-((N:ℝ)+2)*c ≤ ∑ x ∈ Finset.univ.filter P, law L x
  unfold c at *
  linarith only [a,t,u]

def degrees (L : ℕ) := (Finset.range (8*L^2+1)).filter (fun n => L^2 ≤ 16*n)

def inRange (L : ℕ) (x : Box N) := decide (L^2 ≤ 16*deg x ∧ deg x ≤ 8*L^2)

theorem disintegrate (hN : N = 8*L^2) (bad : (ℕ → ℕ) → Bool) :
    (∑ n ∈ degrees L,
      (((columns n).filter bad).length:ℝ) * (Z L N * exp (-((n:ℝ)/L)))) =
    ∑ x ∈ Finset.univ.filter (fun x : Box N => inRange L x = true ∧
      bad (decode x) = true), law L x := by
  let s := Finset.univ.filter (fun x : Box N => inRange L x = true ∧ bad (decode x) = true)
  have hm (x : Box N) (hx : x ∈ s) : deg x ∈ degrees L := by
    simp only [s,mem_filter,inRange,decide_eq_true_eq] at hx
    simp only [degrees,mem_filter,mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (t:=degrees L) hm (law L)]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [degrees,mem_filter,mem_range] at hn
  rw [← fiber L n (show n ≤ N by omega)]
  congr 1
  ext x
  simp only [s,mem_filter,mem_univ,inRange,decide_eq_true_eq]
  constructor
  · rintro ⟨_,e,t⟩
    exact ⟨⟨trivial,⟨by omega,by omega⟩,t⟩,e⟩
  · rintro ⟨⟨_,_,t⟩,e⟩
    exact ⟨trivial,e,t⟩

theorem between {K : ℕ} (h : 2 ≤ L) (half : L = 2*K) (size : N = 8*L^2)
    (small : ((N:ℝ)+2)*exp (-(L:ℝ)/16) ≤ 1/2)
    (bad : (ℕ → ℕ) → Bool)
    (rare : (∑ x ∈ Finset.univ.filter (fun x : Box N => bad (decode x) = true),
      law L x) ≤ 1/4000) :
    ∃ n, band L n ∧ 1000*((columns n).filter bad).length ≤ p n := by
  have lo := disintegrate size (fun _ => true)
  simp only [List.filter_true, and_true] at lo
  have sp : 1/2 ≤ ∑ n ∈ degrees L, (p n : ℝ) * (Z L N * exp (-((n:ℝ)/L))) := by
    unfold p
    rw [lo]
    exact le_trans (by linarith only [small] :
      1/2 ≤ 1-((N:ℝ)+2)*exp (-(L:ℝ)/16)) (band_mass h half size)
  have up := disintegrate size bad
  by_contra! contra
  have c : (∑ n ∈ degrees L, (p n : ℝ) * (Z L N * exp (-((n:ℝ)/L)))) ≤
      1000 * (∑ n ∈ degrees L, (((columns n).filter bad).length:ℝ) *
        (Z L N * exp (-((n:ℝ)/L)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    simp only [degrees,mem_filter,mem_range] at hn
    have e := (contra n (show band L n by unfold band;omega)).le
    rw [← mul_assoc (1000:ℝ)]
    exact mul_le_mul_of_nonneg_right (show (p n:ℝ) ≤ 1000*(((columns n).filter bad).length:ℝ) by exact_mod_cast e)
      (mul_nonneg (Z_nonneg (by omega : 0<L) N) (exp_pos _).le)
  rw [up] at c
  have a := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.univ.filter (fun x : Box N => inRange L x = true ∧ bad (decode x) = true)) ⊆
      Finset.univ.filter (fun x : Box N => bad (decode x) = true) by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩)
    (fun x _ _ => law_nonneg (by omega : 0<L) x)
  linarith only [c,a,sp,rare]

end OPAC038.Tilt
