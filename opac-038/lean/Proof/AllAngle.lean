import AllAngleBands
import AllAngleScale

/-! The two angular floors hold on exactly the same simultaneous event.
The intermediate width need not come from an integer geometric scale. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord
variable {ι : Type} [Fintype ι] {L n : ℕ} {a : ι → Fin n → ℝ} {f : ℕ → ℕ}


theorem angle_high : ∀ᶠ n : ℕ in atTop, ∀ (J : Type) [Fintype J] (a : J → Fin n → ℝ)
    (f : ℕ → ℕ), Profile n f → passes (lengthScale n) (family a) f →
    (∀ j, ∃ i, a i = weights (lengthScale n) n j) →
    (2+slack J n)^9 ≤ (lengthScale n:ℝ) →
    ∀ z : Chord.Circle, angleConstant*√(n:ℝ)*(min 1 (√(n:ℝ)*‖z.val-1‖))^2 ≤
        ∑ k ∈ Ioc (lowEnd n) n, (Sweep.cycles f k:ℝ)*(D z.val k)^2 := by
  filter_upwards [angular_bands,low_bound,eventually_ge_atTop (1:ℕ)] with n H b hn
  intro J inst a f hf pass cov tiny z
  have h : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  have q : (√(n:ℝ))^((1:ℝ)/3) ≤ √(n:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  refine (H J a f hf pass cov tiny _ q le_rfl z).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (by intros;positivity))
  intro k hk
  obtain ⟨m,lo,_⟩ := mem_filter.mp hk
  have c : (128:ℝ)*lowEnd n ≤ (lengthScale n:ℝ) := by exact_mod_cast b
  have e : (lowEnd n:ℝ) < k := by linarith only [lo,h,c,length_le hn]
  exact mem_Ioc.mpr ⟨by exact_mod_cast e,(mem_Icc.mp m).2⟩

theorem angle_band : ∀ᶠ n : ℕ in atTop, ∀ (J : Type) [Fintype J] (a : J → Fin n → ℝ)
    (f : ℕ → ℕ), Profile n f → passes (lengthScale n) (family a) f →
    (∀ j, ∃ i, a i = weights (lengthScale n) n j) →
    (2+slack J n)^9 ≤ (lengthScale n:ℝ) →
    ∀ d t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3) ≤ d → d ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
    t ≤ 2*d → ∀ z : Chord.Circle,
    exp (-4)*angleConstant*√(n:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(D z.val k)^2 := by
  filter_upwards [angular_bands,intermediate_fit,eventually_ge_atTop (1:ℕ)] with n H b hn
  intro J inst a f hf pass cov tiny d t dl du ht z
  have h : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  obtain ⟨dp,lo,hi,hu⟩ := intermediate_scale h dl du
  have v := H J a f hf pass cov tiny _ lo hu z
  rw [show (1/d)*‖z.val-1‖ = ‖z.val-1‖/d by ring] at v
  have r := mul_le_mul_of_nonneg_left v (exp_pos (-4)).le
  rw [← mul_assoc,← mul_assoc,Finset.mul_sum] at r
  let J' := (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d)
  have incl : bandZone n (1/d) ⊆ J' := by
    intro k hk
    obtain ⟨m,l,u⟩ := mem_filter.mp hk
    have km := (mem_Icc.mp m).1
    have p : k ≤ lowEnd n := Nat.le_floor (u.trans
      ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans b))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,p⟩,l,u.trans_eq (by ring)⟩
  refine r.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)))
  apply sum_le_sum
  intro k hk
  have u := (mem_filter.mp (incl hk)).2.2
  have e : -4 ≤ -(k:ℝ)*t := by
    linarith only [(le_div_iff₀ dp).mp u,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k)]
  rw [← mul_assoc,mul_comm (exp (-4))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e)
    (Nat.cast_nonneg _)) (sq_nonneg _)

#print axioms angle_high
#print axioms angle_band
end OPAC038.Tilt.ExactDegree
