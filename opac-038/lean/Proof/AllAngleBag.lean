import AllExactScaleBase
import AllExactScaleSlack

/-! A finite subfamily of padded tests controls every phase. Discarding
the two smallest frequencies makes the construction insensitive to rounding
the nonintegral reciprocal width. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord
variable {ι : Type} [Fintype ι] {L n : ℕ} {a : ι → Fin n → ℝ} {f : ℕ → ℕ}


theorem bag_mass_padded (h : 0 < L) (size : 4*L ≤ n) (j : Ix L)
    (f : ℕ → ℕ) (pass : passes L (family a) f)
    (cov : ∀ j, ∃ i, a i = weights L n j)
    {s : ℕ} (hb : s ≤ 2*(bag L j).card)
    (enough : 2*budget (Index ι n) ≤ (s:ℝ)*amp^2) :
    (s:ℝ)*amp*L ≤ 2*∑ k ∈ bag L j, (k:ℝ)*f k := by
  obtain ⟨i,e⟩ := cov j
  have b := pass (.inr i)
  rw [family,e,weighted size,var_exact size] at b
  have lo : (bag L j).card * (4*amp) ≤ ∑ k ∈ bag L j, center ((k:ℝ)/L) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    have a := bag_mem _ _ hk
    have := j.1.isLt
    exact mean_lower (by omega) (by omega) h
  simp only [fluct,div_mul_eq_mul_div,Finset.sum_sub_distrib,← Finset.sum_div] at b
  have hc : (s:ℝ) ≤ 2*(bag L j).card := by exact_mod_cast hb
  have e : (0:ℝ) < L := by positivity
  have c : (s:ℝ)*amp ≤ 2*((∑ k ∈ bag L j, (k:ℝ)*f k)/L) := by
    apply le_of_mul_le_mul_left _ amp_pos
    linarith only [enough,(abs_le.mp b).1,mul_le_mul_of_nonneg_left lo amp_pos.le,
      mul_le_mul_of_nonneg_right hc (sq_nonneg amp)]
  rw [← mul_div_assoc,le_div_iff₀ e] at c
  exact c


theorem angle_test_budget (s : ℕ) (big : 2^20*(2+slack ι n) ≤ (s:ℝ)) :
    2*budget (Index ι n) ≤ (s:ℝ)*amp^2 ∧
    8*(1+slack ι n) ≤ (s:ℝ)*amp := by
  have q := slack_nonnegative ι n
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) Tilt.amp_floor 2)
    (Nat.cast_nonneg (α:=ℝ) s)
  have v := mul_le_mul_of_nonneg_left Tilt.amp_floor (Nat.cast_nonneg (α:=ℝ) s)
  unfold slack at big q ⊢
  constructor <;> linarith only [big,q,u,v]

theorem clipped_mass (h : 0 < L) (size : 4*L ≤ n) (j : Ix L)
    (pass : passes L (family a) f) (cov : ∀ j, ∃ i, a i = weights L n j)
    (hf : Profile n f) {s : ℕ} (hs : j.1.val = s) (hb : s ≤ 2*(bag L j).card)
    (big : 2^20*(2+slack ι n) ≤ (s:ℝ)) :
    (s:ℝ)*amp*L ≤ 4*∑ k ∈ (bag L j).filter (fun k => 2*s+2 ≤ k), (k:ℝ)*f k := by
  obtain ⟨hb₀,hb₁⟩ := angle_test_budget s big
  have b := bag_mass_padded h size j f pass cov hb hb₀
  have r : (∑ k ∈ (bag L j).filter (fun k => ¬2*s+2 ≤ k), (k:ℝ)*f k) ≤
      2 * ((L:ℝ)*(1+slack ι n)) := by
    have incl : (bag L j).filter (fun k => ¬2*s+2 ≤ k) ⊆ Ico (2*s) (2*s+2) := by
      intro k hk
      have y := bag_mem j k (mem_filter.mp hk).1
      have z := (mem_filter.mp hk).2
      rw [hs] at y
      exact mem_Ico.mpr ⟨y.1,by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg incl (by intros;positivity)).trans ?_
    refine (sum_le_sum fun k _ => cycle_cap h pass hf le_rfl k).trans_eq ?_
    rw [sum_const,Nat.card_Ico,show 2*s+2-2*s = 2 by omega,nsmul_eq_mul]
    norm_num
  have u := sum_filter_add_sum_filter_not (bag L j) (fun k => 2*s+2 ≤ k)
    (fun k => (k:ℝ)*f k)
  linarith only [b,u,r,mul_le_mul_of_nonneg_right hb₁ (Nat.cast_nonneg (α:=ℝ) L)]

#print axioms bag_mass_padded
#print axioms clipped_mass
end OPAC038.Tilt.ExactDegree
