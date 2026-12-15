import JointSelection

/-! A weighted pigeonhole argument at variable precision. It needs
only the rejection probability at the tilted law on the same band. -/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Sweep
open Singletons

variable {L N u n d : ℕ}

theorem band_choice {K k : ℕ} (h : 2 ≤ L) (half : L = 2*K) (size : N = 8*L^2)
    (small : ((N:ℝ)+2)*exp (-(L:ℝ)/16) ≤ 1/4)
    (bad : (ℕ → ℕ) → Bool)
    (rare : (k:ℝ)*(∑ x ∈ Finset.univ.filter (fun x : Box N => bad (decode x) = true),
      law L x) ≤ 1/2) :
    ∃ n, band L n ∧ k*((columns n).filter bad).length ≤ p n := by
  have lo := disintegrate size (fun _ => true)
  simp only [List.filter_true, and_true] at lo
  have sp : 3/4 ≤ ∑ n ∈ degrees L, (p n : ℝ) * (Z L N * exp (-((n:ℝ)/L))) := by
    unfold p
    rw [lo]
    exact le_trans (by linarith only [small] :
      3/4 ≤ 1-((N:ℝ)+2)*exp (-(L:ℝ)/16)) (band_mass h half size)
  have up := disintegrate size bad
  by_contra! contra
  have c : (∑ n ∈ degrees L, (p n : ℝ) * (Z L N * exp (-((n:ℝ)/L)))) ≤
      (k:ℝ) * (∑ n ∈ degrees L, (((columns n).filter bad).length:ℝ) *
        (Z L N * exp (-((n:ℝ)/L)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    simp only [degrees,mem_filter,mem_range] at hn
    have e := (contra n (show band L n by unfold band;omega)).le
    rw [← mul_assoc (k:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (show (p n:ℝ) ≤ (k:ℝ)*(((columns n).filter bad).length:ℝ) by exact_mod_cast e)
      (mul_nonneg (Z_nonneg (by omega : 0<L) N) (exp_pos _).le)
  rw [up] at c
  have a := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.univ.filter (fun x : Box N => inRange L x = true ∧ bad (decode x) = true)) ⊆
      Finset.univ.filter (fun x : Box N => bad (decode x) = true) by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩)
    (fun x _ _ => law_nonneg (by omega : 0<L) x)
  exact (show ¬(3:ℝ)/4 ≤ 1/2 by norm_num)
    (sp.trans (c.trans ((mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans rare)))

theorem joint_choice {k : ℕ} (h : 64 ≤ d) (hk : 1000 ≤ k) (big : k ≤ d)
    (rare : (∑ x ∈ Finset.univ.filter (fun x : Box (width d) => reject d (decode x) = true),
      law (scale d) x) ≤ 1/(2000*((d:ℝ)+1))) :
    ∃ n M, Joint d n M ∧ k*((columns n).filter (reject d)).length ≤ p n := by
  obtain ⟨a,b⟩ := scale_big h
  have z : 1000000 ≤ scale d := by unfold PartitionTail.threshold PartitionTail.slack at a;omega
  have half : scale d = 2 * 2^(8*d-1) := by
    rw [scale,← pow_succ', Nat.sub_add_cancel (by omega : 1≤8*d)]
  have size : width d = 8*(scale d)^2 := rfl
  have m : (k:ℝ)*(1/(2000*((d:ℝ)+1))) ≤ 1/2 := by
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (k:ℝ) ≤ d by exact_mod_cast big, Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨n,u,v⟩ := band_choice (by omega : 2 ≤ scale d) half size
    (wide2 z size) (reject d) ((mul_le_mul_of_nonneg_left rare (Nat.cast_nonneg _)).trans m)
  obtain ⟨M,f,g⟩ := nearest n
  obtain ⟨i,j,r⟩ := square_bounds a u f g
  have lo := Typical.filter_le (columns n) (lost d) (reject d)
    (by intro x _ t; simp [reject,t])
  have sel := (Nat.mul_le_mul_right ((columns n).filter (reject d)).length hk).trans v
  exact ⟨n,M,⟨⟨h,u,j,r,i,f,g,(Nat.mul_le_mul_left 1000 lo).trans sel⟩,sel⟩,v⟩

#print axioms band_choice
#print axioms joint_choice
end OPAC038.Tilt.Sweep
