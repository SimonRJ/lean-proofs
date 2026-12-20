import AllFlexMomentBase

/-! Uniform moment and calibration estimates for the enlarged class of scales. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.Flex
open Singletons

namespace Moments
open OPAC038.Tilt.Moments (diff empirical expected abel)
variable (σ : ScaleData) {d n M : ℕ} {f : ℕ → ℕ}

theorem degree (S : Sampling σ d n M) (hf : Profile n f) (g : Estimates σ d f) :
    |(n:ℝ) - σ.scale d * partialMean (σ.scale d) (cutoff σ d)| ≤ error σ d := by
  obtain ⟨a,b⟩ := range_cut σ S.big
  have w : weight (cutoff σ d) f = n := by
    have eq := hf.2.2
    unfold weight at *
    rcases le_total n (cutoff σ d) with hn|hn
    · rw [Divisor.extend _ hn (by intro i hi;rw [hf.2.1 i hi,mul_zero])]
      exact eq
    · rw [Divisor.extend _ hn (by intro i hi;rw [outside σ g i hi,mul_zero])] at eq
      exact eq
  simpa only [w] using g.exactCenter (cutoff σ d) a b

theorem envelope_prefix (hd : 64 ≤ d) (g : Estimates σ d f) {j : ℕ}
    (hj : j ≤ cutoff σ d) :
    |∑ i ∈ Finset.range j, diff (σ.scale d) f i| ≤ error σ d := by
  have nn : 0 ≤ factor d := by unfold factor; positivity
  by_cases h : j = 0
  · simp [h];unfold error; positivity
  have a := g.exactCenter j (by omega) (hj.trans (range_cut σ hd).2)
  rw [weight_eq,partialMean,Finset.mul_sum,← Finset.sum_sub_distrib] at a
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hj)) (by positivity)) nn)

theorem power (m : ℕ) (hd : 64 ≤ d) (g : Estimates σ d f) :
    |empirical m (cutoff σ d) f - expected m (cutoff σ d) (σ.scale d)| ≤
      2*(cutoff σ d:ℝ)^m*error σ d := by
  let a := fun i : ℕ => ((i:ℝ)+1)^m
  have mon : Monotone a := by
    intro i j hij
    exact pow_le_pow_left₀ (by positivity : (0:ℝ)≤(i:ℝ)+1)
      (show (i:ℝ)+1 ≤ (j:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hij 1) m
  have a₀ : ∀ i, 0 ≤ a i := fun i => by unfold a;positivity
  have e : 0 ≤ error σ d := by unfold error factor; positivity
  have b := abel (q:=cutoff σ d) a (diff (σ.scale d) f) mon a₀ e
    (fun _ hj => envelope_prefix σ hd g hj)
  have z : a (cutoff σ d - 1) = (cutoff σ d:ℝ)^m := by
    unfold a
    rw [Nat.cast_sub (range_cut σ hd).1,Nat.cast_one, sub_add_cancel]
  rw [z] at b
  unfold empirical expected
  rw [← Finset.sum_sub_distrib]
  simp only [a,diff,mul_sub,← mul_assoc] at b
  simp only [pow_succ,← mul_assoc]
  exact b

theorem continuation (m : ℕ) (g : Estimates σ d f) {T : ℕ} (t : cutoff σ d ≤ T) :
    empirical m T f = empirical m (cutoff σ d) f := by
  unfold empirical
  symm
  apply Finset.sum_subset (Finset.range_mono t)
  intro i _ h
  rw [outside σ g _ (by have := mt Finset.mem_range.mpr h;omega)]
  simp

theorem second (hd : 64 ≤ d) (g : Estimates σ d f) :
    |empirical 1 (cutoff σ d) f - expected 1 (cutoff σ d) (σ.scale d)| ≤
      2*(cutoff σ d:ℝ)*error σ d := by simpa only [pow_one] using power σ 1 hd g

theorem fourth (hd : 64 ≤ d) (g : Estimates σ d f) :
    |empirical 3 (cutoff σ d) f - expected 3 (cutoff σ d) (σ.scale d)| ≤
      2*(cutoff σ d:ℝ)^3*error σ d := power σ 3 hd g

/-- The degree scale is governed by a deterministic finite sum. -/
theorem calibrated (S : Sampling σ d n M) (hf : Profile n f) (g : Estimates σ d f) :
    |(M:ℝ)^2 - σ.scale d*partialMean (σ.scale d) (cutoff σ d)| ≤ (M:ℝ)+error σ d := by
  have a : (M:ℝ)*M ≤ n+M := by exact_mod_cast S.lowerSquare
  have b : (n:ℝ) ≤ (M:ℝ)*M+M := by exact_mod_cast S.upperSquare
  exact (abs_sub_le _ (n:ℝ) _).trans (add_le_add
    (by rw [abs_le,pow_two]; constructor <;> linarith) (degree σ S hf g))


#print axioms degree
#print axioms calibrated
#print axioms power
#print axioms fourth
end Moments
end OPAC038.Tilt.Flex
