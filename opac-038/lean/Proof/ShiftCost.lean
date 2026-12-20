import TailClosure

/-!
# Paying for the logarithmic growth of top pairs

Angles in this file are measured in turns before multiplication by 2πk.
The bound is uniform from the edge of the retained arc up to a half turn.
-/

noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Tilt.Moments Tilt.Sweep Tilt.Growth Torus Clipped Outlier

variable {u n M : ℕ} {f : ℕ → ℕ} {H x : ℝ}

/-- Distance from the clipped pivot in units of the top length scale. -/
def scaled (M : ℕ) (x : ℝ) := |x| * (M:ℝ) * √(M:ℝ) / Saddle.startBlock M

theorem radius_le_iff (S : Sampling (index u) n M) :
    radius M H ≤ |x| ↔ H ≤ scaled M x := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  have np : 0 < (Saddle.startBlock M:ℝ) := by unfold Saddle.startBlock;positivity
  rw [radius,scaled,div_le_iff₀ (by positivity),le_div_iff₀ np,mul_assoc |x|]

theorem scaled_log (S : Sampling (index u) n M) (turn : |x| ≤ 1/2) :
    log (1+2*scaled M x) ≤ 3 * min (scaled M x) (Saddle.T M) := by
  have z : 0 ≤ scaled M x := by unfold scaled;positivity
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  apply le_min
  · linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+2*scaled M x),z]
  have m : 3 ≤ (M:ℝ) := by exact_mod_cast (show 3 ≤ M by have := big_M S;omega)
  have p : 1 ≤ (M:ℝ) := by linarith
  have n1 : (1:ℝ) ≤ Saddle.startBlock M := by
    exact_mod_cast (show 1 ≤ Saddle.startBlock M by change 0 < Saddle.startBlock M;unfold Saddle.startBlock;positivity)
  have rt : √(M:ℝ) ≤ M := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have b : scaled M x ≤ (M:ℝ)^2 := by
    unfold scaled
    apply (div_le_self (by positivity) n1).trans
    rw [sq]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (by linarith)) rt
      (by positivity) (by positivity)
  have q : 1+2*scaled M x ≤ (M:ℝ)^3 := by
    linarith only [b,mul_le_mul_of_nonneg_right m (sq_nonneg (M:ℝ)),one_le_pow₀ p (n:=2)]
  apply (Real.log_le_log (by positivity) q).trans
  rw [log_pow,Saddle.T]
  norm_num

/-- Truncate the quadratic scale at log M so that the small-frequency
    estimate still applies even for angles far from the pivot. -/
theorem truncated_cost (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (p : 0 < scaled M x) (turn : |x| ≤ 1/2) :
    (Saddle.startBlock M:ℝ)^2 * (min (scaled M x) (Saddle.T M))^2 ≤
      1048576 * cost (index u) (standard M) f x := by
  let L := min (scaled M x) (Saddle.T M)
  have a : 0 < L := lt_min p (by linarith only [Saddle.large h S])
  have b : L ≤ Saddle.T M := min_le_right _ _
  have e : radius M L ≤ |x| := (radius_le_iff S).mpr (min_le_left _ _)
  have j : standard M ≤ scale (index u) := by
    have := (cutoffs S (standard_range (big_M S))).2
    omega
  have w := floor_cost S.big g j (top_cut h S a b).pos (top_small h S a b) e turn
  change (Saddle.startBlock M:ℝ)^2 * L^2 ≤ _
  linarith only [w,scale_energy S hf g L]

/-- A logarithmic charge for one top outlier. The bound is uniform in the
    selected degree, the admissible profile and the outlier location. -/
theorem log_cost (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M)
    (out : radius M H ≤ |x|) (turn : |x| ≤ 1/2) :
    (Saddle.startBlock M:ℝ)^2 * log (1+2*scaled M x) ≤
      cost (index u) (standard M) f x / 100 := by
  have e := (radius_le_iff S).mp out
  let L := min (scaled M x) (Saddle.T M)
  have l : 10^9 ≤ L := large.trans (le_min e size)
  have b : 104857600 * log (1+2*scaled M x) ≤ L^2 := by
    have t : log (1+2*scaled M x) ≤ 3 * L := scaled_log S turn
    linarith only [t,l,mul_le_mul_of_nonneg_right l (show 0 ≤ L by linarith only [l])]
  have c : (Saddle.startBlock M:ℝ)^2 * L^2 ≤
      1048576 * cost (index u) (standard M) f x :=
    truncated_cost h S hf g (by linarith only [large,e]) turn
  linarith only [c,mul_le_mul_of_nonneg_left b (sq_nonneg (Saddle.startBlock M:ℝ))]

/-- The exact aggregate drift still has a quadratic reserve after paying
    four logarithmic terms per label per outlier. No smallness of the
    actual wave sums is assumed. -/
theorem weyl_payment (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M)) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    exponent (index u) (standard M) f R X I +
      4 * (Saddle.startBlock M:ℝ) * (∑ i ∈ Iᶜ, log (1+2*scaled M (X i))) ≤
        -((Iᶜ.card:ℝ)*Saddle.startBlock M*H^2)/8388608 := by
  intro R I X
  have pos : 0 < H := by linarith
  have np : 0 < (Saddle.startBlock M:ℝ) := by unfold Saddle.startBlock;positivity
  have j : standard M ≤ scale (index u) := by
    have := (cutoffs S (standard_range (big_M S))).2
    omega
  have out (i) (hi : i ∈ Iᶜ) : R ≤ |X i| := by
    rw [show X i = rel (U i - pivot R U) from rfl,abs_rel,← dist_eq_norm]
    apply le_of_not_gt
    intro e
    exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,e.le⟩)
  have turn (i) : |X i| ≤ 1/2 := by
    rw [show X i = rel (U i - pivot R U) from rfl,abs_rel]
    simpa using (AddCircle.norm_le_half_period 1 (x:=U i - pivot R U) one_ne_zero)
  have a := sum_le_sum (s:=Iᶜ) (fun i hi =>
    log_cost h S hf g large size (out i hi) (turn i))
  rw [← Finset.mul_sum,← Finset.sum_div] at a
  have b := sum_le_sum (s:=Iᶜ) (fun i hi =>
    floor_cost S.big g j (top_cut h S pos size).pos (top_small h S pos size)
      (out i hi) (turn i))
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum] at b
  have e : (Saddle.startBlock M:ℝ)^2 * H^2 / 262144 ≤ energy (index u) (standard M) f R :=
    scale_energy S hf g H
  have c := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) Iᶜ.card)
  change (Iᶜ.card:ℝ)*energy (index u) (standard M) f R ≤ _ at b
  rw [exponent_eq,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [a,b,c,show 0 ≤ (Iᶜ.card:ℝ)*(Saddle.startBlock M:ℝ)^2*H^2 by positivity]

end OPAC038.Shift

