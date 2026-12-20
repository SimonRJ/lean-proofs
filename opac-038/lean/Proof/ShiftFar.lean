import ShiftWeyl

/-!
# Additional decay at distant top offsets

At a separation of at least 1/M the angular detector is saturated.  We
retain this gain after paying for the directed factors meeting outliers.
-/

noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Tilt.Moments Tilt.Sweep Tilt.Growth Torus Clipped Outlier

variable {u n M N : ℕ} {f : ℕ → ℕ} {H x : ℝ}

/-- Integrating on opposite sides of x avoids any small-angle loss. -/
theorem sine_lower (lo : 0 ≤ x) (hi : x ≤ π/2) : 2*x ≤ π*sin x := by
  have l := continuous_cos.intervalIntegrable (μ:=MeasureTheory.volume) 0 x
  have r := continuous_cos.intervalIntegrable (μ:=MeasureTheory.volume) x (π/2)
  have ea := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => Saddle.sineDerivative a) l
  have eb := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => Saddle.sineDerivative a) r
  have a := intervalIntegral.integral_mono_on lo (intervalIntegrable_const (c:=cos x)) l
    (fun t ht => cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos]) ht.2)
  have b := intervalIntegral.integral_mono_on hi r (intervalIntegrable_const (c:=cos x))
    (fun t ht => cos_le_cos_of_nonneg_of_le_pi lo (by linarith [ht.2,pi_pos]) ht.1)
  rw [ea,intervalIntegral.integral_const,smul_eq_mul,sin_zero] at a
  rw [eb,intervalIntegral.integral_const,smul_eq_mul,sin_pi_div_two] at b
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left b lo]

theorem chord_lower (turn : |x| ≤ 1/2) : 4*|x| ≤ ‖(unit x).val-1‖ := by
  have b : 2*|x| ≤ sin (π*|x|) := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    have c : π*|x| ≤ π/2 := by
      linarith only [mul_le_mul_of_nonneg_left turn Real.pi_pos.le]
    linarith only [sine_lower (by positivity) c]
  have w := chord_identity x 1
  simp only [Chord.D,pow_one,omegaK,Nat.cast_one,one_mul,loss] at w
  rw [← cos_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_assoc,cos_two_mul] at w
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  linarith only [w,sin_sq_add_cos_sq (π*|x|),pow_le_pow_left₀ (by positivity) b 2]

theorem level_one (S : Sampling (index u) n M)
    (far : 1/(M:ℝ) ≤ |x|) (turn : |x| ≤ 1/2) :
    Chord.level (scale (index u)) (unit x).val = 1 := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  have b : (M:ℝ) ≤ 4*scale (index u) := by exact_mod_cast S.scaleUpper
  apply min_eq_left
  linarith only [(div_le_iff₀ mp).mp far,mul_le_mul_of_nonneg_right b (abs_nonneg x),
    mul_le_mul_of_nonneg_left (chord_lower turn) (Nat.cast_nonneg (α:=ℝ) (scale (index u)))]

theorem far_cost_sharp (S : Sampling (index u) n M) (g : Estimates (index u) f)
    (far : 1/(M:ℝ) ≤ |x|) (turn : |x| ≤ 1/2) :
    (M:ℝ) ≤ 1073741824 * cost (index u) (standard M) f x := by
  have j : standard M ≤ scale (index u) := by
    have := (cutoffs S (standard_range (big_M S))).2
    omega
  have b : (M:ℝ) ≤ 4*scale (index u) := by exact_mod_cast S.scaleUpper
  have a := Outlier.detect S.big g j x
  rw [level_one S far turn,one_pow,mul_one] at a
  linarith only [a,b,mul_le_mul_of_nonneg_right Outlier.amp_floor
    (Nat.cast_nonneg (α:=ℝ) (scale (index u)))]

theorem far_cost (S : Sampling (index u) n M) (g : Estimates (index u) f)
    (far : 1/(M:ℝ) ≤ |x|) (turn : |x| ≤ 1/2) :
    (M:ℝ) ≤ 17179869184 * cost (index u) (standard M) f x := by
  linarith only [far_cost_sharp S g far turn,Nat.cast_nonneg (α:=ℝ) M]

def farSet (M : ℕ) (X : Fin N → ℝ) (I : Finset (Fin N)) :=
  Iᶜ.filter fun i => 1/(M:ℝ) ≤ |X i|

theorem far_sum (S : Sampling (index u) n M) (g : Estimates (index u) f)
    (X : Fin N → ℝ) (I : Finset (Fin N)) (turn : ∀ i, |X i| ≤ 1/2) :
    (farSet M X I).card*(M:ℝ) ≤
      1073741824*(∑ i ∈ Iᶜ, cost (index u) (standard M) f (X i)) := by
  have z := sum_le_sum (s:=farSet M X I) fun i hi =>
    far_cost_sharp S g (x:=X i) (mem_filter.mp hi).2 (turn i)
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum] at z
  exact z.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => cost_nn _ _ _ _) (by norm_num))

theorem price_far (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M)) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    (∑ i, ∑ j, (price M X I i + price M X I j)) + exponent (index u) (standard M) f R X I ≤
      -((Iᶜ.card:ℝ)*Saddle.startBlock M*H^2)/16777216 -
      (farSet M X I).card*(M:ℝ)/(274877906944*Saddle.startBlock M) := by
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
  have d := far_sum S g X I turn
  have base : 200*16777216 ≤ H^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) large 2]
  have tax := mul_le_mul_of_nonneg_left base
    (show 0 ≤ (Iᶜ.card:ℝ)*(Saddle.startBlock M:ℝ)^2 by positivity)
  have cut : (farSet M X I).card*(M:ℝ)/(274877906944*Saddle.startBlock M) =
      ((farSet M X I).card*(M:ℝ)/137438953472) / (2*Saddle.startBlock M) := by
    field_simp
    exact .inl (by ring)
  rw [price_sum,exponent_eq,cut,le_sub_iff_add_le,add_assoc,← add_div,
    add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [a,b,c,d,tax,show 0 ≤ (Iᶜ.card:ℝ)*(Saddle.startBlock M:ℝ)^2*H^2 by positivity]

/-- The same quadratic penalty as in narrow_weyl, plus a separate
    contribution at each top offset whose absolute value reaches 1/M. -/
theorem narrow_weyl_far (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Estimates (index u) f)
    (large : 10^9 ≤ H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M))
    (s a : Fin (Saddle.startBlock M) → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    touched M X s a I * exp (exponent (index u) (standard M) f R X I) ≤
      exp (-((Iᶜ.card:ℝ)*Saddle.startBlock M*H^2)/16777216 -
        (farSet M X I).card*(M:ℝ)/(274877906944*Saddle.startBlock M)) := by
  intro R I X
  have out (i) : i ∉ I ↔ radius M H < |X i| := by
    simp only [I,inside,mem_filter,mem_univ,true_and,not_le,X,offsets,abs_rel,← dist_eq_norm]
    rfl
  have b := touched_bound h S (by linarith : 0 < H) size X s a I out hs ha
  apply (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (price_far h S hf g large size U)

end OPAC038.Shift

