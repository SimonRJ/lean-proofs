import AllScaleDefinition

/-! Uniform bounds for the heights of every block preceding the first crossing.
The margin is proportional to 1 - γ. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}


structure Allowed (γ : ℝ) (n R b : ℕ) : Prop where
  wide : N n ≤ R
  below : (R:ℝ) < goal γ n
  pos : 0 < b
  small : (b:ℝ) ≤ 2*v n*R

theorem radii (h : Ready γ n) (p : 1 ≤ l) (le : l ≤ L) :
    (M n)^(-(2:ℝ)/3) ≤ depth n L l ∧ depth n L l ≤ 1 := by
  have m : 1 ≤ M n := by linarith only [h.big]
  rw [depth,if_neg (by omega : l ≠ 0)]
  constructor
  · exact rpow_le_rpow_of_exponent_le m (le_add_of_nonneg_right (by positivity))
  · apply rpow_le_one_of_one_le_of_nonpos m
    have a : (l:ℝ) ≤ L := by exact_mod_cast le
    have b : (l:ℝ)/(3*(L+1)) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

theorem depth_pos (h : Ready γ n) (p : 1 ≤ l) : 0 < depth n L l := by
  rw [depth,if_neg (by omega : l ≠ 0)]
  exact Real.rpow_pos_of_pos h.mass _

theorem slack_pos (h : Ready γ n) : 0 < slack γ := by
  unfold slack; linarith only [h.small]

theorem Allowed.R_pos (u : Allowed γ n R b) : 0 < R :=
  lt_of_lt_of_le (by unfold N;positivity) u.wide

theorem Allowed.rank_le (h : Ready γ n) (u : Allowed γ n R b) : (R:ℝ) ≤ √(M n) :=
  u.below.le.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (c_lt h.small).le)

theorem coefficient (h : Ready γ n) (u : Allowed γ n R b) :
    γ/alpha + slack γ ≤ log (1+(b:ℝ)/R)/(alpha*((b:ℝ)/R)) ∧
    log (1+(b:ℝ)/R)/(alpha*((b:ℝ)/R)) ≤ 1 := by
  let p := (b:ℝ)/R
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have bp := u.pos
  have pp : 0 < p := by unfold p;positivity
  have ap : 0 < alpha := by linarith only [alpha_bounds.1]
  have ps : p ≤ 2 * v n := (div_le_iff₀ r).mpr u.small
  have a : γ + slack γ*alpha ≤ 1-p := by
    have t := mul_le_mul_of_nonneg_left alpha_bounds.2 (slack_pos h).le
    have q := h.tiny
    unfold slack at t q ⊢
    linarith only [t,q,ps,pp]
  have s : (1-p)*p ≤ log (1+p) := by
    apply le_trans _ (log_ratio pp.le)
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ p^3 by positivity]
  change γ/alpha + slack γ ≤ log (1+p)/(alpha*p) ∧ log (1+p)/(alpha*p) ≤ 1
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · rw [← mul_assoc,add_mul,div_mul_cancel₀ _ ap.ne']
    exact (mul_le_mul_of_nonneg_right a pp.le).trans s
  · linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+p),
      mul_le_mul_of_nonneg_right alpha_bounds.1 pp.le]

theorem height_bounds (h : Ready γ n) (u : Allowed γ n R b) (p : 1 ≤ l) (L : ℕ) :
    slack γ * M n ≤ ideal n L l R b * (depth n L l * R) ∧
    ideal n L l R b * (depth n L l * R) ≤ M n := by
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have bp := u.pos
  have ap : 0 < alpha := by linarith only [alpha_bounds.1]
  have d := depth_pos (L:=L) h p
  have g : ideal n L l R b * (depth n L l * R) + (R:ℝ)^2 =
      M n*(log (1+(b:ℝ)/R)/(alpha*((b:ℝ)/R))) := by
    unfold ideal
    field_simp;ring
  have w := pow_le_pow_left₀ r.le u.below.le 2
  rw [goal,mul_pow,c,sq_sqrt (div_nonneg h.pos.le ap.le),sq_sqrt h.mass.le] at w
  constructor
  · linarith only [g,w,mul_le_mul_of_nonneg_left (coefficient h u).1 h.mass.le]
  · linarith only [g,sq_nonneg (R:ℝ),mul_le_mul_of_nonneg_left (coefficient h u).2 h.mass.le]

theorem ideal_large (h : Ready γ n) (u : Allowed γ n R b) (p : 1 ≤ l) (le : l ≤ L) :
    8 ≤ ideal n L l R b := by
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have q : 8 ≤ slack γ * √(M n) := by
    have g : U n ≤ √(M n) :=
      (h.small_log.trans (le_self_pow₀ (by linarith only [h.depth] : 1 ≤ Tn n)
        (by decide : 10 ≠ 0))).trans h.root_bound
    have w := mul_le_mul h.tiny g h.tall_pos.le (slack_pos h).le
    linarith only [w,h.scale]
  have z := mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg (M n))
  rw [mul_assoc,Real.mul_self_sqrt h.mass.le] at z
  have v := mul_le_mul_of_nonneg_right (radii h p le).2 r.le
  apply le_of_mul_le_mul_right _ (mul_pos (depth_pos (L:=L) h p) r)
  linarith only [z,v,u.rank_le h,(height_bounds h u p L).1]

theorem rounded (h : Ready γ n) (u : Allowed γ n R b) (p : 1 ≤ l) (le : l ≤ L) :
    1 < H n L l R b ∧ |(H n L l R b:ℝ) - ideal n L l R b| ≤ 1/2 := by
  let y := ideal n L l R b
  have b1 : 8 ≤ y := ideal_large h u p le
  have w := Nat.lt_floor_add_one (y+1/2)
  have z := Nat.floor_le (by linarith : 0 ≤ y+1/2)
  change 1 < ⌊y+1/2⌋₊ ∧ |(⌊y+1/2⌋₊:ℝ) - y| ≤ 1/2
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact_mod_cast (show (1:ℝ) < ⌊y+1/2⌋₊ by linarith)

#print axioms height_bounds
#print axioms rounded
end OPAC038.AllScale
