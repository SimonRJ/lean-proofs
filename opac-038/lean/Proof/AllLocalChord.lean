import AllLocalReserve
import AllIntegralGapEdge

/-! Absorb the chord divided by the actual later width using the
same local reserve that occurs in the product over physical nodes. -/
noncomputable section
open Filter Real Topology
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Torus.Iterated.Fitted.Outside (widthJ widthJ_bounds)
variable {γ : ℝ}

theorem width_room (hg : 0 < γ) (hu : γ < 1) :
    ∀ᶠ n in atTop, ∀ R b, Allowed γ n R b →
      ((R:ℝ)+b)^2 < M n / Limit.alpha ∧
      16*10^16*(b:ℝ) ≤ tolerance γ*(R:ℝ) := by
  have lim : Tendsto (fun n => (1+2*v n)^2*γ) atTop (𝓝 γ) := by
    simpa using (((v_small.const_mul 2).const_add 1).pow 2).mul_const γ
  have cost : Tendsto (fun n => (16:ℝ)*10^16*(2*v n)) atTop (𝓝 0) := by
    simpa using (v_small.const_mul 2).const_mul ((16:ℝ)*10^16)
  have ep : 0 < tolerance γ := by unfold tolerance;linarith only [hu]
  filter_upwards [ready hg hu,lim.eventually (gt_mem_nhds hu),
    cost.eventually (gt_mem_nhds ep)] with n h lt small
  intro R b a
  have big := h.mass
  have vpos := h.step_pos
  have r := Nat.cast_nonneg (α:=ℝ) R
  constructor
  · have top : (R:ℝ)+b ≤ (1+2*v n)*goal γ n := by
      have m := mul_le_mul_of_nonneg_left a.below.le (by positivity : 0 ≤ 1+2*v n)
      linarith only [m,a.small]
    have q := pow_le_pow_left₀ (by positivity) top 2
    have id : (goal γ n)^2 = γ * (M n/Limit.alpha) := by
      change (√(γ/Limit.alpha)*√(M n))^2 = _
      rw [mul_pow,Real.sq_sqrt (div_pos hg Limit.alpha_pos).le,sq_sqrt big.le]
      ring
    rw [mul_pow,id,←mul_assoc] at q
    exact q.trans_lt (mul_lt_of_lt_one_left (div_pos big Limit.alpha_pos) lt)
  have t := mul_le_mul_of_nonneg_right small.le r
  linarith only [t,a.small]

theorem local_chord (hg : 0 < γ) (hu : γ < 1) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
    ∀ row f, ∀ i : Fin (B n :: t).length, ∀ z : Tilt.Arc.C,
    let r := before n t i
    let b := dim n t i
    let s := source n t row f
    ‖z.val-1‖ / tau n (t.length+1) (i.val+1) r b ≤
      10^18 * exp ((r:ℝ)/(16*b)*localReserve γ s i z) := by
  filter_upwards [ready hg hu,width_room hg hu] with n h room
  intro t p row f i z r b s
  have a : Allowed γ n r b := (valid h p i).1
  have rp : 0 < (r:ℝ) := by exact_mod_cast a.R_pos
  have bp : 0 < (b:ℝ) := by exact_mod_cast a.pos
  have pos := div_pos bp rp
  obtain ⟨lo,hi⟩ := widthJ_bounds pos
  obtain ⟨w,gap⟩ := room r b a
  let d := depth n (t.length+1) (i.val+1)
  have dp : 0 < d := depth_pos h (by omega)
  have ep : 0 < tolerance γ := by unfold tolerance;linarith only [hu]
  have v := Gap.fitted_chord rp bp w lo hi (div_nonneg (norm_nonneg (z.val-1)) dp.le) ep gap
  have previous : s.previous i.succ = (r:ℝ) := prev _ _ _ _ _
  unfold localReserve
  rw [previous]
  rw [div_pow,show ∀ x y z : ℝ, x / y / z = x / (y*z) by intros; ring] at v
  exact v

#print axioms width_room
#print axioms local_chord
end OPAC038.AllScale
