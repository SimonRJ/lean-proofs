import AllScaleTop
import AllExactScalePaper

/-! Width control relative to the previous total and the highest
occupied power, uniform at every fixed radius. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

open Tilt.ExactDegree

theorem sigma_scaled (h : Ready γ n) (u : Allowed γ n R b) {D : ℝ}
    (small : (48*(D+1))^2*(2*v n) ≤ slack γ) :
    sigma n R b * (D+1) * (48*√(M n)) ≤ (R:ℝ) := by
  have k := h.mass
  have r : 0 < (R:ℝ) := by exact_mod_cast u.R_pos
  have b := (sigma_bounds h u).2.2.2.1.trans
    (mul_le_mul_of_nonneg_left u.small r.le)
  apply le_of_sq_le_sq _ r.le
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt k.le]
  apply le_of_mul_le_mul_left _ (slack_pos h)
  linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg (R:ℝ)),
    mul_le_mul_of_nonneg_left b (sq_nonneg (48*(D+1)))]

theorem later_short (hγ : 0 < γ) (h1 : γ < 1) (D : ℝ) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ i : Fin (B n :: t).length,
        |later n t i| * (D+1) ≤ depth n (B n :: t).length (i.val+1) *
          before n t i / (48*√(M n)) := by
  have k : Tendsto (fun n => (48*(D+1))^2*(2*v n)) atTop (𝓝 0) := by
    simpa using (v_small.const_mul 2).const_mul ((48*(D+1))^2)
  have u : 0 < slack γ := by unfold slack;linarith
  filter_upwards [ready hγ h1,k.eventually (gt_mem_nhds u)] with n h b
  intro t p i
  have d := depth_pos (L:=(B n :: t).length) (l:=i.val+1) h (by omega)
  have a := sigma_scaled h (valid h p i).1 (D:=D) b.le
  have mp := h.mass
  rw [abs_of_pos (show 0 < later n t i from (widths h p i).1),le_div_iff₀ (by positivity)]
  unfold later tau
  linarith only [mul_le_mul_of_nonneg_left a d.le]

theorem top_short (hγ : 0 < γ) (h1 : γ < 1) {D : ℝ} (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ f, Profile n f → rejected n f = false →
      CMT 4200 n * (|topTau n f| * (D+1)) ≤ 1/24 := by
  let A := 256028+16*(4200:ℝ)
  have ap : 0 < A := by unfold A;norm_num
  filter_upwards [ready hγ h1,top_width hγ h1,
    T_large.eventually (eventually_ge_atTop (24*200*A*(D+1)))] with n h t b
  intro f hf ok
  obtain ⟨sp,_,q⟩ := t f hf ok
  have z : 1 ≤ Tn n := by linarith only [h.depth]
  have m := h.mass
  have g := b.trans (le_self_pow₀ z (by decide : 4 ≠ 0))
  rw [abs_of_pos sp]
  change A*M n*Tn n * (topTau n f * (D+1)) ≤ _
  have q₀ := h.depth_pos
  have e := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ Tn n*M n*topTau n f)
  rw [show Tn n^4*(Tn n*M n*topTau n f) = Tn n^5*M n*topTau n f by ring] at e
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 24*200)
  convert e.trans q using 1 <;> ring

#print axioms later_short
#print axioms top_short
end OPAC038.AllScale
