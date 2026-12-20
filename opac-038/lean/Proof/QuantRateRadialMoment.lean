import QuantRateRadialTaylor

/-! Second weighted radial moment on the fitted later blocks.
The fitted lower bound on the logarithmic scale suffices for
damping, without a further threshold or a restriction on i. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.Radial
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ}

theorem sigma_eighth (a : Sample) (i : Fin a.tail.length) :
    laterSigma a widthJ i ≤ 1/8 := by
  obtain ⟨hc,_,he⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have h := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have low := mul_le_mul_of_nonneg_left hc h.le
  rw [he] at low
  exact le_of_sq_le_sq (by linarith only [low,(laterSigma_step a i).2]) (by norm_num)

theorem second (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length) :
    let s := fittedSource a f
    ∑ k : ↥(powers a f), (s.multiplicity k:ℝ) * (s.realWeight k i.succ / s.aligned k) *
      (((k.val:ℝ)*s.width i.succ)^2 * exp ((k.val:ℝ)*s.width i.succ)) ≤
      20000*(s.size i.succ:ℝ)^2 := by
  intro s
  let σ := laterSigma a widthJ i
  let r := (laterDim a i:ℝ) / (laterBefore a i:ℝ)
  have rp : 0 ≤ r := by unfold r; positivity
  have bp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have entry (k : ↥(powers a f)) :
      (s.multiplicity k:ℝ) * (s.realWeight k i.succ / s.aligned k) *
        (((k.val:ℝ)*s.width i.succ)^2 * exp ((k.val:ℝ)*s.width i.succ)) ≤
      8*r*σ^2 * ((s.multiplicity k:ℝ)*(((s.frequency k:ℝ)*laterDepth a i) *
        exp (-((s.frequency k:ℝ)*laterDepth a i)/4))) := by
    have x : 0 ≤ (s.frequency k:ℝ) * laterDepth a i := mul_nonneg (Nat.cast_nonneg _) (later_pos a i).le
    have e : (k.val:ℝ)*s.width i.succ = ((s.frequency k:ℝ)*laterDepth a i)*σ := by
      rw [show s.width i.succ = laterDepth a i * σ from width_later a f i,mul_assoc]
      rfl
    have b := damp x rp (laterRatio_decay a f i k) (sigma_eighth a i)
    rw [e,mul_assoc]
    refine (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (s.multiplicity k))).trans_eq ?_
    exact mul_left_comm _ _ _
  refine (sum_le_sum (fun k _ => entry k)).trans ?_
  rw [←mul_sum,show s.size i.succ = laterDim a i from (suffix_size a i).symm]
  refine (mul_le_mul_of_nonneg_left (LaterAbel.first_scaled reg i)
    (by positivity : 0 ≤ 8*r*σ^2)).trans ?_
  calc
    _ = 400*r * (σ^2 * a.M) := by ring
    _ ≤ 400*r * (50*(laterBefore a i:ℝ)*laterDim a i) :=
      mul_le_mul_of_nonneg_left (laterSigma_ratio a i) (by positivity)
    _ = _ := by unfold r; field_simp; ring

#print axioms sigma_eighth
#print axioms second
end OPAC038.Torus.Iterated.Fitted.Outside.Radial
