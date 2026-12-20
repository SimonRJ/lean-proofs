import QuantLaterPrefix
import QuantLaterVariation

/-! Uniform quadrature error before taking the ideal integral limit.
Removing the singleton costs at most one in each prefix. -/
noncomputable section
open Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Outside.IdealAbel
open Shift Tilt Tilt.Sweep Tilt.Growth

variable {a : Sample} {f : ℕ → ℕ}

def err (f : ℕ → ℕ) (s d : ℝ) (k : ℕ) :=
  d * (((k:ℝ)+1) * Sweep.cycles f (k+1) - s)

theorem sum_err (reg : Sweep.Regular (index a.u) a.M f) (s d : ℝ) (j : ℕ) :
    ∑ k ∈ range j, err f s d k =
      d * (((OPAC038.weight j f:ℝ) - j*s) - if 0 ∈ range j then 1 else 0) := by
  have e (k : ℕ) : ((k:ℝ)+1) * Sweep.cycles f (k+1) =
      ((k:ℝ)+1)*f (k+1) - if k=0 then 1 else 0 := by
    by_cases h : k=0
    · subst k
      rw [Sweep.cycles, if_pos (by decide : 0+1=1),Nat.cast_sub reg.singleton.1]
      norm_num
    · simp [Sweep.cycles,h]
  simp only [err,e,← mul_sum,sum_sub_distrib,Tilt.weight_eq,sum_ite_eq', sum_const,
    card_range,nsmul_eq_mul]
  ring

theorem prefix_err (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (i : Fin a.tail.length) (j : ℕ) :
    Y a * |∑ k ∈ range j, err f (a.M/Saddle.alpha) (laterDepth a i) k| ≤
      (21*a.M) * (1+laterDepth a i*j)^2 := by
  have hd := later_pos a i
  have hy := Y_pos a
  have t := normalized_prefix a hf reg i j
  have h := (ratio_facts a i).2.2
  have mp : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  have hh : |if 0 ∈ range j then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  rw [sum_err reg, abs_mul, abs_of_pos hd,← mul_assoc,mul_comm (Y a)]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_pos hd hy).le).trans
  rw [mul_add]
  have b := (mul_le_of_le_one_right (mul_pos hd hy).le hh).trans h
  have r : 1 ≤ (a.M:ℝ) * (1+laterDepth a i*j)^2 := by
    exact one_le_mul_of_one_le_of_one_le mp
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  dsimp only at t
  linarith only [t,b,r]

theorem quadrature (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (i : Fin a.tail.length) {r : ℕ} (hr : r=1 ∨ r=2) (N : ℕ) :
    let p := laterRatio a i
    let d := laterDepth a i
    let s := (a.M:ℝ)/Saddle.alpha
    Y a * |(∑ k ∈ range N, ((d*((k:ℝ)+1))^(r-1) * q p (d*((k:ℝ)+1))) *
      (d*(((k:ℝ)+1) * Sweep.cycles f (k+1)))) -
      s*(∑ k ∈ range N, d*(d*((k:ℝ)+1))^(r-1) * q p (d*((k:ℝ)+1)))| ≤ 6720*a.M := by
  have mp : 0 < (a.M:ℝ) := by
    exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  have p := laterRatio_bounds a i
  have d := step_small (Saddle.initial a.h) a.S.toSampling
  have hp : 0 < laterRatio a i := by linarith only [p.1,d.1]
  have h1 : laterRatio a i ≤ 1 := by linarith only [p.2,d.2]
  have u := finite hp h1 hr (later_pos a i) (Y_pos a)
    (mul_pos (by norm_num : (0:ℝ) < 21) mp) _ (prefix_err hf reg i) N
  apply le_trans _ (u.trans_eq (by ring))
  dsimp only
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine le_of_eq (congrArg (fun z : ℝ => Y a * |z|) (Finset.sum_congr rfl ?_))
  intro k _
  unfold w err
  ring

#print axioms quadrature
end OPAC038.Torus.Iterated.Fitted.Outside.IdealAbel

