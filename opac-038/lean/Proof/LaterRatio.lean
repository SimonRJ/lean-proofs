import LaterWidth
import WidthIntegral

/-! Uniform later-block estimates for the fitted sample and actual
moment integral. The nearest odd choice and the ordinary ceilings
both have additive error at most one. -/

noncomputable section
open Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw

private theorem ceil_tail {M A : ℕ} {t : List ℕ}
    (h : Tail M A t) (hs : 0 < step M) (i : Fin t.length) :
    |(t.get i:ℝ) - step M * ((A + (t.take i.val).sum:ℕ):ℝ)| ≤ 1 := by
  induction h with
  | stop => exact Fin.elim0 i
  | more p t _ _ ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [List.get_cons_zero,Fin.val_zero,List.take_zero,List.sum_nil,Nat.add_zero]
      have w := Nat.ceil_lt_add_one (by positivity : 0 ≤ step M * (p:ℝ))
      have l := Nat.le_ceil (step M * (p:ℝ))
      rw [abs_le]; constructor <;> linarith only [w,l]
    | succ j =>
      simpa only [Fin.val_succ,List.get_cons_succ,List.take_succ_cons,
        List.sum_cons,Nat.add_assoc] using ih j

theorem laterRounding (a : Sample) (i : Fin a.tail.length) :
    |(laterDim a i:ℝ) - step a.M * laterBefore a i| ≤ 1 := by
  have hs := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have z : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  rw [suffix_size,laterBefore]
  revert i
  rw [z]
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [List.get_cons_zero,Fin.val_zero,List.take_zero,List.sum_nil,Nat.add_zero]
    have pos : 0 < step a.M * (Saddle.startBlock a.M:ℝ) := by
      unfold Saddle.startBlock; positivity
    obtain ⟨_,x,y⟩ := odd_bounds pos
    change (second a.M:ℝ) - 1 < _ at x
    change _ ≤ (second a.M:ℝ) + 1 at y
    rw [abs_le]; constructor <;> linarith only [x,y]
  | succ j =>
    simpa only [Fin.val_succ,List.get_cons_succ,List.take_succ_cons,List.sum_cons,
      Nat.add_assoc,Saddle.startBlock] using ceil_tail a.g.follows hs j

theorem laterRatio_bounds (a : Sample) (i : Fin a.tail.length) :
    step a.M/2 ≤ laterRatio a i ∧ laterRatio a i ≤ 2 * step a.M := by
  have h := abs_le.mp (laterRounding a i)
  have hi : 16 ≤ (laterDim a i:ℝ) := by
    rw [suffix_size]
    exact_mod_cast (a.all_large (k:=a.tail.get i)
      (show a.tail.get i ∈ a.ks from List.mem_cons_of_mem _ (List.get_mem _ _)))
  have hp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  rw [laterRatio,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [h.1,h.2,hi]

theorem laterSigma_step (a : Sample) (i : Fin a.tail.length) :
    0 < laterSigma a widthJ i ∧ laterSigma a widthJ i ^ 2 ≤ 50 * step a.M := by
  have bd := Bands.sharp_rank a
  have big := big_M a.S.toSampling
  have mp : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by omega)
  obtain ⟨_,_,hi,lo,_⟩ := laterSigma_bounds a i widthJ widthJ_bounds bd
  refine ⟨lt_of_lt_of_le (by positivity) lo,hi.trans ?_⟩
  obtain ⟨ha,hb,hs⟩ := laterRank a i
  have cp : 200*((laterBefore a i:ℝ)+(laterDim a i:ℝ))^2 ≤ 129*(a.M:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hs 2)).trans bd
  have hp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (laterDim a i:ℝ) := by exact_mod_cast hb
  have ap : 0 < (laterBefore a i:ℝ) + laterDim a i := by positivity
  have w : (laterBefore a i:ℝ)*((laterBefore a i:ℝ)+laterDim a i) ≤ a.M := by
    nlinarith only [cp,mp,mul_nonneg hb'.le ap.le]
  have rat := (div_le_iff₀ hp).mp (laterRatio_bounds a i).2
  rw [div_le_iff₀ mp]
  linarith only [mul_le_mul_of_nonneg_right rat ap.le,
    mul_le_mul_of_nonneg_left w (step_small (Saddle.initial a.h) a.S.toSampling).1.le]

theorem laterSigma_small {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      ∀ i : Fin a.tail.length, laterSigma a widthJ i < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp ((50/ε^2)^3))
  refine ⟨m,?_⟩
  intro a am i
  have hm' := Real.log_lt_log (Real.exp_pos _) (hm.trans_le (by exact_mod_cast am : (m:ℝ) ≤ a.M))
  rw [Real.log_exp] at hm'
  obtain ⟨hc,heq,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have low : 50/ε^2 < Saddle.cube a.M := by
    by_contra! h
    have b := (pow_le_pow_left₀ (by linarith : 0 ≤ Saddle.cube a.M) h 3)
    rw [heq] at b
    exact (not_lt_of_ge b) hm'
  have v := (div_lt_iff₀ (by positivity)).mp low
  have b := mul_lt_mul_of_pos_right v (step_small (Saddle.initial a.h) a.S.toSampling).1
  have q := (laterSigma_step a i).2
  by_contra! hn
  linarith only [q,pow_le_pow_left₀ he.le hn 2,b,congrArg (fun x => x*ε^2) hw]

#print axioms laterRounding
#print axioms laterRatio_bounds
#print axioms laterSigma_step
#print axioms laterSigma_small
end OPAC038.Torus.Iterated.Fitted.Outside

