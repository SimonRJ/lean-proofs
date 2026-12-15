import FittedPowers
import LaterRatio

/-!
# Upper bounds for the aligned traces on the fitted band

Before the chosen block the weights cost at most their unattenuated
mass. Starting at that block the remaining aligned weight is bounded
by one percent of the prefix times the first exponential. The prefix
at most doubles from one block to the next, while the exponential
shrinks by at least a factor of 64 on the band.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

variable {a : Sample} {f : ℕ → ℕ}

theorem fitted_weight_le (k : ↥(powers a f)) (j : Index a) :
    (fittedSource a f).realWeight k j ≤ (a.fittedPlan.ks.get j:ℝ) := by
  have hd : 0 ≤ (fittedSource a f).depth j := by
    change Fin (a.tail.length+1) at j
    induction j using Fin.cases with
    | zero => exact le_rfl
    | succ i => rw [depth_later]; exact (later_pos a i).le
  rw [FiniteSource.realWeight]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) hd)

theorem aligned_le_rank (k : ↥(powers a f)) :
    (fittedSource a f).aligned k ≤ (WindowLaw.rank a.row:ℝ) :=
  (Finset.sum_le_sum (fun j _ => fitted_weight_le k j)).trans_eq (fitted_rank a)

private theorem band_size (a : Sample) (i : Fin a.tail.length) :
    (laterDim a i:ℝ) ≤ (laterBefore a i:ℝ) / 200 := by
  have p : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have r := (div_le_iff₀ p).mp (laterRatio_bounds a i).2
  have b := (step_small (Saddle.initial a.h) a.S.toSampling).2
  linarith only [r,mul_le_mul_of_nonneg_right b p.le]

private theorem band_next (a : Sample) (i j : Fin a.tail.length)
    (h : j.val = i.val+1) :
    (laterBefore a j:ℝ) ≤ 2*(laterBefore a i:ℝ) := by
  have eq : Finset.univ.filter (fun k : Index a => k < j.succ) =
      insert i.succ (Finset.univ.filter (fun k : Index a => k < i.succ)) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.lt_def,Fin.ext_iff,Fin.val_succ]
    omega
  have ne : i.succ ∉ Finset.univ.filter (fun k : Index a => k < i.succ) := by simp
  rw [← fitted_previous a j, eq]
  erw [sum_insert ne, fitted_previous]
  change (a.tail.get i:ℝ) + laterBefore a i ≤ _
  rw [← suffix_size]
  linarith only [band_size a i,Nat.cast_nonneg (α:=ℝ) (laterBefore a i)]

private theorem band_decay (a : Sample) (k : ℕ) (i j : Fin a.tail.length)
    (lt : i < j) (h : 1 ≤ (k:ℝ)*laterDepth a i) :
    1 ≤ (k:ℝ)*laterDepth a j ∧
    exp (-(k:ℝ)*laterDepth a j) ≤ exp (-(k:ℝ)*laterDepth a i) / 64 := by
  have v := mul_le_mul_of_nonneg_left (laterDepth_stretch a i j lt)
    (Nat.cast_nonneg (α:=ℝ) k)
  constructor
  · linarith only [h,v]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<64),mul_comm]
    have b : 64 ≤ exp ((k:ℝ)*laterDepth a j - k*laterDepth a i) :=
      le_trans (by linarith only [v,h]) (Real.add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

private theorem band_suffix (k : ↥(powers a f)) (n : ℕ) (i : Fin a.tail.length)
    (sz : a.tail.length ≤ i.val+n) (h : 1 ≤ (k.val:ℝ)*laterDepth a i) :
    (∑ j ∈ Finset.univ.filter (fun j : Index a => i.succ ≤ j),
      (fittedSource a f).realWeight k j) ≤
      (laterBefore a i:ℝ) / 100 * exp (-(k.val:ℝ)*laterDepth a i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    let S := Finset.univ.filter (fun j : Index a => i.succ < j)
    have split : Finset.univ.filter (fun j : Index a => i.succ ≤ j) = insert i.succ S := by
      ext j
      simp only [S,mem_filter,mem_univ,true_and,mem_insert,Fin.lt_def,Fin.le_def,Fin.ext_iff]
      omega
    have ne : i.succ ∉ S := by simp [S]
    rw [split]
    erw [sum_insert ne]
    let E := exp (-(k.val:ℝ)*laterDepth a i)
    have ep : 0 ≤ E := (exp_pos _).le
    have here : (fittedSource a f).realWeight k i.succ ≤ (laterBefore a i:ℝ)/200 * E := by
      rw [FiniteSource.realWeight,depth_later]
      change (a.tail.get i:ℝ) * E ≤ _
      rw [← suffix_size]
      exact mul_le_mul_of_nonneg_right (band_size a i) ep
    have rest : (∑ j ∈ S, (fittedSource a f).realWeight k j) ≤
        (laterBefore a i:ℝ)/200 * E := by
      by_cases bi : i.val+1 < a.tail.length
      · let u : Fin a.tail.length := ⟨i.val+1,bi⟩
        have eq : S = Finset.univ.filter (fun j : Index a => u.succ ≤ j) := by
          ext j
          simp only [S,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.le_def,Fin.val_succ,u]
          omega
        rw [eq]
        obtain ⟨hu,de⟩ := band_decay a k.val i u (by exact Nat.lt_succ_self _) h
        have bn := band_next a i u rfl
        have su : a.tail.length ≤ u.val+n := by change a.tail.length ≤ i.val+1+n; omega
        refine (ih u su hu).trans ?_
        refine (mul_le_mul (div_le_div_of_nonneg_right bn (by norm_num : (0:ℝ) ≤ 100)) de
            (exp_pos _).le (by positivity)).trans ?_
        change (2*(laterBefore a i:ℝ))/100 * (E/64) ≤ _
        linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (laterBefore a i)) ep]
      · have empty : S = ∅ := by
          ext j
          have b : j.val < a.tail.length+1 := j.isLt
          have hl : ¬ i.succ < j := by
            change ¬ (i.val+1 < j.val)
            omega
          simp [S,hl]
        rw [empty,sum_empty]
        exact mul_nonneg (by positivity) ep
    refine (add_le_add here rest).trans_eq ?_
    change _ = (laterBefore a i:ℝ)/100 * E
    ring

theorem aligned_on_band_sharp (k : ↥(powers a f)) (i : Fin a.tail.length)
    (h : 1 ≤ (k.val:ℝ)*laterDepth a i) :
    (fittedSource a f).aligned k ≤ (101/100)*(laterBefore a i:ℝ) := by
  have q := band_suffix k a.tail.length i (by omega) h
  have e : exp (-(k.val:ℝ)*laterDepth a i) ≤ 1 :=
    exp_le_one_iff.mpr (by linarith only [h])
  have l := q.trans (mul_le_of_le_one_right (by positivity) e)
  have p := (Finset.sum_le_sum (s:=Finset.univ.filter (fun j : Index a => j < i.succ))
    (fun j _ => fitted_weight_le k j)).trans_eq (fitted_previous a i)
  have b := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Index a => j < i.succ)
    ((fittedSource a f).realWeight k)
  simp only [not_lt] at b
  rw [FiniteSource.aligned,← b]
  linarith only [p,l]

theorem aligned_on_band (k : ↥(powers a f)) (i : Fin a.tail.length)
    (h : 1 ≤ (k.val:ℝ)*laterDepth a i) :
    (fittedSource a f).aligned k ≤ (19/10)*(laterBefore a i:ℝ) :=
  (aligned_on_band_sharp k i h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

#print axioms aligned_le_rank
#print axioms aligned_on_band_sharp
#print axioms aligned_on_band
end OPAC038.Torus.Iterated.Fitted.Outside

