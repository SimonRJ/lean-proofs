import SliceAmbient

/-!
Integrate an arbitrary near-full trace slice inside the ambient cube.
All coordinates have the same Gaussian parameter before and after deletion.
The fluctuation in this comparison uses the centred retained list.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Slice
open Powers
variable {N d : ℕ} {R s : ℝ}

def level (d : ℕ) (s R : ℝ) :=
  {v : Fin d → ℝ | restorePair (s,v) ∈ cube (d+1) R}

theorem level_cont (s : ℝ) (d : ℕ) : Continuous (fun v : Fin d → ℝ => restorePair (s,v)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [restorePair_zero]
    exact continuous_const.sub (continuous_finset_sum _ fun i _ => continuous_apply i)
  | succ j =>
    simp only [restorePair_succ]
    exact (continuous_apply j).add continuous_const

theorem level_compact (d : ℕ) (s R : ℝ) : IsCompact (level d s R) := by
  apply (cube_compact d (R + |s/((d:ℝ)+1)|)).of_isClosed_subset
    ((cube_compact (d+1) R).isClosed.preimage (level_cont s d))
  intro v h
  apply cube_iff.mpr
  intro i
  have a := cube_iff.mp (show restorePair (s,v) ∈ cube (d+1) R from h) i.succ
  rw [restorePair_succ] at a
  simpa only [add_sub_cancel_right] using
    (abs_sub (v i + s/((d:ℝ)+1)) (s/((d:ℝ)+1))).trans (add_le_add_right a _)

theorem exp_five_ninths : exp (5/9) ≤ 2 := by
  have h : exp (5/18) ≤ 18/13 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [show (5:ℝ)/9 = 5/18+5/18 by norm_num,exp_add]
  exact (mul_le_mul h h (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem slice_bound (le : d+1 ≤ N) (near : 9*N ≤ 10*(d+1)) (hr : 1 ≤ R) (s : ℝ) :
    exp (s^2/2) * (∫ v in level d s R,
      weight N (restorePair (s,v)) * moment N (d+1) R (restorePair (0,v))) ≤
      30 * Z (gaussian N (3*R)) (d+1) := by
  have pn : 1 ≤ N := by omega
  let D := cube (d+1) (3*R)
  let B := level d s R
  let I := Set.Icc (-1:ℝ) 1
  let F := fun x : E d => weight N x * moment N (d+1) R (center x)
  let G := fun v : Fin d → ℝ =>
    weight N (restorePair (s,v)) * moment N (d+1) R (restorePair (0,v))
  let H := D.indicator F
  have dc : IsCompact D := cube_compact _ _
  have bc : IsCompact B := level_compact _ _ _
  have ic : IsCompact I := isCompact_Icc
  have fi : Integrable H :=
    (((weight_cont N).mul ((moment_cont pn hr d).comp (center_cont _))).continuousOn.integrableOn_compact
      dc).integrable_indicator dc.measurableSet
  have gi : Integrable (B.indicator G) :=
    ((((weight_cont N).comp (level_cont s d)).mul
      ((moment_cont pn hr d).comp (section_cont d))).continuousOn.integrableOn_compact
      bc).integrable_indicator bc.measurableSet
  have ii : Integrable (I.indicator (fun _ => (1:ℝ))) :=
    (continuous_const.continuousOn.integrableOn_compact ic).integrable_indicator ic.measurableSet
  have hi : Integrable (H ∘ pairEquiv d) (volume.prod volume) :=
    ((pairEquiv_preserving d).integrable_comp_emb (pairEquiv d).measurableEmbedding).mpr fi
  have w :
      2 * (exp (s^2/2) * ∫ v in B, G v) ≤ 2 * (∫ x in D, F x) := by
    have j := (ii.mul_prod gi).const_mul (exp (s^2/2))
    have v := hi.const_mul 2
    have eqH : (∫ x, (H ∘ pairEquiv d) x ∂volume.prod volume) = ∫ x, H x :=
      (pairEquiv_preserving d).integral_comp' H
    have a := integral_mono j v
    rw [integral_const_mul,integral_const_mul,integral_prod_mul,
      eqH,integral_indicator ic.measurableSet,
      integral_indicator bc.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at a
    have il : volume.real I = 2 := by
      rw [measureReal_def,Real.volume_Icc]
      norm_num
    rw [il,mul_left_comm (exp _) 2] at a
    rw [← integral_indicator dc.measurableSet]
    apply a
    rintro ⟨g,y⟩
    have nh : 0 ≤ H (restorePair (g,y)) := Set.indicator_nonneg
      (fun x _ => mul_nonneg (weight_nonneg _ _) (exp_pos _).le) _
    simp only [Pi.le_def,Function.comp_apply,pairEquiv_apply]
    by_cases hg : g ∈ I
    · rw [Set.indicator_of_mem hg,one_mul]
      by_cases hy : y ∈ B
      · have hg' : |g| ≤ 1 := abs_le.mpr hg
        have hD : restorePair (g,y) ∈ D :=
          cube_iff.mpr (restore_box hr hg' (cube_iff.mp
            (show restorePair (s,y) ∈ cube (d+1) R from hy)))
        unfold H
        rw [Set.indicator_of_mem hy,Set.indicator_of_mem hD]
        unfold G F
        rw [restore_center,← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((restore_cost le near s hg' y).trans
          (mul_le_mul_of_nonneg_right exp_five_ninths (weight_nonneg _ _))) (exp_pos _).le
      · rw [Set.indicator_of_not_mem hy,mul_zero]
        exact mul_nonneg (by norm_num) nh
    · rw [Set.indicator_of_not_mem hg,zero_mul,mul_zero]
      exact mul_nonneg (by norm_num) nh
  exact (le_of_mul_le_mul_left w (by norm_num : (0:ℝ)<2)).trans (ambient pn hr d)

theorem zero_slice_upper (hr : 1 ≤ R) (d : ℕ) :
    (∫ v in sectionBox d R,
      weight (d+1) (restorePair (0,v)) * moment (d+1) (d+1) R (restorePair (0,v))) ≤
      30 * Z (gaussian (d+1) (3*R)) (d+1) := by
  simpa only [level,sectionBox,zero_pow (by decide : 2≠0),zero_div,exp_zero,one_mul] using
    slice_bound (d:=d) le_rfl (by omega) hr 0

end OPAC038.Compact.Slice
