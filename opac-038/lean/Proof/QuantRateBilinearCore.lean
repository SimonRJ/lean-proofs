import QuantLogSource

/- Exact integration against one or two empirical measures, with the
restored coordinate counted in each occurrence of the top list. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference

variable {a : Sample} {R : ℝ} {K : ℂ × ℂ → ℂ}

theorem drift_grid_integrable (hR : 1 ≤ R) (i : Block a) (x : Coord a i) {F : ℂ → ℂ}
    (hf : Integrable F (laws a R i)) :
    drift R i x F = (∑ k, F (grid R i x k)) -
      (a.fittedPlan.ks.get i:ℂ) * ∫ z, F z ∂laws a R i := by
  haveI := prob a hR i
  have re : (fun z : ℂ => F (z.re:ℂ)) =ᵐ[laws a R i] F := by
    filter_upwards [support_real (Outside.width a i) hR] with z hz
    have e : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz.2]
    rw [e]
  have e : reference (full i x).n R = laws a R i := by rw [full_size]; rfl
  have h (k : Fin (full i x).n) :
      (∫ z, delta (full i x).points R F k z ∂reference (full i x).n R) =
        F (clip R ((full i x).points k)) - ∫ z, F z ∂laws a R i := by
    unfold delta
    rw [e,integral_sub (integrable_const _) (hf.congr re.symm),integral_congr_ae re]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have eq : (∑ k, F (clip R ((full i x).points k))) = ∑ j, F (grid R i x j) :=
    (Equiv.sum_comp (finCongr (list_size i x).symm)
      (fun k => F (clip R ((full i x).points k)))).symm
  unfold drift
  simp_rw [h]
  rw [sum_sub_distrib,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,list_size]

theorem drift_grid (hR : 1 ≤ R) (i : Block a) (x : Coord a i) {F : ℂ → ℂ}
    (hf : ContinuousOn F (closedBall 0 R)) :
    drift R i x F = (∑ k, F (grid R i x k)) -
      (a.fittedPlan.ks.get i:ℂ) * ∫ z, F z ∂laws a R i :=
  drift_grid_integrable hR i x (ref_int hR (width_pos a i) hf)

theorem kernel_integrable (hR : 1 ≤ R) (hK : ContinuousOn K (disk (4*R)))
    (i j : Block a) : Integrable K ((laws a R i).prod (laws a R j)) := by
  haveI := prob a hR i
  haveI := prob a hR j
  have h : ∀ᵐ z ∂(laws a R i).prod (laws a R j), z ∈ disk (4*R) := by
    have u : ∀ᵐ z ∂(laws a R i).prod (laws a R j), ‖z.1‖ ≤ R :=
      Measure.quasiMeasurePreserving_fst.ae (Outside.FittedReference.support a hR i)
    have v : ∀ᵐ z ∂(laws a R i).prod (laws a R j), ‖z.2‖ ≤ R :=
      Measure.quasiMeasurePreserving_snd.ae (Outside.FittedReference.support a hR j)
    filter_upwards [u,v] with z hu hv
    exact ⟨mem_closedBall_zero_iff.mpr (by linarith),mem_closedBall_zero_iff.mpr (by linarith)⟩
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact ContinuousOn.integrableOn_compact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hK

theorem kernel_swap (hR : 1 ≤ R) (hK : ContinuousOn K (disk (4*R)))
    (i j : Block a) :
    (∫ u, ∫ v, K (u,v) ∂laws a R j ∂laws a R i) =
      ∫ v, ∫ u, K (u,v) ∂laws a R i ∂laws a R j := by
  haveI := prob a hR i
  haveI := prob a hR j
  have h := kernel_integrable hR hK i j
  exact (integral_prod K h).symm.trans (integral_prod_symm K h)

theorem kernel_contrast (hR : 1 ≤ R) (hK : ContinuousOn K (disk (4*R)))
    (i j : Block a) (u v : ℝ) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    (∫ z, KernelPair.sample (fun s t => K (s,t)) (fun _ => u) Complex.re
      (fun _ => v) Complex.re z ∂(laws a R i).prod (laws a R j)) =
      (K (u,v) - ∫ x, K (x,v) ∂laws a R i) -
        ((∫ y, K (u,y) ∂laws a R j) - ∫ x, ∫ y, K (x,y) ∂laws a R j ∂laws a R i) := by
  haveI := prob a hR i
  haveI := prob a hR j
  have hu' : (u:ℂ) ∈ closedBall (0:ℂ) (4*R) := by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]; linarith
  have hv' : (v:ℂ) ∈ closedBall (0:ℂ) (4*R) := by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]; linarith
  have sub : closedBall (0:ℂ) R ⊆ closedBall 0 (4*R) := closedBall_subset_closedBall (by linarith)
  have left : Integrable (fun x => K (x,v)) (laws a R i) :=
    ref_int hR (width_pos a i) (hK.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨sub ht,hv'⟩))
  have right : Integrable (fun y => K (u,y)) (laws a R j) :=
    ref_int hR (width_pos a j) (hK.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hu',sub ht⟩))
  have left' : Integrable (fun z => K (z.1,v)) ((laws a R i).prod (laws a R j)) := by
    simpa only [mul_one] using left.mul_prod (integrable_const (μ:=laws a R j) (1:ℂ))
  have right' : Integrable (fun z => K (u,z.2)) ((laws a R i).prod (laws a R j)) := by
    simpa only [one_mul] using (integrable_const (μ:=laws a R i) (1:ℂ)).mul_prod right
  have b := kernel_integrable hR hK i j
  calc
    _ = ∫ z, (K (u,v) - K (z.1,v)) - (K (u,z.2) - K z) ∂(laws a R i).prod (laws a R j) := by
      have h (k : Block a) : ∀ᵐ z ∂laws a R k, (z.re:ℂ) = z :=
        (support_real (Outside.width a k) hR).mono fun z hz => by
          apply Complex.ext <;> simp [hz.2]
      have hi : ∀ᵐ z ∂(laws a R i).prod (laws a R j), (z.1.re:ℂ) = z.1 :=
        Measure.quasiMeasurePreserving_fst.ae (h i)
      have hj : ∀ᵐ z ∂(laws a R i).prod (laws a R j), (z.2.re:ℂ) = z.2 :=
        Measure.quasiMeasurePreserving_snd.ae (h j)
      apply integral_congr_ae
      filter_upwards [hi,hj] with z hz hw
      simp only [KernelPair.sample,KernelPair.contrast,hz,hw,Prod.mk.eta]
    _ = _ := by
      have il : Integrable (fun z => K (u,v) - K (z.1,v)) ((laws a R i).prod (laws a R j)) :=
        (integrable_const _).sub left'
      have ir : Integrable (fun z => K (u,z.2) - K z) ((laws a R i).prod (laws a R j)) :=
        right'.sub b
      rw [integral_sub il ir,
        integral_sub (integrable_const _) left',integral_sub right' b,
        integral_fun_fst (fun x => K (x,v)),integral_fun_snd (fun y => K (u,y)),
        integral_prod K b]
      simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

#print axioms drift_grid
#print axioms kernel_contrast
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
