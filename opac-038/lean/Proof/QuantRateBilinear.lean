import QuantRateBilinearCore

/- Rectangular expansion into a reference value, the two marginal
variations, and the product of centered empirical measures. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference

variable {a : Sample} {R : ℝ} {K : ℂ × ℂ → ℂ}

theorem drift_add_integrable (hR : 1 ≤ R) (i : Block a) (x : Coord a i) {F G : ℂ → ℂ}
    (hf : Integrable F (laws a R i)) (hg : Integrable G (laws a R i)) :
    drift R i x (fun z => F z + G z) = drift R i x F + drift R i x G := by
  have fg : Integrable (fun z => F z + G z) (laws a R i) := hf.add hg
  rw [drift_grid_integrable hR i x fg,drift_grid_integrable hR i x hf,
    drift_grid_integrable hR i x hg,integral_add hf hg,sum_add_distrib]
  ring

theorem drift_const_mul_integrable (hR : 1 ≤ R) (i : Block a) (x : Coord a i) (c : ℂ)
    {F : ℂ → ℂ} (hf : Integrable F (laws a R i)) :
    drift R i x (fun z => c * F z) = c * drift R i x F := by
  rw [drift_grid_integrable hR i x (hf.const_mul c),drift_grid_integrable hR i x hf,
    integral_const_mul,← mul_sum]
  ring

theorem drift_add (hR : 1 ≤ R) (i : Block a) (x : Coord a i) {F G : ℂ → ℂ}
    (hf : ContinuousOn F (closedBall 0 R)) (hg : ContinuousOn G (closedBall 0 R)) :
    drift R i x (fun z => F z + G z) = drift R i x F + drift R i x G :=
  drift_add_integrable hR i x (ref_int hR (width_pos a i) hf) (ref_int hR (width_pos a i) hg)

theorem drift_const_mul (hR : 1 ≤ R) (i : Block a) (x : Coord a i) (c : ℂ)
    {F : ℂ → ℂ} (hf : ContinuousOn F (closedBall 0 R)) :
    drift R i x (fun z => c * F z) = c * drift R i x F :=
  drift_const_mul_integrable hR i x c (ref_int hR (width_pos a i) hf)

private theorem grid_sum (i : Block a) (x : Coord a i) (F : ℝ → ℂ) :
    (∑ k, F ((full i x).points k)) =
      ∑ k, F ((full i x).points (finCongr (list_size i x).symm k)) :=
  (Equiv.sum_comp (finCongr (list_size i x).symm) (fun k => F ((full i x).points k))).symm

theorem pairing_grid (hR : 1 ≤ R) (hK : ContinuousOn K (disk (4*R)))
    (i j : Block a) (x : Coord a i) (y : Coord a j) :
    pairing R K i j x y = ∑ k, ∑ l,
      ((K (grid R i x k,grid R j y l) - ∫ u, K (u,grid R j y l) ∂laws a R i) -
        ((∫ v, K (grid R i x k,v) ∂laws a R j) - ∫ u, ∫ v, K (u,v) ∂laws a R j ∂laws a R i)) := by
  have ei : reference (full i x).n R = laws a R i := by rw [full_size]; rfl
  have ej : reference (full j y).n R = laws a R j := by rw [full_size]; rfl
  let g (r t : ℝ) := ∫ z, KernelPair.sample (fun s t => K (s,t))
    (fun _ => clip R r) Complex.re (fun _ => clip R t) Complex.re z
      ∂(laws a R i).prod (laws a R j)
  unfold pairing bilinear
  simp only [ei,ej]
  change (∑ k, ∑ l, g ((full i x).points k) ((full j y).points l)) = _
  rw [grid_sum i x (fun r => ∑ l, g r ((full j y).points l))]
  apply sum_congr rfl
  intro k _
  rw [grid_sum j y (g _)]
  apply sum_congr rfl
  intro l _
  exact kernel_contrast hR hK i j _ _ (clip_limit (by linarith) _) (clip_limit (by linarith) _)

theorem grid_bilinear (hR : 1 ≤ R) (hK : ContinuousOn K (disk (4*R)))
    (i j : Block a) (x : Coord a i) (y : Coord a j) :
    (∑ k, ∑ l, K (grid R i x k,grid R j y l)) =
      (a.fittedPlan.ks.get i:ℂ)*(a.fittedPlan.ks.get j:ℂ)*
        (∫ u, ∫ v, K (u,v) ∂laws a R j ∂laws a R i) +
      (a.fittedPlan.ks.get j:ℂ)*drift R i x (fun u => ∫ v, K (u,v) ∂laws a R j) +
      (a.fittedPlan.ks.get i:ℂ)*drift R j y (fun v => ∫ u, K (u,v) ∂laws a R i) +
      pairing R K i j x y := by
  haveI := prob a hR i
  haveI := prob a hR j
  have h := kernel_integrable hR hK i j
  rw [pairing_grid hR hK,drift_grid_integrable hR i x h.integral_prod_left,
    drift_grid_integrable hR j y h.integral_prod_right,←kernel_swap hR hK i j]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  ring

#print axioms drift_add
#print axioms drift_const_mul
#print axioms grid_bilinear
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
