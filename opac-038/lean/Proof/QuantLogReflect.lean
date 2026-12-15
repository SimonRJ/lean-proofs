import QuantLogSource

/-! The fitted power-log remainder is continuous on every mask and
respects the reflected transport. The restored coordinate at the top
is included throughout. -/
noncomputable section
open MeasureTheory Finset Metric
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Outside (Fields fittedSource PreparedColumn)
open Coupled.Reality

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem drift_formula (hR : 1 ≤ R) (i : Block a) (x : Coord a i) {F : ℂ → ℂ}
    (hf : ContinuousOn F (closedBall 0 R)) :
    drift R i x F =
      (if i = first a then ∑ k, F (clip R (restorePair (0,x) k))
       else ∑ k, F (clip R (x k))) - (Outside.width a i:ℂ) * ∫ y, F y ∂laws a R i := by
  rw [drift_eq hR i x hf,← full_size i x]
  by_cases hi : i = first a
  · rw [full,dif_pos hi,if_pos hi]
  · rw [full,dif_neg hi,if_neg hi]

theorem drift_cont (hR : 1 ≤ R) (i : Block a) {F : ℂ → ℂ}
    (hf : ContinuousOn F (closedBall 0 R)) :
    Continuous (fun x => drift R i x F) := by
  have c : Continuous (fun t : ℝ => F (clip R t)) := by
    have g : Continuous (fun t : ℝ => (clip R t:ℂ)) := by unfold clip; fun_prop
    rw [continuous_iff_continuousOn_univ]
    exact hf.comp g.continuousOn (fun t _ => by
      rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
      exact clip_limit (by linarith) _)
  simp_rw [drift_formula hR i _ hf]
  by_cases hi : i = first a
  · simp only [if_pos hi]
    exact (continuous_finset_sum _ (fun k _ =>
      c.comp ((continuous_apply k).comp (section_cont _)))).sub continuous_const
  · simp only [if_neg hi]
    exact (continuous_finset_sum _ (fun k _ => c.comp (continuous_apply k))).sub continuous_const

theorem amp_mirror (hR : 1 ≤ R) (U : Fields a R) (sym : Symmetric U.u) (i : Block a)
    (p : Labels a f) {z : ℂ} (hz : ‖z‖ ≤ R) :
    amp f U i p (mirror z) = conj (amp f U i p z) := by
  rw [amp,amp,FiniteSource.node_mirror sym i (by linarith : ‖z‖ ≤ 16*R),
    FiniteSource.A_mirror,map_div₀,map_natCast]

theorem drift_reflects (hR : 1 ≤ R) (i : Block a) {F : ℂ → ℂ}
    (hf : ContinuousOn F (closedBall 0 R))
    (hs : ∀ y : ℂ, ‖y‖ ≤ R → F (mirror y) = conj (F y)) (x : Coord a i) :
    drift R i (-x) F = conj (drift R i x F) := by
  have ref : (∫ y, F y ∂laws a R i) = conj (∫ y, F y ∂laws a R i) := by
    conv_lhs => rw [← (Outside.FittedReference.symm a hR i).integral_comp mirror_emb F]
    rw [← integral_conj]
    exact integral_congr_ae ((support a hR i).mono hs)
  have pt (y : ℝ) : F (clip R (-y)) = conj (F (clip R y)) := by
    have h := hs (clip R y) (by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact clip_limit (by linarith) _)
    simpa only [clip_neg hR,Complex.ofReal_neg,mirror,Complex.conj_ofReal] using h
  have e (k : Fin (dim a i+1)) : restorePair (0,-x) k = -restorePair (0,x) k := by
    cases k using Fin.cases <;> simp
  rw [drift_formula hR i _ hf,drift_formula hR i _ hf,map_sub,map_mul,map_natCast,← ref]
  by_cases hi : i = first a
  · simp only [if_pos hi,e,pt,map_sum]
  · simp only [if_neg hi,Pi.neg_apply,pt,map_sum]

theorem trace_plane (hR : 1 ≤ R) (U : Fields a R) (prep : PreparedColumn a f R)
    (I : Finset (Block a)) (z : Product a) (p : Labels a f) :
    traceAt R (baseTrace f U) (amp f U) I z p ∈ Complex.slitPlane :=
  Or.inl ((by norm_num : (0:ℝ) < 99/100).trans_le (fitted_safe hR U prep I z p))

theorem fittedH_cont (hR : 1 ≤ R) (U : Fields a R) (prep : PreparedColumn a f R)
    (I : Finset (Block a)) : Continuous (fittedH f U I) := by
  unfold fittedH powers
  apply continuous_finset_sum
  intro p _
  have h : Continuous (fun z => traceAt R (baseTrace f U) (amp f U) I z p) :=
    continuous_const.add (continuous_finset_sum _ (fun i _ =>
      (drift_cont hR i (amp_cont hR U i p)).comp (continuous_apply i)))
  exact continuous_const.mul (((h.clog fun z => trace_plane hR U prep I z p).sub continuous_const).sub
    ((h.sub continuous_const).div_const _))

theorem fittedH_reflects (hR : 1 ≤ R) (U : Fields a R) (sym : Symmetric U.u)
    (prep : PreparedColumn a f R) (I : Finset (Block a)) (z : Product a) :
    fittedH f U I (-z) = conj (fittedH f U I z) := by
  unfold fittedH powers
  rw [map_sum]
  apply sum_congr rfl
  intro p _
  have b : baseTrace f U p = conj (baseTrace f U p) :=
    (fittedSource a f).P_real hR (support a hR) (Outside.FittedReference.symm a hR) sym p
  have t : traceAt R (baseTrace f U) (amp f U) I (-z) p =
      conj (traceAt R (baseTrace f U) (amp f U) I z p) := by
    rw [traceAt,traceAt,map_add,← b,map_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    exact drift_reflects hR i (amp_cont hR U i p) (fun _ hy => amp_mirror hR U sym i p hy) _
  have pb : baseTrace f U p ∈ Complex.slitPlane :=
    Or.inl ((by norm_num : (0:ℝ) < 99/100).trans_le ((fitted_safe hR U prep).base p))
  have lo := Complex.log_conj _ (Complex.slitPlane_arg_ne_pi pb)
  rw [← b] at lo
  rw [count,map_mul,map_natCast,remainder,remainder,t,
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (trace_plane hR U prep I z p)),
    map_sub,map_sub,map_div₀,map_sub,← b,← lo]

#print axioms fittedH_cont
#print axioms fittedH_reflects
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
