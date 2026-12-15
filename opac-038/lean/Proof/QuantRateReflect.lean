import QuantRateReflectDisk

/-! Uniform summability of the pairing on a whole clipped diagonal.
Every polynomial moment is continuous in the list, even at collisions. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries
open Shift Compact.Powers Compact.Slice Outside.FittedReference KernelPair

variable {a : Sample} {R D : ℝ} {N : ℕ} {F : ℂ × ℂ → ℂ}

theorem list_mass_bound (hR : 1 ≤ R) (hN : 1 ≤ N) (x : Fin N → ℝ) (k : ℕ) :
    mass R (fluct (Compact.Powers.gaussian N (3*R)) R x) k ≤ (N:ℝ) * KernelPair.envelope k := by
  haveI := rank_probability hN hR hN
  have p := Compact.Powers.gaussian_pos hN (by linarith : 1 ≤ 3*R) N
  cases k with
  | zero => simp [mass,fluct,KernelPair.envelope]
  | succ k =>
    rw [mass,fluct,Complex.norm_real,Real.norm_eq_abs]
    exact (clipped_major p (by linarith : 0 < R) k x).trans_eq
      (by rw [KernelPair.envelope,pow_succ]; ring)

theorem list_moment_cont (N : ℕ) (R : ℝ) (k : ℕ) :
    Continuous (fun x : Fin N → ℝ => fluct (Compact.Powers.gaussian N (3*R)) R x k) := by
  cases k with
  | zero => exact continuous_const
  | succ k =>
    simp only [fluct,Compact.Powers.S,clippedPower,clip]
    fun_prop

theorem CollisionDisk.bilinear_cont (h : CollisionDisk R D F) (hR : 1 ≤ R) (hN : 1 ≤ N) :
    Continuous (fun x : Fin N → ℝ => bilinear R F x x) := by
  have hp : 0 < R := by linarith
  have hz : (0:ℂ) ∈ closedBall 0 (4*R) := mem_closedBall_self (by positivity)
  have hd : 0 ≤ D := (norm_nonneg _).trans (h.bound (0,0) ⟨hz,hz⟩)
  obtain ⟨c,hc,hf⟩ := h.series hp
  let A := fun x : Fin N → ℝ => fluct (Compact.Powers.gaussian N (3*R)) R x
  let g := fun pq : ℕ × ℕ => D/4 * ((N:ℝ) * KernelPair.envelope pq.1 *
    ((N:ℝ) * KernelPair.envelope pq.2))
  have se := envelope_sum.mul_left (N:ℝ)
  have nn (k : ℕ) : 0 ≤ (N:ℝ) * KernelPair.envelope k :=
    mul_nonneg (Nat.cast_nonneg _) (envelope_pos k)
  have sg : Summable g := (se.mul_of_nonneg se nn nn).mul_left _
  have eq (x : Fin N → ℝ) : bilinear R F x x = ∑' pq, term c (A x) (A x) pq :=
    (bilinear_sum hR hd hN hN hf hc x x).tsum_eq.symm
  simp_rw [eq]
  refine continuous_tsum (f:=fun pq x => term c (A x) (A x) pq) ?_ sg ?_
  · intro pq
    exact (continuous_const.mul (list_moment_cont N R pq.1)).mul (list_moment_cont N R pq.2)
  · intro pq x
    refine (term_bound (A:=A x) (B:=A x) (c:=c) hp hd rfl rfl (fun i j _ _ => hc i j) pq).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (list_mass_bound hR hN x _) (list_mass_bound hR hN x _)
        (mass_nonneg hp _ _) (nn _)) (by positivity)

theorem CollisionDisk.pairing_cont (h : CollisionDisk R D F) (hR : 1 ≤ R)
    (i : Empirical.Block a) : Continuous (fun x => pairing R F i i x x) := by
  by_cases hi : i = Fitted.first a
  · have e (x : Coord a i) : pairing R F i i x x =
        bilinear R F (restorePair (0,x)) (restorePair (0,x)) := by
      rw [pairing,full,dif_pos hi]
    simp_rw [e]
    exact (h.bilinear_cont hR (Nat.succ_pos _)).comp (section_cont _)
  · have e (x : Coord a i) : pairing R F i i x x = bilinear R F x x := by
      rw [pairing,full,dif_neg hi]
    simp_rw [e]
    exact h.bilinear_cont hR (dim_pos a i hi)

end OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries

namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
variable {a : Sample} {R : ℝ} {f : ℕ → ℕ}

theorem logDisk_cont (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R)) :
    Continuous (fun x => QuantSeries.pairing R (logDisk f U i) i i x x) := by
  have g : QuantSeries.CollisionDisk R (1/32) (logDisk f U i) :=
    ⟨fun _ _ => log_analytic_left hR U i d,fun _ _ => log_analytic_right hR U i d,
      fun _ => log_analytic_off hR U i d, fun _ hz =>
        log_disk_bound hR U i d (mem_closedBall_zero_iff.mp hz.1)
          (mem_closedBall_zero_iff.mp hz.2)⟩
  exact g.pairing_cont (by linarith) i

#print axioms logDisk_cont
end OPAC038.Torus.Iterated.Fitted.Outside

