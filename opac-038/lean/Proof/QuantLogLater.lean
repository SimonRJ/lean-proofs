import QuantLogSource
import QuantAverageDiagonal

/-! The diagonal power-log remainder for a later block already satisfies
the holomorphic kernel and empirical pairing hypotheses of AnalyticJet. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Outside (Fields fittedSource fitted_size_pos fittedNode PreparedColumn laterBefore later_pos laterRank)
open Tilt Tilt.Sweep Tilt.Growth WindowLaw

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem sep_analytic (hR : 1 ≤ R) (U : Fields a R) (i j : Block a) (c : Labels a f → ℂ) :
    AnalyticOnNhd ℂ (separated c (amp f U i) (amp f U j)) (disk (4*R)) := by
  intro z hz
  apply Finset.analyticAt_sum
  intro p _
  exact (analyticAt_const.mul ((amp_analytic hR U i p z.1 hz.1).comp analyticAt_fst)).mul
    ((amp_analytic hR U j p z.2 hz.2).comp analyticAt_snd)

theorem node_small (hR : 1 ≤ R) (U : Fields a R) (i : Block a) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) (4*R)) : ‖FiniteSource.node U.u i z‖ ≤ 40*R := by
  have h := (Coupled.ext_norm (U.u i) z).trans ((norm_le_pi_norm U.u i).trans U.bound)
  exact (norm_add_le _ _).trans (by linarith only [h,mem_closedBall_zero_iff.mp hz,hR])

theorem later_term {ι κ : Type} [Fintype ι] [LinearOrder ι] {s : FiniteSource ι κ}
    (h : s.Hierarchy (40*R)) (k : κ) (i : ι) (hi : i ≠ s.top) (hs : 0 < s.size i)
    {z y c : ℂ} (hz : ‖z‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) (hc : ‖c‖ ≤ 4) :
    ‖(s.multiplicity k:ℂ) * c * (s.A k i z / (s.size i:ℂ)) * (s.A k i y / (s.size i:ℂ))‖ ≤
      4*(40*R+1)^2*(s.width i)^2/(s.previous i)^2 *
        ((s.multiplicity k:ℝ)*((s.frequency k:ℝ)^2 * exp (-(s.frequency k:ℝ)*s.depth i/2))) := by
  have n : 0 < (s.size i:ℝ) := by exact_mod_cast hs
  have d := h.before i hi
  have x := h.A_later k i hi hz
  have y' := h.A_later k i hi hy
  rw [norm_mul,norm_mul,norm_mul,norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  have t := mul_le_mul (div_le_div_of_nonneg_right x n.le)
    (div_le_div_of_nonneg_right y' n.le) (by positivity)
    (div_nonneg ((norm_nonneg _).trans x) n.le)
  rw [mul_assoc ((s.multiplicity k:ℝ)*‖c‖)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) t
    (by positivity) (by positivity)).trans_eq ?_
  rw [show exp (-(s.frequency k:ℝ)*s.depth i/2) = exp (-(s.frequency k:ℝ)*s.depth i/4)^2 by
    rw [sq,← Real.exp_add]; congr 1; ring]
  rw [← sq_abs (s.width i)]
  generalize |s.width i| = t
  field_simp
  ring

theorem later_bound (hR : 1 ≤ R) (U : Fields a R)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (reg : Sweep.Regular (index a.u) a.M f) (h40 : (fittedSource a f).Hierarchy (40*R))
    (i : Fin a.tail.length) (c : Labels a f → ℂ) (hc : ∀ p, ‖c p‖ ≤ 4)
    (z : ℂ × ℂ) (hz : z ∈ disk (4*R)) :
    ‖separated (fun p => count a f p * c p) (amp f U i.succ) (amp f U i.succ) z‖ ≤
      80000*(40*R+1)^2 * step a.M := by
  let s := fittedSource a f
  have sn : i.succ ≠ s.top := Fin.succ_ne_zero i
  have ss : 0 < s.size i.succ := fitted_size_pos a i.succ
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ =>
    later_term h40 k i.succ sn ss (node_small hR U i.succ hz.1)
      (node_small hR U i.succ hz.2) (hc k)).trans ?_)
  rw [← Finset.mul_sum, Outside.width_later, Outside.depth_later]
  have eq : (fittedSource a f).previous i.succ = (laterBefore a i:ℝ) := Outside.fitted_previous a i
  rw [eq]
  exact (mul_le_mul_of_nonneg_left (Outside.LaterAbel.second reg i) (by positivity)).trans
    (Outside.LaterAbel.absorb (later_pos a i) (by exact_mod_cast (laterRank a i).1)
      (Outside.LaterAbel.sigma_over_prefix a i bd))

theorem later_paired (hR : 1 ≤ R) (U : Fields a R)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (reg : Sweep.Regular (index a.u) a.M f) (prep : PreparedColumn a f R)
    (h40 : (fittedSource a f).Hierarchy (40*R))
    (i : Block a) (hi : i ≠ first a) (x : Coord a i) :
    Paired R (20000*(40*R+1)^2 * step a.M) i i x x
      (fittedH f U {i} (single i x) - fittedH f U ∅ 0) := by
  have safe := fitted_safe hR U prep
  have hr : (0:ℝ) < 99/100 := by norm_num
  refine ⟨diagKernel R (count a f) (baseTrace f U) (amp f U) i x,
    ⟨sep_analytic hR U i i _,?_⟩,
    diag_pairing hR hr safe (amp_cont hR U) _ i x⟩
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ i =>
    intro z hz
    refine (later_bound hR U bd reg h40 i _ ?_ z hz).trans_eq (by ring)
    intro p
    exact (diagCoeff_bound hr (safe.base p) (safe.one i.succ x p)).trans (by norm_num)

theorem later_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (i : Block a), i ≠ first a → ∀ x : Coord a i,
        Paired R (20000*(40*R+1)^2 * step a.M) i i x x
          (fittedH f U {i} (single i x) - fittedH f U ∅ 0) := by
  obtain ⟨m,hm⟩ := Outside.prepared_uniform R hR
  obtain ⟨n,hn⟩ := Outside.fitted_hierarchy (40*R) (by linarith)
  refine ⟨m+n,?_⟩
  intro a h bd f hf reg U i hi x
  exact later_paired (by linarith) U bd reg (hm a (by omega) bd f hf reg)
    (hn a (by omega) bd f hf reg) i hi x

#print axioms later_uniform
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
