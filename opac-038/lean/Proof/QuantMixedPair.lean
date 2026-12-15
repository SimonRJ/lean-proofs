import QuantPairFitted
import QuantMixedDisk

/-! Superpolynomial decay of the off-diagonal pair interaction after
subtracting one-variable terms. Both orientations are included. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
open Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


theorem fitted_cross_decay (n : ℕ) (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ g l, g < l → ∀ x w : ℂ, ‖x‖ ≤ 40*R → ‖w‖ ≤ 40*R →
          ‖s.crossLog g l x w - s.logLead l w‖ ≤ 1/(128*(Saddle.T a.M)^n) := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m₀,H₀⟩ := fitted_domain (1000*R) (by linarith)
  obtain ⟨m₁,H₁⟩ := fitted_gap (show 0 < 1000000*R by linarith) n
  obtain ⟨m₂,H₂⟩ := gap_depth (show (0:ℝ) < 100000 by norm_num) n
  refine ⟨m₀+m₁+m₂,?_⟩
  intro a ha bd p hp reg
  let s := fittedSource a p
  have d : s.Domain (1000*R) := H₀ a (by omega) bd p hp reg
  have dep (j : Index a) : 0 ≤ s.depth j := by
    change Fin (a.tail.length+1) at j
    induction j using Fin.cases with
    | zero => exact le_rfl
    | succ i => unfold s; rw [depth_later]; exact (later_pos a i).le
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have cross (g l : Index a) (lt : g < l) (x w : ℂ)
      (hx : ‖x‖ ≤ 40*R) (hw : ‖w‖ ≤ 40*R) :
      ‖s.crossLog g l x w - s.logLead l w‖ ≤ 1/(128*(Saddle.T a.M)^n) := by
    have dp : 0 < s.depth l := by
      have e := d.later l (ne_of_gt ((first_le a g).trans_lt lt))
      have r := mul_pos (d.ht.trans_le (d.ord l))
        (show 0 < 16*(4*(1000*R))+1 by linarith)
      linarith only [r,e]
    have h := d.cross_tiny dep lt hx hw
    have h1 : 1000000*R*(Saddle.T a.M)^n * |s.width g| ≤ s.depth l :=
      (H₁ a (by omega) p hp reg g l lt).1
    have h2 : 1000000*R*(Saddle.T a.M)^n * s.depth g ≤ s.depth l :=
      (H₁ a (by omega) p hp reg g l lt).2
    have h3 : 100000*(Saddle.T a.M)^n * s.depth l ≤ 1 :=
      H₂ a (by omega) p l
    have h4 := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (pow_nonneg tp.le n) (dep g))
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ dp
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg tp.le n),
      h1,h2,mul_le_mul_of_nonneg_right h3 dp.le,h4,dp]
  exact cross

theorem abs_step_decay (a : Sample) :
    1/(Saddle.T a.M)^3 ≤ step a.M^2/(blocks a:ℝ) := by
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have bp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  have le : (Saddle.cube a.M)^2 ≤ (Saddle.T a.M)^2 := by
    rw [← he]
    apply pow_le_pow_left₀ (by linarith only [hc]) _ 2
    simpa using pow_le_pow_right₀ (by linarith only [hc] : 1 ≤ Saddle.cube a.M) (by decide : 1 ≤ 3)
  rw [div_le_div_iff₀ (by positivity) bp,one_mul]
  refine (gap_blocks a).trans ?_
  calc
    _ = step a.M^2 * (Saddle.cube a.M)^2 * Saddle.T a.M := by rw [← mul_pow,hw,one_pow,one_mul]
    _ ≤ step a.M^2 * (Saddle.T a.M)^2 * Saddle.T a.M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (sq_nonneg _)) tp.le
    _ = _ := by ring

theorem fitted_pair_decay (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (i j : Index a), i ≠ j → ∀ z y : ℂ, ‖z‖ ≤ 40*R → ‖y‖ ≤ 40*R →
          ‖s.pairRest i j z y‖ ≤ step a.M^2 / (64*(blocks a:ℝ)) := by
  obtain ⟨m,H⟩ := fitted_cross_decay 9 R hR
  refine ⟨m,?_⟩
  intro a ha bd p hp reg s i j ne z y hz hy
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have pi : 0 < (s.size i : ℝ) := by
    have c : 16 ≤ s.size i := a.all_large (List.get_mem _ _)
    exact_mod_cast (show 0 < s.size i by omega)
  have c : (s.size j:ℝ)/s.size i ≤ Saddle.T a.M ^ 6 := by
    rw [div_le_iff₀ pi,mul_comm]
    exact gap_size_ratio a p j i
  refine (FiniteSource.pair_off ne hz hy _ (H a ha bd p hp reg)).trans ?_
  refine (mul_le_mul_of_nonneg_right c (by positivity :
    0 ≤ 2 * (1/(128*(Saddle.T a.M)^9)))).trans ?_
  rw [show Saddle.T a.M ^ 6 * (2 * (1/(128*(Saddle.T a.M)^9))) =
    (1/(Saddle.T a.M)^3)/64 by field_simp; ring, mul_comm (64:ℝ),←div_div]
  exact div_le_div_of_nonneg_right (abs_step_decay a) (by norm_num)

end OPAC038.Torus.Iterated.Fitted.Outside

namespace OPAC038.Coupled.FiniteSource

variable {ι κ : Type} [LinearOrder ι] {s : FiniteSource ι κ} {R : ℝ}

def mixedPair (s : FiniteSource ι κ) (i j : ι) (z y : ℂ) :=
  s.oriented i j z y - s.oriented i j 0 y -
  (s.oriented i j z 0 - s.oriented i j 0 0)

theorem mixedPair_eq {i j : ι} (ne : i ≠ j) (z y : ℂ) :
    s.pairKernel i j z y - s.pairKernel i j z 0 =
      (s.size j:ℂ)/(s.size i:ℂ) * s.mixedPair i j z y := by
  simp only [pairKernel,if_neg ne,mixedPair,mul_sub]

private theorem quad {a b c d k l : ℂ} {ε : ℝ}
    (a1 : ‖a - k‖ ≤ ε) (a2 : ‖b - k‖ ≤ ε) (a3 : ‖c - l‖ ≤ ε) (a4 : ‖d - l‖ ≤ ε) :
    ‖a - b - (c - d)‖ ≤ 4 * ε := by
  rw [show a - b - (c - d) = (a-k - (b-k)) - (c-l - (d-l)) by ring]
  linarith only [a1,a2,a3,a4,norm_sub_le (a-k) (b-k),norm_sub_le (c-l) (d-l),
    norm_sub_le (a-k - (b-k)) (c-l - (d-l))]

theorem mixedPair_bound {i j : ι} (ne : i ≠ j) {z y : ℂ}
    (hz : ‖z‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) {ε : ℝ}
    (cross : ∀ g l, g < l → ∀ x w : ℂ, ‖x‖ ≤ 40*R → ‖w‖ ≤ 40*R →
      ‖s.crossLog g l x w - s.logLead l w‖ ≤ ε) :
    ‖s.mixedPair i j z y‖ ≤ 4*ε := by
  have h0 : ‖(0:ℂ)‖ ≤ 40*R := by rw [norm_zero]; exact (norm_nonneg _).trans hz
  rcases lt_or_gt_of_ne ne with h|h
  · simp only [mixedPair,oriented,if_pos h]
    exact quad (cross i j h z y hz hy) (cross i j h 0 y h0 hy)
      (cross i j h z 0 hz h0) (cross i j h 0 0 h0 h0)
  · simp only [mixedPair,oriented,if_neg (not_lt_of_ge h.le)]
    rw [show s.crossLog j i y z - s.crossLog j i y 0 -
        (s.crossLog j i 0 z - s.crossLog j i 0 0) =
        s.crossLog j i y z - s.crossLog j i 0 z -
        (s.crossLog j i y 0 - s.crossLog j i 0 0) by ring]
    exact quad (cross j i h y z hy hz) (cross j i h 0 z h0 hz)
      (cross j i h y 0 hy h0) (cross j i h 0 0 h0 h0)

#print axioms OPAC038.Torus.Iterated.Fitted.Outside.fitted_pair_decay
#print axioms mixedPair_bound
end OPAC038.Coupled.FiniteSource
