import QuantPair
import QuantGap
import FittedDomain
import ReferenceMoments

/-! Uniform pair estimates on the actual fitted samples.
The mixed term is bounded before summing over later blocks. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
open Coupled FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem fitted_pair_rest (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Index a) (z : ℂ), ‖z‖ ≤ 40*R → ∀ (j : Index a) (y : ℂ), ‖y‖ ≤ 40*R →
          ‖(fittedSource a f).pairRest i j z y‖ ≤
            if i=j then 1/64 else 1/(64*(blocks a:ℝ)) := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m₀,H₀⟩ := fitted_domain (1000*R) (by linarith)
  obtain ⟨m₁,H₁⟩ := fitted_gap (show 0 < 1000000*R by linarith) 7
  obtain ⟨m₂,H₂⟩ := gap_depth (show (0:ℝ) < 100000 by norm_num) 7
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
      ‖s.crossLog g l x w - s.logLead l w‖ ≤ 1/(128*(Saddle.T a.M)^7) := by
    have dp : 0 < s.depth l := by
      have e := d.later l (ne_of_gt ((first_le a g).trans_lt lt))
      have r := mul_pos (d.ht.trans_le (d.ord l))
        (show 0 < 16*(4*(1000*R))+1 by linarith)
      linarith only [r,e]
    have h := d.cross_tiny dep lt hx hw
    have h1 : 1000000*R*(Saddle.T a.M)^7 * |s.width g| ≤ s.depth l :=
      (H₁ a (by omega) p hp reg g l lt).1
    have h2 : 1000000*R*(Saddle.T a.M)^7 * s.depth g ≤ s.depth l :=
      (H₁ a (by omega) p hp reg g l lt).2
    have h3 : 100000*(Saddle.T a.M)^7 * s.depth l ≤ 1 :=
      H₂ a (by omega) p l
    have h4 := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (pow_nonneg tp.le 7) (dep g))
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ dp
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg tp.le 7),
      h1,h2,mul_le_mul_of_nonneg_right h3 dp.le,h4,dp]
  intro i z hz j y hy
  split
  · rename_i e
    subst j
    exact d.pair_diagonal i hz hy
  · rename_i ne
    refine (FiniteSource.pair_off ne hz hy _ cross).trans ?_
    have pi : 0 < (s.size i : ℝ) := by
      have c : 16 ≤ s.size i := a.all_large (List.get_mem _ _)
      exact_mod_cast (show 0 < s.size i by omega)
    have bp : 0 < (blocks a:ℝ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
    have c : (s.size j:ℝ)/s.size i ≤ Saddle.T a.M ^ 6 := by
      rw [div_le_iff₀ pi,mul_comm]
      exact gap_size_ratio a p j i
    refine (mul_le_mul_of_nonneg_right c (by positivity :
      0 ≤ 2 * (1/(128*(Saddle.T a.M)^7)))).trans ?_
    rw [show Saddle.T a.M ^ 6 * (2 * (1/(128*(Saddle.T a.M)^7))) =
      1/(64*Saddle.T a.M) by field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (gap_blocks a) (by norm_num))

theorem fitted_pair_bound (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Index a) (z : ℂ), ‖z‖ ≤ 40*R → ∀ (j : Index a) (y : ℂ), ‖y‖ ≤ 40*R →
          let s := fittedSource a f
          ‖s.pairKernel i j z y - s.pairKernel i j z 0 +
            (if i = j ∧ i = first a then z*y else 0)‖ ≤
            if i = j then 1/32 else 1/(16*(blocks a:ℝ)) := by
  obtain ⟨m,H⟩ := fitted_pair_rest R hR
  refine ⟨m,?_⟩
  intro a ha bd p hp reg i z hz j y hy s
  have hz0 : ‖(0:ℂ)‖ ≤ 40*R := by rw [norm_zero]; linarith
  have e : s.pairKernel i j z y - s.pairKernel i j z 0 +
        (if i = j ∧ i = first a then z*y else 0) =
      s.pairRest i j z y - s.pairRest i j z 0 := by
    change s.pairKernel i j z y - s.pairKernel i j z 0 +
        (if i = j ∧ i = s.top then z*y else 0) = _
    simp only [FiniteSource.pairRest,mul_zero,ite_self,add_zero]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans
    ((add_le_add (H a ha bd p hp reg i z hz j y hy)
      (H a ha bd p hp reg i z hz j 0 hz0)).trans ?_)
  split
  · norm_num
  · have bp : 0 < (blocks a:ℝ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [bp]

#print axioms fitted_pair_rest
#print axioms fitted_pair_bound
end OPAC038.Torus.Iterated.Fitted.Outside

