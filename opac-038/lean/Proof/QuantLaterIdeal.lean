import QuantLaterTest
import QuantLaterSupport
import QuantRiemann
import QuantScalarMoment

/-! Both fitted scalar moments, with uniform errors smaller than any
fixed inverse power of the logarithm after division by M. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth
namespace IdealAbel

theorem valuation {a : Sample} {f : ℕ → ℕ}
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (i : Fin a.tail.length) {r : ℕ} (hr : r=1 ∨ r=2) :
    let s := fittedSource a f
    let p := laterRatio a i
    Y a * |(∑ k, (s.multiplicity k:ℝ)*frac p ((s.frequency k:ℝ)*laterDepth a i)*
        ((s.frequency k:ℝ)*laterDepth a i)^r) -
        (a.M:ℝ)/Saddle.alpha * ideal p r| ≤ 6723*a.M := by
  let s := fittedSource a f
  let p := laterRatio a i
  let d := laterDepth a i
  let b := (a.M:ℝ)/Saddle.alpha
  let A := ∑ k, (s.multiplicity k:ℝ) * frac p ((s.frequency k:ℝ)*d) *
      ((s.frequency k:ℝ)*d)^r
  have hp := laterRatio_bounds a i
  have st := step_small (Saddle.initial a.h) a.S.toSampling
  have pp : 0 < p := by unfold p; linarith only [hp.1,st.1]
  have pl : p ≤ 1 := by unfold p; linarith only [hp.2,st.2]
  have dp : 0 < d := later_pos a i
  have dl : d ≤ 1 := (laterDepth_bounds a i).2.trans (by norm_num)
  obtain ⟨v,hv,ev⟩ := ideal_sum pp pl dp dl hr
  have u : Y a * |A - b*v| ≤ 6720*a.M := by
    refine le_of_tendsto ((((hv.tendsto_sum_nat.const_mul b).const_sub A).abs).const_mul (Y a)) ?_
    filter_upwards [eventually_ge_atTop (Moments.cutoff (index a.u))] with N hN
    unfold A s
    rw [ideal_support reg p d hr N hN]
    exact quadrature hf reg i hr N
  have ep := Saddle.alpha_bounds.1
  have bp : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (by linarith only [ep])
  have bm : b ≤ a.M := div_le_self (Nat.cast_nonneg _) ep
  have e : Y a * |b*v-b*ideal p r| ≤ 3*a.M := by
    rw [← mul_sub,abs_mul,abs_of_nonneg bp]
    have z := (ratio_facts a i).2.2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul bm ev (abs_nonneg _) (by positivity))
      (Y_pos a).le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) a.M)]
  change Y a * |A - b*ideal p r| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (b*v) _) (Y_pos a).le).trans ?_
  rw [mul_add]
  linarith only [u,e]

end IdealAbel

theorem ideal_moments : IdealMoments := by
  intro B hB d
  obtain ⟨m,hm⟩ := IdealAbel.rate (by positivity : 0 < 6723*B) d
  refine ⟨m,?_⟩
  intro a am f hf reg i r hr
  have u := IdealAbel.valuation hf reg i hr
  have t := hm a am
  have hp : 0 < Saddle.T a.M := by linarith only [a.large]
  dsimp only [ideal] at u
  dsimp only
  rw [le_div_iff₀ (by positivity)]
  have h := (mul_le_mul_of_nonneg_right t (abs_nonneg _)).trans u
  linarith only [h]

theorem scalar_moments : ScalarMoments := scalar_moment ideal_moments

#print axioms IdealAbel.valuation
#print axioms ideal_moments
#print axioms scalar_moments
end OPAC038.Torus.Iterated.Fitted.Outside

