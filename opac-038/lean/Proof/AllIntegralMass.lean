import AllIntegralShrink
import QuantRateConclusion

/-! The two coefficient integrals share a mass with vanishing relative
second-moment error. The thresholds are independent of the column. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


open Character Reflection EqualBlock

theorem relative_uniform {η : ℝ} (hp : 0 < η) (hη : η ≤ 1) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
        ∃ (p : PreparedColumn a f (10^15)) (s : Solution a f (10^15)) (pieces : Pieces a),
          let g := s.geometry p.safe.widths
          Limit.Relative (rawF a f g.D (rank_eq a)) (Stage.pair (g.D.contour (rank_eq a)))
            g.core (g.mass (sliceScale (normalization f s.U) g.L pieces)) ((rank a.row:ℝ)^2) η := by
  obtain ⟨C,hc,m,H⟩ := equation29_uniform
  obtain ⟨n,N⟩ := displacement_uniform (10^15) (by norm_num)
  obtain ⟨k,G⟩ := shrink_uniform (10^15) (by norm_num) hp hη
  obtain ⟨j,J⟩ := tail_uniform hp
  obtain ⟨q,Q⟩ := eventually_small (chargeConstant C) (charge_pos hc)
  refine ⟨m+n+k+j,q,?_⟩
  intro a hm hq f hf reg
  have sm := Q a hq
  obtain ⟨p,_,⟨s⟩⟩ := N a (by omega) (Bands.sharp_rank a) f hf reg
  obtain ⟨⟨pieces,sl⟩,ex⟩ := H a (by omega) sm f hf reg p s
  let g := s.geometry p.safe.widths
  obtain ⟨lb,small,tie⟩ := p.safe.widths.first_three s.U
  have hX := g.mass_pos (sliceScale_pos pieces g.L sl.scale)
  obtain ⟨l,r⟩ := (g.central_estimate sl sm tie hf reg.singleton.1).bounds hX.le
  have hn := g.D.global_nodes (rank_eq a) small
  refine ⟨p,s,pieces,hX,g.D.core_measurable _,l,r,?_,G a (by omega) f hf reg p.safe.widths s.U,?_⟩
  · exact (g.integrated_padded sl sm lb ex).trans
      (mul_le_mul_of_nonneg_right (J a (by omega)) hX.le)
  · intro z
    exact probe_global _ _ (fun i => (hn z i).1) (fun i => (hn z i).2)

theorem small_ratios (ε : ℝ) (hε : 0 < ε) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
        Limit.Ratios (A a.n a.row f) (B a.n a.row f) ((rank a.row:ℝ)^2) (ε*√(a.n:ℝ)) := by
  let η := min (ε/10) (1/2000)
  have hp : 0 < η := by unfold η;positivity
  have hη : η ≤ 1/2000 := min_le_right _ _
  obtain ⟨m,q,H⟩ := relative_uniform hp (hη.trans (by norm_num))
  refine ⟨m,q,?_⟩
  intro a am aq f hf reg
  obtain ⟨p,s,d,h⟩ := H a am aq f hf reg
  let g := s.geometry p.safe.widths
  obtain ⟨c,X,cp,xp,u,v⟩ := Limit.stage_ratios (g.D.contour (rank_eq a)) a.len a.same h hp.le hη
  have lim : 5*η*(rank a.row:ℝ)^2 ≤ ε*√(a.n:ℝ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (show η ≤ ε/10 from min_le_left _ _)
      (by norm_num : (0:ℝ) ≤ 5)) (rank_le_sqrt a) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact ⟨c,X,cp,xp,u,v.trans (mul_le_mul_of_nonneg_right lim xp.le)⟩

#print axioms relative_uniform
#print axioms small_ratios
end OPAC038.Torus.Iterated.Fitted.Outside
