import AllIntegralScale

/-! The fitted two-integral comparison at arbitrary tolerance.
The central reference, the integer row and all threshold quantifiers
are displayed. The fitted sample restriction is retained. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


open Character Reflection EqualBlock

def contourMass (p : PreparedColumn a f (10^15)) (s : Solution a f (10^15))
    (pieces : Pieces a) : ℝ :=
  let g := s.geometry p.safe.widths
  g.mass (sliceScale (normalization f s.U) g.L pieces) / (EqualBlock.mass a.ks:ℝ)

theorem actual_errors {η : ℝ} (hp : 0 < η) (hη : η ≤ 1/2000) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f (10^15)) (s : Solution a f (10^15)),
        ∃ pieces : Pieces a, let X := contourMass p s pieces
        0 < X ∧ |(A a.n a.row f:ℝ) - X| ≤ 31*η*X ∧
        |(B a.n a.row f:ℝ) - (rank a.row:ℝ)^2*(A a.n a.row f:ℝ)| ≤
          10*η*√(a.n:ℝ)*X := by
  have le : η ≤ 1 := hη.trans (by norm_num)
  obtain ⟨C,hc,m,H⟩ := equation29_uniform
  obtain ⟨k,G⟩ := shrink_uniform (10^15) (by norm_num) hp le
  obtain ⟨j,J⟩ := tail_uniform hp
  obtain ⟨q,Q⟩ := eventually_small (chargeConstant C) (charge_pos hc)
  obtain ⟨t,T⟩ := eventually_small (1/η*chargeConstant C)
    (mul_pos (by positivity) (charge_pos hc))
  refine ⟨m+k+j,q+t,?_⟩
  intro a hm hq f hf reg p s
  have sm := Q a (by omega)
  obtain ⟨⟨pieces,sl⟩,ex⟩ := H a (by omega) sm f hf reg p s
  let g := s.geometry p.safe.widths
  obtain ⟨lb,small,tie⟩ := p.safe.widths.first_three s.U
  let X := g.mass (sliceScale (normalization f s.U) g.L pieces)
  have hX : 0 < X := g.mass_pos (sliceScale_pos pieces g.L sl.scale)
  obtain ⟨l,r⟩ := (g.central_estimate sl sm tie hf reg.singleton.1).bounds hX.le
  have hn := g.D.global_nodes (rank_eq a) small
  have rel : Limit.Relative (rawF a f g.D (rank_eq a)) (Stage.pair (g.D.contour (rank_eq a)))
      g.core X ((rank a.row:ℝ)^2) η :=
    ⟨hX,g.D.core_measurable _,l,r,(g.integrated_padded sl sm lb ex).trans
      (mul_le_mul_of_nonneg_right (J a (by omega)) hX.le),
      G a (by omega) f hf reg p.safe.widths s.U,
      fun z => probe_global _ _ (fun i => (hn z i).1) (fun i => (hn z i).2)⟩
  have hA := g.sharp_first hp rel
    (g.sharp_central sl sm ((le_div_iff₀ hp).mpr (by linarith)) (T a (by omega))
      tie hf reg.singleton.1)
  have hB := g.sharp_second hp hη rel
  let D := (EqualBlock.mass a.ks:ℝ)
  have hd : 0 < D := by unfold D; exact_mod_cast EqualBlock.positive a.ks
  refine ⟨pieces,div_pos hX hd,?_,?_⟩
  · change |(A a.n a.row f:ℝ) - X/D| ≤ 31*η*(X/D)
    apply le_of_mul_le_mul_left _ hd
    rw [←abs_of_pos hd,←abs_mul,abs_of_pos hd,mul_sub,mul_div_cancel₀ _ hd.ne',
      mul_left_comm D (31*η),mul_div_cancel₀ _ hd.ne']
    exact hA
  · change |(B a.n a.row f:ℝ) - (rank a.row:ℝ)^2*(A a.n a.row f:ℝ)| ≤ 10*η*√(a.n:ℝ)*(X/D)
    apply le_of_mul_le_mul_left _ hd
    rw [←abs_of_pos hd,←abs_mul,abs_of_pos hd,mul_sub,mul_left_comm D ((rank a.row:ℝ)^2),
      mul_left_comm D (10*η*√(a.n:ℝ)),mul_div_cancel₀ _ hd.ne']
    exact hB

theorem small_errors (ε : ℝ) (hε : 0 < ε) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∃ X : ℝ, 0 < X ∧
        |(A a.n a.row f:ℝ) - X| ≤ ε*X ∧
        |(B a.n a.row f:ℝ) - (rank a.row:ℝ)^2*(A a.n a.row f:ℝ)| ≤
          ε*√(a.n:ℝ)*X := by
  let η := min (ε/31) (1/2000)
  have hp : 0 < η := by unfold η;positivity
  have hη : η ≤ 1/2000 := min_le_right _ _
  have he : η ≤ ε/31 := min_le_left _ _
  obtain ⟨m,q,H⟩ := actual_errors hp hη
  obtain ⟨n,N⟩ := displacement_uniform (10^15) (by norm_num)
  refine ⟨m+n,q,?_⟩
  intro a am aq f hf reg
  obtain ⟨p,_,⟨s⟩⟩ := N a (by omega) (Bands.sharp_rank a) f hf reg
  obtain ⟨d,u,v,w⟩ := H a (by omega) aq f hf reg p s
  exact ⟨_,u,v.trans (mul_le_mul_of_nonneg_right (by linarith) u.le),
    w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) u.le)⟩

#print axioms actual_errors
#print axioms small_errors
end OPAC038.Torus.Iterated.Fitted.Outside
