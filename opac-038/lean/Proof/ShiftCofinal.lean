import ShiftExterior
import ShiftPlain

/-!
An unconditional estimate at arbitrarily large degrees on the actual
dispersion contour. The same row works for the entire eligible set. The
estimate controls the contribution with at least one top outlier relative
to the displayed replacement. It does not bound that replacement by the
positive mass on the main chart, or control later-only outliers.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Torus.Chart Torus.Spread Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw
open Outlier Clipped Singletons
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {M n u x y : ℕ} {H : ℝ} {f : ℕ → ℕ} {L row t : List ℕ}

theorem pivot_exterior (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^11 ≤ H) (size : H ≤ Saddle.T M)
    (hn : Saddle.startBlock M ≤ rank row)
    (len : (Saddle.startBlock M::t).sum = rank row)
    (same : EqualBlock.matchesAt (Character.target row) 0 (Saddle.startBlock M::t))
    (hr : rank row-Saddle.startBlock M ≤ M) :
    let c := top_cut h S (by linarith : 0 < H) size
    ExteriorEstimate n (index u) M x H f row (Saddle.startBlock M::t) hn
      (Pivot.path M (Saddle.startBlock M::t) (rank row)) (pivotFrame S hn len hr c) := by
  intro c
  exact exterior_estimate h S g B hf e large size hn _ _ len same
    (pivotFrame_split S hn len hr c) (pivotFrame_retained S hn len hr c)

/-- A concrete choice of the cutoff is available without a new
asymptotic assumption. Every bound is uniform in the eligible profile. -/
theorem cofinal_exterior (b : ℕ) :
    ∃ u n M L, b ≤ n ∧ ∃ (h : Saddle.threshold ≤ u) (S : Joint (index u) n M)
      (g : Recipe M L) (x y : ℕ),
      let P := plan g (Saddle.analyticHeights h S.toSampling g)
      let row := P.row x y
      let ks := Saddle.startBlock M :: second M :: L
      Built n P x y ∧ P.ks = ks ∧
      534*p n ≤ 1000*((columns n).filter (eligible (index u) M)).length ∧
      ∃ (hn : Saddle.startBlock M ≤ rank row) (len : ks.sum = rank row)
        (hr : rank row-Saddle.startBlock M ≤ M) (c : Cut (radius M (10^11))),
        MeasurableSet (exterior hn (10^11)) ∧
        ∀ f ∈ columns n, eligible (index u) M f = true →
          ExteriorEstimate n (index u) M x (10^11) f row ks hn
            (Pivot.path M ks (rank row)) (pivotFrame S.toSampling hn len hr c) := by
  obtain ⟨u,n,M,h₀,h,hb,S⟩ := cofinal_joint b Saddle.threshold
  obtain ⟨L,g⟩ := recipe (Saddle.initial h) S.toSampling
  let Y := Saddle.analyticHeights h S.toSampling g
  let P := plan g Y
  obtain ⟨x,y,B,eq,_,_⟩ := Growth.fitted S.toSampling g Y
  let row := P.row x y
  let ks := Saddle.startBlock M :: second M :: L
  change P.ks = ks at eq
  have hn : Saddle.startBlock M ≤ rank row := Mollify.top_le B
  have len : ks.sum = rank row := eq ▸ B.len
  have same : EqualBlock.matchesAt (Character.target row) 0 ks := eq ▸ B.same
  have hr : rank row-Saddle.startBlock M ≤ M := by
    have z : rank row ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (by rw [sq];exact B.upper)
    exact (Nat.sub_le _ _).trans z
  have size : (10:ℝ)^11 ≤ Saddle.T M := by linarith only [Saddle.large h S.toSampling]
  have c := top_cut h S.toSampling (by norm_num : (0:ℝ) < 10^11) size
  refine ⟨u,n,M,L,hb,h,S,g,x,y,B,eq,eligible_mass S,hn,len,hr,c,exterior_measurable hn c,?_⟩
  intro f hf ok
  have prof := (mem_columns n f).mp hf
  exact pivot_exterior h S.toSampling g B prof (regular h₀ S.toSampling prof ok)
    le_rfl size hn len same hr

end OPAC038.Shift
