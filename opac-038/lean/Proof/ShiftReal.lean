import ShiftCofinal
import ShiftFinite

/-!
A finite relative integral comparison on the smooth contour. Only the
top-outlier region is included. The replacement is explicit and its
integral is finite, without a bound relative to the positive core.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Torus.Chart Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw
open Outlier Clipped Singletons
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {M n u x y : ℕ} {H : ℝ} {f : ℕ → ℕ} {L row t : List ℕ}

def upperMass (S : Sampling (index u) n M)
    (hn : Saddle.startBlock M ≤ rank row)
    (len : (Saddle.startBlock M::t).sum = rank row)
    (hr : rank row - Saddle.startBlock M ≤ M)
    (c : Cut (radius M H)) (f : ℕ → ℕ) (x : ℕ) :=
  let ks := Saddle.startBlock M::t
  let Q := Pivot.path M ks (rank row)
  ∫⁻ U in exterior hn H, ENNReal.ofReal
    (replacement (pivotFrame S hn len hr c U) (index u) f x row ks Q U)

theorem finite_estimate (S : Sampling (index u) n M)
    (hn : Saddle.startBlock M ≤ rank row)
    (len : (Saddle.startBlock M::t).sum = rank row)
    (hr : rank row - Saddle.startBlock M ≤ M)
    (c : Cut (radius M H)) (f : ℕ → ℕ) (x : ℕ)
    (checked : ExteriorEstimate n (index u) M x H f row (Saddle.startBlock M::t) hn
      (Pivot.path M (Saddle.startBlock M::t) (rank row)) (pivotFrame S hn len hr c)) :
    let ks := Saddle.startBlock M::t
    let Q := Pivot.path M ks (rank row)
    let Z := upperMass (row:=row) S hn len hr c f x
    Z < ⊤ ∧ (∫ U in exterior hn H, ‖Chart.density n f row ks Q U‖) ≤
      exp (-(Saddle.startBlock M:ℝ)) * Z.toReal := by
  intro ks Q Z
  have hz : Z < ⊤ := pivot_replacement_finite (row:=row) S hn len hr c f x _
  refine ⟨hz,?_⟩
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.ne)
    checked.2.2
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at a
  exact a

/-- There is no chart hypothesis. The same row, chart and cutoff serve
all the eligible profiles at each selected degree. Z is a finite nonnegative
integral of the replacement, not the positive normalisation. -/
theorem cofinal_finite (b : ℕ) :
    ∃ u n M L, b ≤ n ∧ ∃ (h : Saddle.threshold ≤ u) (S : Joint (index u) n M)
      (g : Recipe M L) (x y : ℕ),
      let P := plan g (Saddle.analyticHeights h S.toSampling g)
      let row := P.row x y
      let ks := Saddle.startBlock M :: second M :: L
      let Q := Pivot.path M ks (rank row)
      Built n P x y ∧ P.ks = ks ∧
      534*p n ≤ 1000*((columns n).filter (eligible (index u) M)).length ∧
      ∃ (hn : Saddle.startBlock M ≤ rank row) (len : ks.sum = rank row)
        (hr : rank row-Saddle.startBlock M ≤ M) (c : Cut (radius M (10^11))),
        MeasurableSet (exterior hn (10^11)) ∧
        ∀ f ∈ columns n, eligible (index u) M f = true →
          let Z := upperMass (row:=row) S.toSampling hn len hr c f x
          Z < ⊤ ∧ Integrable (Chart.density n f row ks Q) ∧
          (∫ U in exterior hn (10^11), ‖Chart.density n f row ks Q U‖) ≤
            exp (-(Saddle.startBlock M:ℝ)) * Z.toReal := by
  obtain ⟨u,n,M,L,hb,h,S,g,x,y,B,eq,mass,hn,len,hr,c,meas,all⟩ := cofinal_exterior b
  refine ⟨u,n,M,L,hb,h,S,g,x,y,B,eq,mass,hn,len,hr,c,meas,?_⟩
  intro f hf ok
  have checked := all f hf ok
  have e := finite_estimate S.toSampling hn len hr c f x checked
  exact ⟨e.1,checked.1,e.2⟩

end OPAC038.Shift
