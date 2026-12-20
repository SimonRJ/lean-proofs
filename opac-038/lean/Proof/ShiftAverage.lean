import ShiftReal

/-!
Averaging the new integral bound without a worst-profile estimate.

The loss below is a real number evaluated using only the absolute
integrals and the fixed row. It has no tests of character signs. The
counting margin is 34 profiles per thousand of all columns, after
reserving one per thousand for the joint selection. The final numerical
inequality on the mean has not been proved.
-/
noncomputable section
open MeasureTheory Real UnitAddTorus
namespace OPAC038.Shift
open Torus Torus.Chart Torus.Dominance Tilt Tilt.Sweep Tilt.Growth Tilt.Layout
open WindowLaw Outlier Clipped Singletons Reduction
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

structure Sample where
  u : ℕ
  n : ℕ
  M : ℕ
  L : List ℕ
  h : Saddle.threshold ≤ u
  S : Joint (index u) n M
  g : Recipe M L
  x : ℕ
  y : ℕ
  fit : Built n (plan g (Saddle.analyticHeights h S.toSampling g)) x y

namespace Sample

theorem unbounded (b : ℕ) : ∃ a : Sample, b ≤ a.n := by
  obtain ⟨u,n,M,_,h,hb,S⟩ := cofinal_joint b Saddle.threshold
  obtain ⟨L,g⟩ := recipe (Saddle.initial h) S.toSampling
  obtain ⟨x,y,B⟩ := build S.toSampling (plan g (Saddle.analyticHeights h S.toSampling g))
  exact ⟨⟨u,n,M,L,h,S,g,x,y,B⟩,hb⟩

variable (a : Sample)
def fittedPlan := plan a.g (Saddle.analyticHeights a.h a.S.toSampling a.g)
def row := a.fittedPlan.row a.x a.y
def tail := a.fittedPlan.b :: Tilt.Layout.counts a.fittedPlan.rest
def ks := Saddle.startBlock a.M :: a.tail
def Q := Pivot.path a.M a.ks (rank a.row)
def selected := eligible (index a.u) a.M
def profiles := (columns a.n).filter a.selected

theorem len : a.ks.sum = rank a.row := a.fit.len
theorem same : EqualBlock.matchesAt (Character.target a.row) 0 a.ks := a.fit.same
theorem front : Saddle.startBlock a.M ≤ rank a.row := Mollify.top_le a.fit
theorem rank_pos : 0 < rank a.row :=
  (show 0 < Saddle.startBlock a.M by unfold Saddle.startBlock;positivity).trans_le a.front
theorem rest : rank a.row-Saddle.startBlock a.M ≤ a.M := by
  have z : rank a.row ≤ a.M := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (by rw [sq];exact a.fit.upper)
  exact (Nat.sub_le _ _).trans z
theorem large : (10:ℝ)^11 ≤ Saddle.T a.M := by
  linarith only [Saddle.large a.h a.S.toSampling]
theorem cut_ok : Cut (radius a.M (10^11)) := top_cut a.h a.S.toSampling (by norm_num) a.large

def outside := exterior a.front (10^11)
def core (f : ℕ → ℕ) := Phase.region a.M a.n f a.row a.ks
def mass (f : ℕ → ℕ) (A : Set (T (rank a.row))) :=
  ∫ U in A, ‖Chart.density a.n f a.row a.ks a.Q U‖
def comparison (f : ℕ → ℕ) :=
  upperMass (row:=a.row) (t:=a.tail) a.S.toSampling a.front a.len a.rest a.cut_ok f a.x
def expense (f : ℕ → ℕ) :=
  a.mass f ((a.core f)ᶜ \ a.outside) + exp (-(Saddle.startBlock a.M:ℝ)) * (a.comparison f).toReal
def charge (f : ℕ → ℕ) := min 1 (10000 * a.expense f / a.mass f (a.core f))
def total := (a.profiles.map a.charge).sum

theorem positive (f : ℕ → ℕ) : 0 < a.mass f (a.core f) :=
  Phase.positive f a.S.toSampling a.len a.same a.rank_pos

theorem charge_bounds (f : ℕ → ℕ) : 0 ≤ a.charge f ∧ a.charge f ≤ 1 := by
  have m (A) : 0 ≤ a.mass f A := integral_nonneg fun _ => norm_nonneg _
  have p : 0 ≤ a.expense f :=
    add_nonneg (m _) (mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg)
  exact ⟨le_min zero_le_one (div_nonneg (by positivity) (a.positive f).le),min_le_left _ _⟩

theorem tail_bound {f : ℕ → ℕ} (hf : Profile a.n f) (ok : a.selected f = true) :
    a.comparison f < ⊤ ∧ a.mass f (a.core f)ᶜ ≤ a.expense f := by
  have e := regular (by have := a.h;unfold Saddle.threshold at *;omega : 64 ≤ a.u)
    a.S.toSampling hf ok
  have b := pivot_exterior a.h a.S.toSampling a.g a.fit hf e le_rfl a.large a.front
    (row:=a.row) (t:=a.tail) a.len a.same a.rest
  have t := finite_estimate (row:=a.row) (t:=a.tail) a.S.toSampling a.front a.len a.rest
    a.cut_ok f a.x b
  refine ⟨t.1,?_⟩
  have m : MeasurableSet a.outside := exterior_measurable a.front a.cut_ok
  have d : Disjoint ((a.core f)ᶜ \ a.outside) a.outside :=
    Set.disjoint_sdiff_left
  have i := (moments_AB a.n f a.row a.ks a.Q a.len a.same).1.norm
  have u : a.mass f (a.core f)ᶜ ≤ a.mass f (((a.core f)ᶜ \ a.outside) ∪ a.outside) := by
    apply setIntegral_mono_set i.integrableOn (ae_of_all _ fun _ => norm_nonneg _)
    filter_upwards with x hx
    by_cases j : x ∈ a.outside
    · exact .inr j
    · exact .inl ⟨hx,j⟩
  apply u.trans
  unfold expense mass
  rw [setIntegral_union d m i.integrableOn i.integrableOn]
  exact add_le_add_left t.2 _

theorem controlled {f : ℕ → ℕ} (hf : Profile a.n f) (ok : a.selected f = true)
    (small : a.charge f < 1) : Controlled a.n a.row a.ks f := by
  have ratio : 10000 * a.expense f / a.mass f (a.core f) < 1 :=
    (min_lt_iff.mp small).resolve_left (lt_irrefl _)
  have b := (div_lt_one (a.positive f)).mp ratio
  exact exact_tail_control a.h a.S.toSampling a.rank_pos a.len a.same f
    ((mul_le_mul_of_nonneg_left (a.tail_bound hf ok).2 (by norm_num : (0:ℝ) ≤ 10000)).trans_lt b)

def bad (f : ℕ → ℕ) := reject (index a.u) f || (a.selected f && decide (1 ≤ a.charge f))

theorem tally (l : List (ℕ → ℕ)) :
    ((l.filter a.bad).length:ℝ) ≤ ((l.filter (reject (index a.u))).length:ℝ) +
      ((l.filter a.selected).map a.charge).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have cost := (a.charge_bounds f).1
    by_cases r : reject (index a.u) f = true
    · have z : a.selected f = false := by simp [selected,eligible,r]
      have b : a.bad f = true := by simp [bad,r]
      simp only [List.filter_cons,b,z,r,if_true,Bool.false_eq_true,if_false,
        List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [ih]
    have nr := Bool.eq_false_iff.mpr r
    by_cases s : a.selected f = true
    · by_cases q : 1 ≤ a.charge f
      · have b : a.bad f = true := by simp [bad,s,q]
        simp only [List.filter_cons,b,s,nr,if_true,Bool.false_eq_true,if_false,
          List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
        linarith only [ih,q]
      · have b : a.bad f = false := by simp [bad,nr,q]
        simp only [List.filter_cons,b,s,nr,if_true,Bool.false_eq_true,if_false,
          List.map_cons,List.sum_cons]
        linarith only [ih,cost]
    · have ns := Bool.eq_false_iff.mpr s
      have b : a.bad f = false := by simp [bad,nr,ns]
      simpa only [List.filter_cons,b,ns,nr,Bool.false_eq_true,if_false] using ih

theorem coverage (mean : 1000*a.total ≤ 34*(p a.n:ℝ)) :
    Coverage a.n a.M a.row a.ks a.bad := by
  refine ⟨a.S.large,a.S.lowerSquare,a.S.upperSquare,a.fit.valid,a.fit.last,a.len,a.same,
    a.fit.lower,a.fit.upper,?_,?_⟩
  · have c : 1000 * (((columns a.n).filter (reject (index a.u))).length:ℝ) ≤ (p a.n:ℝ) :=
      by exact_mod_cast a.S.both
    have t := a.tally (columns a.n)
    unfold total profiles at mean
    exact_mod_cast (show 1000 * (((columns a.n).filter a.bad).length:ℝ) ≤ 35*(p a.n:ℝ) by
      linarith only [c,t,mean])
  · intro f hf win test
    have b := Bool.or_eq_false_iff.mp test
    have ok : a.selected f = true := by simp [selected,eligible,win,b.1]
    have q : ¬ 1 ≤ a.charge f := by
      intro no
      have z := b.2
      simp [ok,no] at z
    exact a.controlled hf ok (lt_of_not_ge q)

/-- Sufficient average criterion on explicit finite integrals of the
smooth chart. The hypothesis is open. -/
theorem average_coverage
    (mean : ∀ b : ℕ, ∃ a : Sample, b ≤ a.n ∧ 1000*a.total ≤ 34*(p a.n:ℝ)) :
    CofinalCoverage := by
  intro b
  obtain ⟨v,h,k⟩ := mean b
  exact ⟨v.n,v.M,v.row,v.ks,v.bad,h,v.coverage k⟩

/-- If the sign row is eventually maximal, the aggregate clipped
expense must exceed this budget for every sufficiently large sample. -/
theorem necessary (h : EventualMaximum) :
    ∃ b : ℕ, ∀ a : Sample, b ≤ a.n → 34*(p a.n:ℝ) < 1000*a.total := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  intro v hv
  by_contra! small
  have c := v.coverage small
  exact (not_lt_of_ge (hb v.n hv v.row c.valid)) (single_row c).2

end Sample
end OPAC038.Shift
