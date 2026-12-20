import BlockIntegral
import StageLocal
import WeightedBill
import FrobeniusPoly
import SignCharacter

/-!
# Application to a cofinal sequence of actual integer rows

The two remaining substantive analytic obligations are kept in the data
below. No coefficient inequality, sign inequality, exceptional set count,
bound for the entire tail or numerical smallness of the phase budget is assumed.
The compact substitution and local estimates are NOT proved by this file.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted
open Tilt Tilt.Sweep Tilt.Growth Shift WindowLaw Reduction Singletons
open Stage.ClippedProduct
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

abbrev N (a : Sample) := Saddle.startBlock a.M
abbrev tail (a : Sample) := rank a.row - N a
abbrev Domain (a : Sample) := T (N a) × T (tail a)
theorem split_rank (a : Sample) : rank a.row = N a + tail a :=
  (Nat.add_sub_of_le a.front).symm

variable {a : Sample} {f : ℕ → ℕ} {B : ℝ}

variable {i j : ℕ}
def chart (a : Sample) (d : Input i j) (e : rank a.row = i+j) := d.contour e

def rawF (a : Sample) (f : ℕ → ℕ) (d : Input i j) (e : rank a.row = i+j) :=
  Stage.density a.n f a.row a.ks (chart a d e)

/-- This condition is local to a single point and contains only a
    residual term after the high and low factors have been estimated.
    In particular no absolute value of the original integral occurs. -/
def residual_at (a : Sample) (f : ℕ → ℕ) (d : Input i j) (e : rank a.row = i+j)
    (z : T i × T j) (J : Deleted a) (v : ℝ) : Prop :=
  let D := chart a d e
  ∃ H : ℝ, 10^10 ≤ H ∧ H ≤ Saddle.T a.M ∧
    ∃ (p : Frame a.M H (tail a)) (q : Bands.Change a (D.radius z) (D.angle z)),
      Split (D.radius z) (D.angle z) p.X p.s p.a p.A ∧
      ∃ g : Bands.LocalSaving (a:=a) p q,
      exp (g.residualBill f + 6*Iterated.price (a:=a) J) *
        Bands.refMass p q f (D.jac z) ≤ v

/-- The comparison of remaining factors and their volume costs are
    separate from the two pushforward identities on the core. -/
def remaining {Ω : Type} [MeasureSpace Ω] (a : Sample) (C : Set Ω) (X : ℝ)
    (r : Ω → Deleted a → ℝ → Prop) : Prop :=
  ∃ V : Deleted a → Ω → ℝ,
   (∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), ∀ z, 0 ≤ V J z) ∧
   (∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), Integrable (V J)) ∧
   (∀ᵐ z, z ∈ Cᶜ → ∃ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks), r z J (V J z)) ∧
   ∀ J ∈ Labels.choices (Labels.Label a.fittedPlan.ks),
      ∃ D A, CompactComparison a (Iterated.price (a:=a) J) D A ∧
        (∫ z, V J z) ≤ exp (Iterated.price (a:=a) J)*D ∧ A ≤ X

theorem cover (d : Input i j) (e : rank a.row = i+j) (C : Set (T i × T j)) (X : ℝ)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (g : remaining a C X (residual_at a f d e)) :
    Nonempty (Exterior a (rawF a f d e) C X) := by
  obtain ⟨V,nn,hi,point,cost⟩ := g
  refine ⟨⟨V,nn,hi,?_,cost⟩⟩
  filter_upwards [point] with z hz
  intro out
  obtain ⟨J,hj,t⟩ := hz out
  obtain ⟨H,large,size,p,q,sp,r,s⟩ := t
  exact ⟨J,hj,r.allowance hf reg large size sp ((chart a d e).jac z) s⟩

def coordinateTest (a : Sample) (f : ℕ → ℕ) (B : ℝ) (i j : ℕ) : Prop :=
  ∃ (d : Input i j) (e : rank a.row = i+j) (w : Fin j → ℝ) (c : ℝ),
    d.Small ∧ d.b ≤ 1/2000 ∧ (∀ k, w k ≤ 1/2000) ∧ 0 < c ∧
    ∃ h : RawFormula a B (rawF a f d e) (d.core w) c,
       remaining a (d.core w) (c * partitionProduct a h.A h.R) (residual_at a f d e)

theorem construct (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hb : 0 < B) (limit : Small a B) (g : coordinateTest a f B i j) :
    Nonempty (Analytic a f) := by
  obtain ⟨d,e,w,c,small,db,dw,hc,h,t⟩ := g
  obtain ⟨ext⟩ := cover d e _ _ hf reg t
  exact ⟨d.analytic e small (d.core w) (d.core_measurable w)
    (d.core_sub_box db dw) _ (h.positive hc) (h.normalise.central hb limit) ext⟩

def Prepared (a : Sample) (B : ℝ) : Prop :=
  ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f → coordinateTest a f B (N a) (tail a)

theorem local_of_prepared (hb : 0 < B) (sm : Small a B) (pr : Prepared a B) :
    LocalTask a := by
  intro f hf reg
  exact construct hf reg hb sm (pr f hf reg)

theorem large_sample (b q : ℕ) : ∃ a : Sample, b ≤ a.n ∧ q ≤ a.u := by
  obtain ⟨u,n,M,_,hu,hb,S⟩ := cofinal_joint b (Saddle.threshold + q)
  have h : Saddle.threshold ≤ u := by omega
  obtain ⟨L,g⟩ := recipe (Saddle.initial h) S.toSampling
  obtain ⟨x,y,r⟩ := Layout.build S.toSampling (plan g (Saddle.analyticHeights h S.toSampling g))
  exact ⟨⟨u,n,M,L,h,S,g,x,y,r⟩,hb,show q ≤ u by omega⟩

/-- The sample, actual fitted row and numerical phase budget all exist
    unconditionally, at a degree above any prescribed lower bound. -/
theorem calibrated_samples (B : ℝ) (hb : 0 < B) (b q : ℕ) :
    ∃ a : Sample, b ≤ a.n ∧ q ≤ a.u ∧ Valid a.n a.row ∧
      534*p a.n ≤ 1000*a.profiles.length ∧ Small a B ∧
      200*(rank a.row)^2 ≤ 129*a.M := by
  obtain ⟨t,ht⟩ := eventually_small B hb
  obtain ⟨a,n,u⟩ := large_sample b (q+t)
  exact ⟨a,n,by omega,a.fit.valid,eligible_mass a.S,ht a (by omega),Bands.sharp_rank a⟩

/-- Principal remaining comparison problem in the two-stage approach. -/
def Preparation : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ b q : ℕ, ∃ a : Sample, b ≤ a.n ∧ q ≤ a.u ∧ Prepared a B

theorem cofinal (h : Preparation) : CofinalComparison := by
  obtain ⟨B,hb,choose⟩ := h
  obtain ⟨q,hq⟩ := eventually_small B hb
  apply cofinal_task
  intro b
  obtain ⟨a,n,u,pr⟩ := choose b q
  exact ⟨a,n,local_of_prepared hb (hq a u) pr⟩

theorem conditional_disproof (h : Preparation) : ¬EventualMaximum :=
  consequence (cofinal h)

theorem uniform (B : ℝ) (hb : 0 < B) (q₀ : ℕ)
    (h : ∀ a : Sample, q₀ ≤ a.u → Prepared a B) : ¬EventualMaximum := by
  apply conditional_disproof
  refine ⟨B,hb,?_⟩
  intro b q
  obtain ⟨a,n,u⟩ := large_sample b (q+q₀)
  exact ⟨a,n,by omega,h a (by omega)⟩

open SignCharacter

/-- Count on actual conjugacy classes. The other row value still uses the
    coefficient formula. This is NOT an irreducibility theorem. -/
def rowValue {n : ℕ} (row : List ℕ) (C : Classes n) : ℤ :=
  Character.value n row (profile (representative C))

theorem exact_polynomial {n : ℕ} (row : List ℕ) (C : Classes n) :
    let r := row.length-1
    rowValue row C =
      (FrobeniusPoly.vandermonde r *
       FrobeniusPoly.cycleProduct r n (profile (representative C))) (FrobeniusPoly.exponent row) :=
  FrobeniusPoly.value_frobenius row n (profile (representative C))

theorem class_count (n : ℕ) (row : List ℕ) :
    Nat.card {C : Classes n // rowValue row C < 0} = negCount n row := by
  have e : (fun C : Classes n => rowValue row C < 0) =
      (fun C : Classes n => Character.negative n row (profile (representative C)) = true) := by
    funext C
    simp [rowValue,Character.negative]
  rw [e]
  exact count_classes n _

theorem wins_on_classes (h : Preparation) (b : ℕ) :
    ∃ n ≥ b, ∃ row, Valid n row ∧
      Nat.card {C : Classes n // (Equiv.Perm.sign (representative C) : ℤ) < 0} <
      Nat.card {C : Classes n // rowValue row C < 0} := by
  obtain ⟨n,M,row,ks,bad,hn,c⟩ := cofinal h b
  refine ⟨n,hn,row,c.valid,?_⟩
  rw [signCount_eq,class_count]
  exact (single_row c).2

#print axioms construct
#print axioms calibrated_samples
#print axioms cofinal
#print axioms conditional_disproof
#print axioms uniform
#print axioms exact_polynomial
#print axioms wins_on_classes
#check conditional_disproof
#check wins_on_classes

end OPAC038.Torus.Iterated.Fitted
