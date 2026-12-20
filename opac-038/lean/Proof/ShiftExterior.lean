import ShiftChart
import ShiftDensity
import ShiftField
import ShiftMask

/-!
The top-outlier set is defined on the actual torus, with the narrow
and wide regions treated together. Each integrand on the right keeps
the true low-frequency residual. No global sign count is inferred.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Torus.Chart Torus.Spread Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw
open Outlier Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {M n u r x y : ℕ} {H : ℝ} {f : ℕ → ℕ} {L row ks t : List ℕ}

def exterior {m : ℕ} (hn : Saddle.startBlock M ≤ m) (H : ℝ) :=
  {U : T m | let V := U ∘ Fin.castLE hn
             ¬ (rad V ≤ radius M H/16 ∧ inside (radius M H) V = Finset.univ)}

theorem exterior_measurable {m : ℕ} (hn : Saddle.startBlock M ≤ m) (c : Cut (radius M H)) :
    MeasurableSet (exterior hn H) :=
  topMask_measurable hn (by unfold Saddle.startBlock;positivity) c

theorem exterior_out {m : ℕ} (hn : Saddle.startBlock M ≤ m) {U : T m}
    (out : U ∈ exterior hn H) (p : Frame M H r)
    (hp : p.I = retained (radius M H) (U ∘ Fin.castLE hn)) : 1 ≤ p.m := by
  let V := U ∘ Fin.castLE hn
  change ¬ (rad V ≤ radius M H/16 ∧ inside (radius M H) V = Finset.univ) at out
  have hn' : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  rw [Frame.m,hp,retained]
  split
  · next e =>
      apply card_pos.mpr
      by_contra no
      apply out
      refine ⟨e,Finset.ext fun i => ⟨fun _ => mem_univ _,fun _ => ?_⟩⟩
      by_contra missing
      exact no ⟨i,mem_compl.mpr missing⟩
  · simpa using hn'

/-- This statement concerns the density of the given row on Q. The
integral on the right is for the replacement, with all omitted factors
retained in residual. The common normalisation is still to be bounded. -/
def ExteriorEstimate (n d M x : ℕ) (H : ℝ) (f : ℕ → ℕ) (row ks : List ℕ)
    (hn : Saddle.startBlock M ≤ rank row) (Q : Param (rank row))
    (P : T (rank row) → Frame M H (rank row-Saddle.startBlock M)) : Prop :=
  Integrable (Chart.density n f row ks Q) ∧
  (∀ U ∈ exterior hn H, ‖Chart.density n f row ks Q U‖ ≤ exp (-(Saddle.startBlock M:ℝ)) *
    replacement (P U) d f x row ks Q U) ∧
  ENNReal.ofReal (∫ U in exterior hn H, ‖Chart.density n f row ks Q U‖) ≤
    ENNReal.ofReal (exp (-(Saddle.startBlock M:ℝ))) *
      ∫⁻ U in exterior hn H, ENNReal.ofReal (replacement (P U) d f x row ks Q U)

theorem exterior_estimate (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^11 ≤ H) (size : H ≤ Saddle.T M)
    (hn : Saddle.startBlock M ≤ rank row) (Q : Param (rank row))
    (P : T (rank row) → Frame M H (rank row-Saddle.startBlock M))
    (len : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (split : ∀ U, Split (Q.radius U) U (P U).X (P U).s (P U).a (P U).A)
    (labels : ∀ U, (P U).I = retained (radius M H) (U ∘ Fin.castLE hn)) :
    ExteriorEstimate n (index u) M x H f row ks hn Q P := by
  have hi := (moments_AB n f row ks Q len same).1
  have out (U) (a : U ∈ exterior hn H) := exterior_out hn a (P U) (labels U)
  exact ⟨hi,fun U a => (P U).density_decay (row:=row) h S g B hf e large size (out U a)
    Q U (split U) ks,density_integral (row:=row) h S g B hf e large size Q P ks _
    (exterior_measurable hn (top_cut h S (by linarith) size)) out (fun U _ => split U) hi⟩

/-- The chart and replacement data precede the profile quantifier.
The regularity condition applies to the same block sizes and first height. -/
theorem field_exterior (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (large : 10^11 ≤ H) (size : H ≤ Saddle.T M)
    (hn : Saddle.startBlock M ≤ rank row)
    (len : (Saddle.startBlock M::t).sum = rank row)
    (same : EqualBlock.matchesAt (Character.target row) 0 (Saddle.startBlock M::t))
    (hr : rank row-Saddle.startBlock M ≤ M)
    {F : Fin (rank row) → UnitAddCircle → ℂ} {A : NNReal}
    (top : ∀ j : Fin (Saddle.startBlock M), ∀ z, ‖F (Fin.castLE hn j) z‖ ≤ radius M H/1000000)
    (common : ∀ i j : Fin (Saddle.startBlock M), F (Fin.castLE hn i) 0 = F (Fin.castLE hn j) 0)
    (later : ∀ j z, ‖F (rear hn j) z‖ ≤
      Pivot.depth M (Saddle.startBlock M::t) (rear hn j) / (8*π))
    (lip : ∀ i, LipschitzWith A (F i))
    (Z : T (rank row) → Fin (rank row-Saddle.startBlock M) → ℂ)
    (hz : ∀ U j, ‖Z U j‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4))) :
    let R := radius M H
    let D := Mollify.field hn R F
    ∃ Q : Param (rank row), ∃ P : T (rank row) → Frame M H (rank row-Saddle.startBlock M),
      Q.radius = Mollify.shifted D (Pivot.base M (Saddle.startBlock M::t)) ∧
      Q.jac = Mollify.derivDet D ∧ (∀ U, Near Q U 9) ∧
      (∀ U ∈ Pivot.core (rank row), Near Q U (1/400)) ∧
      (∀ U, Split (Q.radius U) U (P U).X (P U).s (P U).a (P U).A ∧
        (P U).I = retained R (U ∘ Fin.castLE hn) ∧ (P U).B = Z U) ∧
      ∀ f, Profile n f → Sweep.Regular (index u) M f →
        ExteriorEstimate n (index u) M x H f row (Saddle.startBlock M::t) hn Q P := by
  intro R D
  have c := top_cut h S (by linarith : 0 < H) size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  obtain ⟨Q,q,j,_,w,k,_⟩ := clipped_chart h S len hn pn c top later lip
  let P := fun U => fieldFrame S hn len hr c top common later U (Z U) (hz U)
  have split (U) : Split (Q.radius U) U (P U).X (P U).s (P U).a (P U).A := by
    rw [q];exact field_split S hn len hr c top common later U (Z U) (hz U)
  exact ⟨Q,P,q,j,w,k,fun U => ⟨split U,rfl,rfl⟩,fun _ hf e =>
    exterior_estimate h S g B hf e large size hn Q P len same split (fun _ => rfl)⟩

end OPAC038.Shift
