import FittedAngles
import HighAtWidth

/-! Exact reindexing between the top angular variables and the first
family of labels in a comparison frame. The open comparisons in the
chart agree with the closed ones of the frame away from the faces. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

private theorem rad_cast {n m : ℕ} (e : n = m) (x : T n) :
    rad (fun i => x (Fin.cast e.symm i)) = rad x := by
  cases e
  rfl

private theorem pivot_cast {n m : ℕ} (e : n = m) (x : T n) (b : ℝ) :
    pivot b (fun i => x (Fin.cast e.symm i)) = pivot b x := by
  cases e
  rfl

namespace Geometry
variable (g : Geometry a) (x : Circles a)

def FrameRegular : Prop :=
  rad (x (first a)) ≠ g.D.b / 16 ∧
    (x (first a) ∈ g.D.narrow → ∀ k, dist (x (first a) k) (g.D.centre (x (first a))) ≠ g.D.b)

def frameI : Finset (Fin (N a)) :=
  (deletedIn a (g.deleted x) (first a))ᶜ

def frameX (i : Fin (N a)) :=
  g.D.relative (x (first a)) (Fin.cast (dim_top a).symm i)

theorem frame_miss : (g.frameI x)ᶜ.card = removed (a:=a) (g.deleted x) (first a) := by
  rw [frameI,compl_compl,← card_deleted,Fintype.card_subtype]
  rfl

theorem frame_mem (i : Fin (N a)) : i ∈ g.frameI x ↔
    x (first a) ∈ g.D.narrow ∧
      dist (x (first a) (Fin.cast (dim_top a).symm i)) (g.D.centre (x (first a))) < g.D.b := by
  have h := top_kept_iff g.D g.radii (pack a x) (J:=g.deleted x) rfl
    (Fin.cast (dim_top a).symm i)
  rw [pack_apply] at h
  simp only [frameI,mem_compl,deletedIn,mem_filter,mem_univ,true_and]
  simpa only [topKey,Fin.cast_refl] using h

theorem frame_saved (i : Fin (N a)) :
    g.savedEntry x (first a) i =
      ((Outlier.replace (g.frameX x) (g.frameI x) i / g.t : ℝ):ℂ) := by
  change (if i ∈ deletedIn a (g.deleted x) (first a) then (0:ℂ)
    else ((g.frameX x i / g.t:ℝ):ℂ)) = _
  by_cases t : i ∈ deletedIn a (g.deleted x) (first a) <;>
    simp [Outlier.replace,frameI,t]

theorem frame_reindex :
    rad (turns (g.frameX x)) = rad (x (first a)) := by
  let y : T (N a) := fun i => x (first a) (Fin.cast (dim_top a).symm i)
  have e : turns (g.frameX x) = fun i => y i + -(g.D.centre (x (first a))) := by
    funext i
    simp only [turns,frameX,Input.relative,cast_rel,y,sub_eq_add_neg]
  rw [e,Mollify.rad_rotate]
  exact rad_cast (dim_top a) _

theorem frame_narrow (h : g.FrameRegular x) (n : x (first a) ∈ g.D.narrow) :
    ∃ V : T (N a), rad V ≤ g.D.b/16 ∧
       g.frameX x = offsets g.D.b V ∧ g.frameI x = inside g.D.b V := by
  let y : T (N a) := fun i => x (first a) (Fin.cast (dim_top a).symm i)
  have e : pivot g.D.b y = g.D.centre (x (first a)) :=
    (pivot_cast (dim_top a) _ _).trans (g.D.centre_narrow n).symm
  refine ⟨y,(rad_cast (dim_top a) _).trans_le (le_of_lt n),?_,?_⟩
  · funext i
    simp only [frameX,Input.relative,offsets,e,y]
  · ext i
    rw [frame_mem,inside,mem_filter,e]
    simp only [n,mem_univ,true_and]
    exact ⟨fun h => h.le,fun l => lt_of_le_of_ne l (h.2 n _)⟩

theorem frame_wide (h : g.FrameRegular x) (n : x (first a) ∉ g.D.narrow) :
    g.D.b/16 < rad (turns (g.frameX x)) ∧ g.frameI x = ∅ := by
  rw [frame_reindex]
  refine ⟨lt_of_le_of_ne (not_lt.mp n) h.1.symm,?_⟩
  ext i
  simp [frame_mem,n]

#print axioms frame_mem
#print axioms frame_saved
#print axioms frame_narrow
#print axioms frame_wide
end Geometry
end OPAC038.Torus.Iterated.Fitted.Outside

