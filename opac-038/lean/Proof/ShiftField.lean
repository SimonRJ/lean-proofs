import ShiftFrame
import ShiftDepth

/-!
## Geometric data of the shifted contour

The choice of inliers, the top shifts and the actual later nodes are all
determined by the point of the torus. The later reference nodes may be
chosen separately, subject to the same depth limit. In the wide region
every label of the first block is replaced.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Tilt Tilt.Sweep Tilt.Growth WindowLaw Outlier Clipped

variable {N m d n M u x y : ℕ} {H R : ℝ} {t : List ℕ}

def retained (R : ℝ) (V : T N) : Finset (Fin N) :=
  if rad V ≤ R/16 then inside R V else ∅

def fieldRef (hn : N ≤ m) (R : ℝ) (F : Fin m → UnitAddCircle → ℂ) (V : T N) :
    Fin N → ℂ :=
  if rad V ≤ R/16 then atReplacement hn R F V else 0

theorem rad_offsets (V : T N) (R : ℝ) : rad (turns (offsets R V)) = rad V := by
  have e : turns (offsets R V) = fun i => V i + -pivot R V := by
    funext i
    rw [turns,offsets,cast_rel,sub_eq_add_neg]
  rw [e,Mollify.rad_rotate]

theorem field_moves (hn : N ≤ m) (U : T m) (c : Cut R)
    {F : Fin m → UnitAddCircle → ℂ}
    (small : ∀ j : Fin N, ∀ z, ‖F (Fin.castLE hn j) z‖ ≤ R/1000000)
    (common : ∀ i j : Fin N, F (Fin.castLE hn i) 0 = F (Fin.castLE hn j) 0) :
    let V : T N := U ∘ Fin.castLE hn
    Moves (retained R V) (2*π*R) (topLog hn (Mollify.field hn R F) U)
      (fun i => (fieldRef hn R F V i).re)
      (topArg hn (Mollify.field hn R F) U) (fun i => (fieldRef hn R F V i).im) := by
  intro V
  by_cases w : rad V ≤ R/16
  · simp only [retained,fieldRef,if_pos w]
    exact narrow_moves hn U c small common w
  · simp only [retained,fieldRef,if_neg w,Pi.zero_apply,Complex.zero_re,Complex.zero_im]
    exact wide_moves hn U c.pos.le small

section
variable (S : Sampling d n M) (hn : Saddle.startBlock M ≤ m)
    (len : (Saddle.startBlock M::t).sum = m) (hr : m - Saddle.startBlock M ≤ M)
    (c : Cut (radius M H)) {F : Fin m → UnitAddCircle → ℂ}
    (small : ∀ j : Fin (Saddle.startBlock M), ∀ z,
      ‖F (Fin.castLE hn j) z‖ ≤ radius M H/1000000)
    (common : ∀ i j : Fin (Saddle.startBlock M), F (Fin.castLE hn i) 0 = F (Fin.castLE hn j) 0)
    (later : ∀ j z, ‖F (rear hn j) z‖ ≤
      Pivot.depth M (Saddle.startBlock M::t) (rear hn j) / (8*π))
    (U : T m) (Z : Fin (m-Saddle.startBlock M) → ℂ)
    (hz : ∀ j, ‖Z j‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4)))

include S hn len hr c small common later U Z hz in
/-- An explicit frame for every point, without selecting a witness by choice. -/
def fieldFrame : Frame M H (m-Saddle.startBlock M) :=
  let R := radius M H
  let V : T (Saddle.startBlock M) := U ∘ Fin.castLE hn
  let D := Mollify.field hn R F
  let ρ := Mollify.shifted D (Pivot.base M (Saddle.startBlock M::t)) U
  { X := offsets R V
    I := retained R V
    s := topLog hn D U
    t := fun i => (fieldRef hn R F V i).re
    a := topArg hn D U
    b := fun i => (fieldRef hn R F V i).im
    A := laterNodes hn ρ U (pivot R V)
    B := Z
    hr := hr
    mv := field_moves hn U c small common
    depthA := later_depth S hn len R F U _ later
    depthB := hz
    geometry := by
      by_cases w : rad V ≤ R/16
      · exact .inl ⟨V,w,rfl,by rw [retained,if_pos w]⟩
      · right
        refine ⟨?_,?_,?_,?_⟩
        · rw [rad_offsets];exact lt_of_not_ge w
        · rw [retained,if_neg w]
        · funext i
          simp only [fieldRef,if_neg w,Pi.zero_apply,Complex.zero_re]
        · funext i
          simp only [fieldRef,if_neg w,Pi.zero_apply,Complex.zero_im] }

include S hn len hr c small common later U Z hz in
theorem field_split :
    let R := radius M H
    let ρ := Mollify.shifted (Mollify.field hn R F) (Pivot.base M (Saddle.startBlock M::t)) U
    let p := fieldFrame S hn len hr c small common later U Z hz
    Split ρ U p.X p.s p.a p.A :=
  shifted_split hn M t (Mollify.field hn (radius M H) F) U (radius M H)

include S hn len hr c small common later U Z hz in
theorem field_frame :
    let R := radius M H
    let ρ := Mollify.shifted (Mollify.field hn R F) (Pivot.base M (Saddle.startBlock M::t)) U
    ∃ p : Frame M H (m-Saddle.startBlock M),
      Split ρ U p.X p.s p.a p.A ∧ p.I = retained R (U ∘ Fin.castLE hn) ∧ p.B = Z := by
  exact ⟨fieldFrame S hn len hr c small common later U Z hz,
    field_split S hn len hr c small common later U Z hz,rfl,rfl⟩
end

end OPAC038.Shift
