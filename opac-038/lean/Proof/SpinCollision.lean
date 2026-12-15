import SpinWalls
import SpinLabels
import SpinChart

/-!
# Vanishing at repeated coordinates on the fitted row

Use the physical order of the blocks. Only the base radii, scalar
functions and widths are tied within a block. No nonvanishing
assumption is used on the traces, discriminant, or Jacobian.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

variable {i j : ℕ}

def left (hr : r = i+j) (k : Fin i) : Fin r := ⟨k.val, by omega⟩
def right (hr : r = i+j) (k : Fin j) : Fin r := ⟨i+k.val, by omega⟩

theorem left_wave (D : Input i j) (hr : r = i+j) (U : T i) (V : T j) (k : Fin i) :
    let C := D.contour hr
    wave (C.radius (U,V)) (left hr k) 1 (C.angle (U,V)) =
      (D.topBase k : ℂ) * Complex.exp (Deformation.turn * D.top k U) * fourier 1 (U k) := by
  subst r
  dsimp only
  rw [D.radius_eq,D.angle_eq]
  change wave _ (Fin.castAdd j k).val _ _ = _
  rw [wave,dif_pos (Fin.isLt _)]
  change _ * fourier 1 (Fin.append U _ (Fin.castAdd j k)) = _
  simp only [Fin.append_left,Stage.joinRadii,Fin.coe_castAdd,if_pos k.isLt,
    Mollify.shifted,dif_pos k.isLt,zpow_one,Units.val_mul,Units.val_mk0]

theorem right_wave (D : Input i j) (hr : r = i+j) (U : T i) (V : T j) (k : Fin j) :
    let C := D.contour hr
    wave (C.radius (U,V)) (right hr k) 1 (C.angle (U,V)) =
      (D.laterBase k : ℂ) * Complex.exp (Deformation.turn * D.later k V) *
        fourier 1 (V k + D.centre U) := by
  subst r
  dsimp only
  rw [D.radius_eq,D.angle_eq]
  change wave _ (Fin.natAdd i k).val _ _ = _
  rw [wave,dif_pos (Fin.isLt _)]
  change _ * fourier 1 (Fin.append U _ (Fin.natAdd i k)) = _
  simp only [Fin.append_right,Stage.joinRadii,Fin.coe_natAdd,if_neg (show ¬ i + k.val < i by omega),
    Nat.add_sub_cancel_left,Mollify.shifted,dif_pos k.isLt,zpow_one,
    Units.val_mul,Units.val_mk0,Pi.add_apply]

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ}

structure Tied (D : Angles a) (s : Fin (tail a) → ℝ) : Prop where
  top : ∀ u v : Fin (topDim a + 1), D.topBase u = D.topBase v ∧ D.topFn u = D.topFn v
  later : ∀ u v : Fin (tail a), (byBlock a u).1 = (byBlock a v).1 →
    D.laterBase u = D.laterBase v ∧ D.laterFn u = D.laterFn v ∧ s u = s v

def wallAt (D : Angles a) (U : T (topDim a+1)) (V : T (tail a)) :=
  let C := D.contour (rank_eq a)
  walls a.ks (C.radius (U,V)) (C.angle (U,V))

theorem left_zero (tie : Tied D s) (U : T (topDim a+1)) (V : T (tail a))
    (k l : Fin (topDim a+1)) (ne : k ≠ l) (eq : U k = U l) :
    wallAt D U V = 0 := by
  have h1 : k.val < N a := by rw [N,← dim_top]; exact k.isLt
  have h2 : l.val < N a := by rw [N,← dim_top]; exact l.isLt
  apply wall_zero a.len _ _ (left (rank_eq a) k) (left (rank_eq a) l)
  · intro e
    have z := congrArg Fin.val e
    exact ne (Fin.ext z)
  · change OPAC038.Pivot.slot (N a :: a.tail) k.val = OPAC038.Pivot.slot (N a :: a.tail) l.val
    rw [OPAC038.Pivot.slot,OPAC038.Pivot.slot,if_pos h1,if_pos h2]
  · have t : D.top k U = D.top l U := by
      unfold Input.top Mollify.field
      simp only [eq,(tie.top k l).2]
    rw [left_wave,left_wave,t,eq,(tie.top k l).1]

theorem right_zero (tie : Tied D s) (U : T (topDim a+1)) (V : T (tail a))
    (k l : Fin (tail a)) (ne : k ≠ l) (same : (byBlock a k).1 = (byBlock a l).1)
    (eq : V k = V l) : wallAt D U V = 0 := by
  obtain ⟨ha,hb,_⟩ := tie.later k l same
  apply wall_zero a.len _ _ (right (rank_eq a) k) (right (rank_eq a) l)
  · intro e
    exact ne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  · change OPAC038.Pivot.slot a.ks (dim a (first a)+1+k.val) =
      OPAC038.Pivot.slot a.ks (dim a (first a)+1+l.val)
    rw [dim_top]
    change OPAC038.Pivot.slot a.ks (N a+k.val) = OPAC038.Pivot.slot a.ks (N a+l.val)
    rw [block_slot,block_slot,same]
  · have t : D.later k V = D.later l V := by rw [Input.later,Input.later,eq,hb]
    rw [right_wave,right_wave,t,eq,ha]

def sourceAt (a : Sample) (x : Coord a (first a)) (y : Fin (tail a) → ℝ) :=
  (coords a (byBlock a)).symm (x,y)

def argument (a : Sample) (t : ℝ) (s y : Fin (tail a) → ℝ) (x : Coord a (first a)) :=
  (centred (stretch (fun _ => t) x) 0,turns (stretch s y))

theorem collision_zero (tie : Tied D s)
    (t : ℝ) (y : Fin (tail a) → ℝ) (x : Coord a (first a))
    (h : vand a (sourceAt a x y) = 0) :
    wallAt D (argument a t s y x).1 (argument a t s y x).2 = 0 := by
  rcases picked_collision a _ h with ⟨k,l,lt,e⟩|⟨m,k,l,lt,e⟩
  · apply left_zero tie _ _ k l lt.ne
    unfold sourceAt at e
    rw [coords_first] at e
    simp only [argument,centred,turns,restore_stretch,e]
  · let u := (byBlock a).symm ⟨m,k⟩
    let v := (byBlock a).symm ⟨m,l⟩
    have eq : (byBlock a u).1 = (byBlock a v).1 := by
      simp only [u,v,Equiv.apply_symm_apply]
    have ne : u ≠ v := by
      intro w
      have q : (⟨m,k⟩ : Key (laterDim a)) = ⟨m,l⟩ := (byBlock a).symm.injective w
      exact lt.ne (by simpa using q)
    apply right_zero tie _ _ u v ne eq
    unfold sourceAt at e
    rw [coords_rest,coords_rest] at e
    have ey : y u = y v := e
    have es := (tie.later u v eq).2.2
    change ((s u * y u : ℝ) : UnitAddCircle) = ((s v * y v : ℝ) : UnitAddCircle)
    rw [ey,es]

#print axioms left_zero
#print axioms right_zero
#print axioms collision_zero
end OPAC038.Torus.Iterated.Fitted.Spin
