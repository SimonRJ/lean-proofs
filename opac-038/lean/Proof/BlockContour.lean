import FittedQuantifiers

/-!
# A blockwise construction of the fitted contour

A field is shared by all labels of a block. The block index of a later
label is the physical one from Spin.byBlock, so the construction respects
the equal rows. The only numerical hypotheses on a field are on its base
radius and its supremum. The common Lipschitz constant for later circles
is constructed from the individual constants.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

structure BlockField where
  base : ℂˣ
  fn : UnitAddCircle → ℂ
  lip : NNReal
  lipschitz : LipschitzWith lip fn
  near : ‖(base : ℂ) - 1‖ ≤ 1/1000
  bound : ∀ z, ‖fn z‖ ≤ 1/1000/(2*Real.pi)

namespace BlockField

theorem base_bound {d : ℝ} (h : 0 ≤ d ∧ d ≤ 1/1000) :
    ‖Complex.exp (-(d:ℂ)) - 1‖ ≤ 1/1000 := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hh : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1)
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [h.2, Real.add_one_le_exp (-d)]

def ofDepth (d : ℝ) (hd : 0 ≤ d ∧ d ≤ 1/1000) (fn : UnitAddCircle → ℂ)
    (lip : NNReal) (hl : LipschitzWith lip fn)
    (hb : ∀ z, ‖fn z‖ ≤ 1/1000/(2*Real.pi)) : BlockField where
  base := Units.mk0 (Complex.exp (-(d:ℂ))) (Complex.exp_ne_zero _)
  fn := fn
  lip := lip
  lipschitz := hl
  near := base_bound hd
  bound := hb

theorem turn_size : ‖Deformation.turn‖ = 2*Real.pi := by
  rw [Deformation.turn,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  norm_num

theorem cap_size : ‖Deformation.turn‖ * (1/1000/(2*Real.pi)) ≤ 1/1000 := by
  rw [turn_size, mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]

theorem scaled (F : BlockField) (z : UnitAddCircle) :
    ‖Deformation.turn‖ * ‖F.fn z‖ ≤ 1/1000 :=
  (mul_le_mul_of_nonneg_left (F.bound z) (norm_nonneg _)).trans cap_size
end BlockField

structure BlockContour (a : Sample) where
  R : ℝ
  t : ℝ
  s : Fin a.tail.length → ℝ
  τ : ℝ
  ρ : ℝ
  top : BlockField
  later : Fin a.tail.length → BlockField
  large : 10^6 ≤ R
  ht : 0 < t
  hs : ∀ i, 0 < s i
  tf : 1/(a.M:ℝ)^3 ≤ t
  sf : ∀ i, 1/(a.M:ℝ)^3 ≤ s i
  tn : t*R ≤ 1/2000
  sn : ∀ i, s i*R ≤ 1/2000

namespace BlockContour
variable {a : Sample} (B : BlockContour a)

def laterBase (k : ℕ) : ℂˣ :=
  if h : k < tail a then (B.later (byBlock a ⟨k,h⟩).1).base else 1

theorem laterBase_at (k : Fin (tail a)) :
    B.laterBase k.val = (B.later (byBlock a k).1).base := by
  simp only [laterBase,dif_pos k.isLt,Fin.eta]

def input : Angles a where
  hi := Nat.succ_pos _
  b := B.t * B.R
  small := ⟨mul_pos B.ht (lt_of_lt_of_le (by norm_num) B.large),
    B.tn.trans (by norm_num)⟩
  τ := B.τ
  ρ := B.ρ
  topBase := fun _ => B.top.base
  laterBase := B.laterBase
  topFn := fun _ => B.top.fn
  laterFn := fun k => (B.later (byBlock a k).1).fn
  K := 1/1000/(2*Real.pi)
  L := B.top.lip
  L' := ∑ i, (B.later i).lip
  bound := fun _ => B.top.bound
  topLip := fun _ => B.top.lipschitz
  laterLip := fun k => (B.later (byBlock a k).1).lipschitz.weaken
    (single_le_sum (f:=fun i => (B.later i).lip) (fun _ _ => bot_le) (mem_univ _))

def geometry : Geometry a where
  D := B.input
  L := B.R
  t := B.t
  s := B.s
  large := B.large
  ht := B.ht
  db := rfl
  dn := B.tn
  hs := B.hs
  hw := B.sn

theorem floors : B.geometry.Floors := ⟨B.tf, B.sf⟩

theorem small : B.geometry.D.Small := by
  refine ⟨fun _ => B.top.near, ?_, BlockField.cap_size, ?_⟩
  · intro k
    change ‖(B.laterBase k.val : ℂ) - 1‖ ≤ 1/1000
    rw [B.laterBase_at]
    exact (B.later _).near
  · exact fun k y => (B.later (byBlock a k).1).scaled y

theorem tied : Tied B.geometry.D B.geometry.scales := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩, ?_⟩
  intro u v huv
  change B.laterBase u.val = B.laterBase v.val ∧
    (B.later (byBlock a u).1).fn = (B.later (byBlock a v).1).fn ∧
    B.s (byBlock a u).1 = B.s (byBlock a v).1
  rw [B.laterBase_at, B.laterBase_at, huv]
  exact ⟨rfl,rfl,rfl⟩
end BlockContour

namespace BlockField

/-- The depth assigned by the fitted plan to later block i. -/
abbrev fittedDepth (a : Sample) (i : Fin a.tail.length) :=
  Tilt.Saddle.delta a.M a.tail.length (i.val+1)

theorem fittedDepth_at (a : Sample) (k : Fin (tail a)) :
    Pivot.depth a.M a.ks (N a + k.val) = fittedDepth a (byBlock a k).1 := by
  rw [Pivot.depth,block_slot]
  simp only [Sample.ks,List.length_cons,Nat.add_sub_cancel,fittedDepth]

theorem fittedDepth_bounds (a : Sample) (i : Fin a.tail.length) :
    0 ≤ fittedDepth a i ∧ fittedDepth a i ≤ 1/1000 := by
  have hi : 0 < laterDim a i := dim_pos a i.succ (Fin.succ_ne_zero _)
  let j : Key (laterDim a) := ⟨i,⟨0,hi⟩⟩
  have h (k : Fin (tail a)) : N a + k.val < a.ks.sum := by
    rw [a.len,split_rank]
    exact Nat.add_lt_add_left k.isLt _
  have z := Pivot.tiny a.h a.S.toSampling (h ((byBlock a).symm j))
  rw [fittedDepth_at, Equiv.apply_symm_apply] at z
  exact z

def ofLater (a : Sample) (i : Fin a.tail.length) (fn : UnitAddCircle → ℂ)
    (lip : NNReal) (hl : LipschitzWith lip fn)
    (hb : ∀ z, ‖fn z‖ ≤ 1/1000/(2*Real.pi)) : BlockField :=
  ofDepth (fittedDepth a i) (fittedDepth_bounds a i) fn lip hl hb

theorem ofLater_base (a : Sample) (k : Fin (tail a)) (fn : UnitAddCircle → ℂ)
    (lip : NNReal) (hl : LipschitzWith lip fn)
    (hb : ∀ z, ‖fn z‖ ≤ 1/1000/(2*Real.pi)) :
    (ofLater a (byBlock a k).1 fn lip hl hb).base = Pivot.base a.M a.ks (N a + k.val) := by
  simp only [ofLater,ofDepth,Pivot.base,fittedDepth_at]

end BlockField

#print axioms BlockField.base_bound
#print axioms BlockField.fittedDepth_bounds
#print axioms BlockField.ofLater_base
#print axioms BlockContour.floors
#print axioms BlockContour.small
#print axioms BlockContour.tied

end OPAC038.Torus.Iterated.Fitted.Outside

