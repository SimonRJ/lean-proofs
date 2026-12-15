import QuantSevere
import QuantAngular
import QuantFrameMake
import ShiftTrace

/-! Physical indices and chord distances in the same coordinate order
as the tilted density. The real shift is retained even on deleted nodes. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Severe
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Later Clipped
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def idx (a : Sample) (k : ℕ) : Fin (rank a.row) :=
  if h : k < rank a.row then ⟨k,h⟩ else ⟨0,a.rank_pos⟩

theorem indexing (a : Sample) (k : ℕ) (h : k < rank a.row) :
    (idx a k).val = k := by rw [idx, dif_pos h]

theorem left_index (i : Fin (N a)) :
    idx a i.val = Spin.left (rank_eq a) (Fin.cast (dim_top a).symm i) := by
  have le : N a ≤ rank a.row := by
    change Saddle.startBlock a.M ≤ _
    rw [← a.len]; exact Nat.le_add_right _ _
  exact Fin.ext (indexing a _ (i.isLt.trans_le le))

theorem right_index (i : Fin a.tail.length) (v : Fin (a.tail.get i)) :
    idx a (laterBefore a i + v.val) = Spin.right (rank_eq a) (suffixIndex a i v) := by
  have hk : laterBefore a i + v.val < rank a.row := by
    have hr := (laterRank a i).2.2
    rw [suffix_size] at hr
    omega
  apply Fin.ext
  rw [indexing a _ hk]
  change Saddle.startBlock a.M + (a.tail.take i.val).sum + v.val =
    (topDim a+1) + ((a.tail.take i.val).sum + v.val)
  rw [dim_top, Nat.add_assoc]

theorem block_iff (i : Fin a.tail.length) (k : ℕ) :
    k ∈ block a i.val ↔ ∃ v : Fin (a.tail.get i), laterBefore a i + v.val = k := by
  have e : prior (N a) (n a) (i.val+1) = laterBefore a i + a.tail.get i := by
    rw [← prior_eq,prior,prior,sum_range_succ,n,dif_pos i.isLt,suffix_size,Nat.add_assoc]
  rw [block,mem_Ico,e,prior_eq]
  constructor
  · intro h
    exact ⟨⟨k - laterBefore a i,by omega⟩,Nat.add_sub_of_le h.1⟩
  · rintro ⟨v,rfl⟩
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left v.isLt _⟩

def labels (a : Sample) (J : Deleted a) : Labels :=
  fun l => (block a l).filter fun k => physicalLabel a (idx a k) ∈ J

theorem slot_label (i : Fin a.tail.length) (v : Fin (a.tail.get i)) :
    physicalLabel a (idx a (laterBefore a i + v.val)) = (⟨i.succ,v⟩ : NameAt a) := by
  rw [right_index, physicalLabel_right, lateKey_index]

theorem slot_kept (g : Geometry a) (x : Circles a) (i : Fin a.tail.length)
    (v : Fin (a.tail.get i)) :
    laterBefore a i + v.val ∉ labels a (g.deleted x) i.val ↔
      |rel (x i.succ (Fin.cast (suffix_size a i).symm v))| < g.s i * g.L := by
  have hs := suffix_kept_iff g.D g.radii (pack a x) (J:=g.deleted x) rfl i v
  rw [suffixIndex,Geometry.pack_later,Geometry.radii,Geometry.scales,Equiv.apply_symm_apply,dist_zero_right] at hs
  have mem : laterBefore a i + v.val ∈ block a i.val := (block_iff i _).mpr ⟨v,rfl⟩
  rw [labels,mem_filter, slot_label, and_iff_right mem,
      hs,abs_rel]

def dir (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) : ℕ → ℂ :=
  nodes (p.physicalRadius U x) (p.physicalAngle U x) (idx a)

def centre (g : Geometry a) (x : Circles a) : ℂ := Shift.rotation (g.D.centre (x (first a)))

theorem shifted_chord (d : ℝ) (w : ℂ) (t c : UnitAddCircle) :
    let z := Complex.exp (-(d:ℂ)) * Complex.exp (Deformation.turn * w) * fourier 1 t
    ‖z / (‖z‖:ℂ) - Shift.rotation c‖ =
      ‖(Outlier.unit (rel (t-c)+w.re)).val - 1‖ := by
  intro z
  have h : z = (‖z‖:ℂ) * (Shift.rotation c *
      (Outlier.unit (rel (t-c)+w.re)).val) := by
    have hn : ‖z‖ = exp (-(d + 2*π*w.im)) := PreparedColumn.shifted_norm d w t
    rw [hn,Complex.ofReal_exp]
    unfold z
    rw [Shift.relative_angle c t,Outlier.unit]
    simp only
    rw [← Complex.exp_add,← mul_assoc,mul_comm _ (Shift.rotation c),
      mul_assoc,← Complex.exp_add,← mul_assoc,mul_comm _ (Shift.rotation c),
      mul_assoc (Shift.rotation c) (Complex.exp _) (Complex.exp _),← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp [Deformation.turn,Complex.mul_re,Complex.mul_im] <;> ring
  have hn : ‖z‖ = exp (-(d + 2*π*w.im)) := PreparedColumn.shifted_norm d w t
  have pos : (‖z‖:ℂ) ≠ 0 := by rw [hn]; exact_mod_cast (exp_pos _).ne'
  rw [div_eq_iff pos |>.mpr (h.trans (mul_comm _ _)),← mul_sub_one, norm_mul,
      Shift.rotation_unit,one_mul]

theorem dir_top (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)
    (i : Fin (N a)) :
    let g := p.safe.widths.geom U
    ‖dir p U x i.val - centre g x‖ =
      ‖(Outlier.unit (g.frameX x i + (p.topShift U x i).re)).val - 1‖ := by
  intro g
  rw [dir,nodes,Damping.directions,left_index]
  simp only
  rw [PreparedColumn.physicalRadius,PreparedColumn.physicalAngle,Damping.node,
      pack_apply,Spin.left_wave]
  exact shifted_chord 0 (p.topShift U x i) _ _

theorem dir_later (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)
    (i : Fin a.tail.length) (v : Fin (a.tail.get i)) :
    let g := p.safe.widths.geom U
    let j := Fin.cast (suffix_size a i).symm v
    ‖dir p U x (laterBefore a i + v.val) - centre g x‖ =
      ‖(Outlier.unit (rel (x i.succ j) + (p.shiftAt U x i.succ j).re)).val - 1‖ := by
  intro g j
  rw [dir,nodes,Damping.directions,right_index]
  simp only
  rw [PreparedColumn.physicalRadius,PreparedColumn.physicalAngle,Damping.node,
      pack_apply,Spin.right_wave]
  let k := suffixIndex a i v
  have ek : byBlock a k = ⟨i,j⟩ := (byBlock a).apply_symm_apply _
  let D := g.D
  let c := D.centre (x (first a))
  let z := ((p.safe.widths.contour U).laterBase k.val:ℂ) *
    Complex.exp (Deformation.turn * D.laterFn k (x (byBlock a k).1.succ (byBlock a k).2)) *
      fourier 1 (x (byBlock a k).1.succ (byBlock a k).2 + c)
  change ‖z / (‖z‖:ℂ) - Shift.rotation c‖ = _
  unfold z
  rw [ek,BlockContour.laterBase_at, ek]
  have e := shifted_chord (laterDepth a i) (D.laterFn k (x i.succ j)) (x i.succ j+c) c
  rw [add_sub_cancel_right] at e
  rw [PreparedColumn.shiftAt,Fin.cons_succ]
  exact e

#print axioms slot_kept
#print axioms dir_top
#print axioms dir_later
end OPAC038.Torus.Iterated.Fitted.Outside.Severe

