import OutsidePadded

/-! On the actual cell all indicator functions can be removed.
Each term records the smaller Gaussian-Vandermonde weight, the
retained trace and the full-centre squared fluctuation. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open PhaseSum Clipped
variable {a : Sample}

structure RetainedTerm where
  W : ℝ
  trace : ℝ
  fluct : ℝ
  changed : Bool
  base_nn : 0 ≤ W
  fluct_nn : 0 ≤ fluct

namespace RetainedTerm
def exponent (d : RetainedTerm) :=
  d.trace^2/2 + (if d.changed then 1/2304 else 1/1152)*d.fluct

def full (a : Sample) (L : ℝ) (i : Index a) (y : Coord a i) : RetainedTerm :=
  ⟨blockWeight a i y,0,Ysq a L i y,false,by
    unfold blockWeight
    split <;> exact Compact.Slice.weight_nonneg _ _,Ysq_nonneg _ _ _ _⟩

def partialList {p : ℕ} (k m : ℕ) (L b : ℝ) (y : Vector p) : RetainedTerm :=
  ⟨Compact.Slice.weight k y,b,(padded k m L y)^2,true,
    Compact.Slice.weight_nonneg _ _,sq_nonneg _⟩

theorem full_eq (a : Sample) (L : ℝ) (i : Index a) (y : Coord a i) :
    unchanged a L i y = (full a L i y).W * exp (full a L i y).exponent := by
  simp only [unchanged,full,exponent,Ysq,Bool.false_eq_true,if_false]
  congr 2
  ring

theorem partial_eq {p : ℕ} (k m : ℕ) (L b : ℝ) (y : Vector p) :
    exp (b^2/2) * ordinary k p m L (1/2304) y =
      (partialList k m L b y).W * exp (partialList k m L b y).exponent := by
  simp only [ordinary,partialList,exponent,if_true,Real.exp_add]
  ring

theorem box_eq {p : ℕ} (k m : ℕ) (L : ℝ) (y : Vector p) :
    ordinary k p m L (1/2304) y =
      (partialList k m L 0 y).W * exp (partialList k m L 0 y).exponent := by
  simpa using partial_eq k m L 0 y

theorem exponent_floor (v : RetainedTerm) :
    v.trace^2/2 + v.fluct/2304 ≤ v.exponent := by
  unfold exponent
  split <;> linarith only [v.fluct_nn]
end RetainedTerm

namespace Geometry
variable (g : Geometry a) (x : Circles a)
open RetainedTerm

theorem pack_later (i : Fin a.tail.length) (v : Fin (laterDim a i)) :
    (pack a x).2 ((byBlock a).symm ⟨i,v⟩) = x i.succ v := by
  rw [pack_apply]
  change (fun b : Key (laterDim a) => x b.1.succ b.2)
    (byBlock a ((byBlock a).symm ⟨i,v⟩)) = _
  rw [Equiv.apply_symm_apply]

theorem top_present (h : removed (a:=a) (g.deleted x) (first a) = 0) :
    x (first a) ∈ topFull g.D := by
  change removed (a:=a) (pickedSet g.D g.radii (pack a x)) (first a) = 0 at h
  rw [topCount,card_eq_zero] at h
  have e (i : Fin (topDim a+1)) : topKey a i ∉ g.deleted x := by
    unfold deleted
    rw [topKey_iff,h]
    simp
  have all (i : Fin (topDim a+1)) :=
    (top_kept_iff g.D g.radii (pack a x) (J:=g.deleted x) rfl i).mp (e i)
  simp only [pack_apply] at all
  exact ⟨(all 0).1,fun i => (all i).2⟩

theorem later_present (i : Fin a.tail.length) (h : removed (a:=a) (g.deleted x) i.succ = 0) :
    x i.succ ∈ sector (fun _ => g.s i * g.L) := by
  intro j
  let v := Fin.cast (suffix_size a i) j
  have ne : (⟨i.succ,v⟩ : NameAt a) ∉ g.deleted x := by
    intro mem
    have z : (⟨i.succ,v⟩ : NameAt a) ∈ (g.deleted x).filter (fun b => b.1 = i.succ) :=
      mem_filter.mpr ⟨mem,rfl⟩
    unfold removed at h
    rw [card_eq_zero] at h
    rw [h] at z
    simp at z
  have t := (suffix_kept_iff g.D g.radii (pack a x) (J:=g.deleted x) rfl i v).mp ne
  have b : suffixIndex a i v = (byBlock a).symm ⟨i,j⟩ := by
    simp [suffixIndex,v]
  rw [b,pack_later,radii,scales,Equiv.apply_symm_apply] at t
  exact t

def firstData : RetainedTerm :=
  let J := g.deleted x
  let m := removed (a:=a) J (first a)
  let d := top a - m - 1
  let y := x (first a)
  if m = 0 then full a g.L (first a) (fun j => g.D.relative y j.succ / g.t)
  else if m = top a then partialList (topDim a+1) (topDim a+1) g.L 0 (0 : Vector 0)
  else if h : d+1+m = top a ∧ 9*top a ≤ 10*(d+1) then
    let z := topVector g.D (splitTop (a:=a) J h.1) g.t y
    partialList (topDim a+1) m g.L (∑ i, z i) z
  else partialList (topDim a+1) m g.L 0 (0 : Vector 0)

set_option maxHeartbeats 360000 in
theorem first_exact :
    rawTopChoice g.D g.L g.t (1/2304) (g.deleted x) (x (first a)) =
      (g.firstData x).W * exp (g.firstData x).exponent := by
  unfold firstData rawTopChoice
  dsimp only
  split
  · rename_i h
    rw [fixedTop,Set.indicator_of_mem (g.top_present x h)]
    exact full_eq _ _ _ _
  · split
    · exact box_eq _ _ _ _
    · rename_i ne
      have hp := partial_top_valid g.D g.radii (pack a x) (J:=g.deleted x) rfl ne
      rw [dif_pos hp]
      have he := top_on_cell g.D g.radii (pack a x) (J:=g.deleted x) rfl hp.1 g.t g.L (1/2304)
      have e : (pack a x).1 = x (first a) := by rw [pack_apply]
      rw [e] at he
      dsimp only at he
      rw [he]
      simp only [dif_pos hp]
      exact partial_eq _ _ _ _ _

def laterData (i : Fin a.tail.length) : RetainedTerm :=
  let J := g.deleted x
  let y := x i.succ
  let e := splitLater (a:=a) J i (kept_eq (a:=a) J i)
  if removed (a:=a) J i.succ = 0 then
    full a g.L i.succ (fun j => rel (y j) / g.s i)
  else partialList (laterDim a i) (removed (a:=a) J i.succ) g.L 0
    (fun j => rel (y (e.symm (.inl j))) / g.s i)

theorem later_exact (i : Fin a.tail.length) :
    rawLaterChoice a g.L (g.s i) (1/2304) (g.deleted x) i (x i.succ) =
      (g.laterData x i).W * exp (g.laterData x i).exponent := by
  unfold rawLaterChoice laterData
  dsimp only
  split
  · rename_i h
    erw [fixedLater,Set.indicator_of_mem (g.later_present x i h)]
    exact full_eq _ _ _ _
  · have b := later_on_cell (L:=g.L) g.D (pack a x) g.s (g.deleted x) i (1/2304) rfl (g.hw i)
    dsimp only at b
    simp_rw [pack_later] at b
    exact b.trans (box_eq _ _ _ _)

def records : Index a → RetainedTerm := Fin.cons (g.firstData x) (g.laterData x)
def Wret := ∏ i, (g.records x i).W
def Gsq := (g.firstData x).trace^2
def fluctTotal := ∑ i, (g.records x i).fluct

theorem product_exact : g.paddedProduct x =
    g.Wret x * exp (∑ i, (g.records x i).exponent) := by
  rw [Wret,exp_sum,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  induction i using Fin.cases with
  | zero => exact g.first_exact x
  | succ i => exact g.later_exact x i

set_option maxHeartbeats 600000 in
theorem product_lower :
    g.Wret x * exp (g.Gsq x/2 + g.fluctTotal x / 2304) ≤ g.paddedProduct x := by
  rw [product_exact]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (g.records x i).base_nn)
  rw [exp_le_exp]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun i _ => (g.records x i).exponent_floor)
  rw [sum_add_distrib,fluctTotal,sum_div]
  change (g.records x (first a)).trace^2/2 + _ ≤ _
  exact add_le_add (single_le_sum (f:=fun i => (g.records x i).trace^2/2)
    (fun i _ => by positivity) (mem_univ (first a))) le_rfl

#print axioms first_exact
#print axioms later_exact
#print axioms product_exact
#print axioms product_lower
end Geometry

end OPAC038.Torus.Iterated.Fitted.Outside

