import SpinWeight

/-!
# Separating repeated-block walls from regular factors

The two Weyl factors on each within-block edge are paired before taking
any absolute value. Vanishing power sums and collisions are allowed.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

def wallTerm (ρ : Radii) (x : T r) (p : Pair) :=
  weyl ρ p x * weyl ρ p.swap x

def walls (ks : List ℕ) (ρ : Radii) (x : T r) :=
  ((Phase.along ks).map (wallTerm ρ x)).prod

def regular (n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) (ρ : Radii) (x : T (rank row)) :=
  mon ρ (target row) x * ((S ρ 1 x)^(f 1-1) * highProduct ρ f (n-1) x) *
    discriminant ρ (Phase.across ks) x

theorem pair_prod (ρ : Radii) (x : T r) (ps : List Pair) :
    (ps.map (wallTerm ρ x)).prod =
      discriminant ρ ps x * discriminant ρ (ps.map Prod.swap) x := by
  induction ps with
  | nil => simp [discriminant]
  | cons p ps ih =>
    simp only [discriminant,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih,wallTerm]
    ring

theorem weight_split (len : ks.sum = rank row) (n : ℕ) (f : ℕ → ℕ)
    (ρ : Radii) (x : T (rank row)) :
    Torus.weight ρ n f row ks x = walls ks ρ x * regular n f row ks ρ x := by
  have a := ((Phase.pairing ks).map (fun p => weyl ρ p x)).prod_eq
  have b := ((Phase.split_roots ks).map (fun p => weyl ρ p x)).prod_eq
  rw [len,List.map_append,List.prod_append] at b
  rw [Torus.weight,polynomial,walls,pair_prod,regular]
  unfold discriminant
  rw [a,← b]
  ring

theorem wall_zero (len : ks.sum = r) (ρ : Radii) (x : T r)
    (u v : Fin r) (uv : u ≠ v)
    (slot : OPAC038.Pivot.slot ks u = OPAC038.Pivot.slot ks v)
    (node : wave ρ u 1 x = wave ρ v 1 x) :
    walls ks ρ x = 0 := by
  have t (k l : Fin r) (lt : k < l) (sl : OPAC038.Pivot.slot ks k = OPAC038.Pivot.slot ks l)
      (e : wave ρ k 1 x = wave ρ l 1 x) : walls ks ρ x = 0 := by
    have h : (k.val,l.val) ∈ Phase.along ks := by
      apply List.mem_filter.mpr
      exact ⟨(roots_spec _ _ _).mpr ⟨lt,by rw [len]; exact l.isLt⟩,decide_eq_true sl⟩
    have z : wave ρ k (-1) x * wave ρ k 1 x = 1 := by
      rw [← wave_add,show (-1:ℤ)+1=0 by decide]
      simp [wave,k.isLt]
    have p : weyl ρ (k.val,l.val) x = 0 := by
      change 1-wave ρ k (-1) x * wave ρ l 1 x = 0
      rw [← e,z,sub_self]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨_,h,by rw [wallTerm,p,zero_mul]⟩)
  rcases lt_or_gt_of_ne uv with a|a
  · exact t u v a slot node
  · exact t v u a slot.symm node.symm

variable (a : Sample)


def densityGauss {p : ℕ} (x : Fin p → ℝ) :=
  Real.exp (-(p:ℝ) * (∑ i, (x i)^2)/2)

def g (z : Product a) (k : Fin (blocks a)) :=
  if k = first a then densityGauss (Compact.Slice.restorePair (0,z k))
  else densityGauss (z k)

def v (z : Product a) (k : Fin (blocks a)) :=
  if k = first a then (Compact.Powers.delta (Compact.Slice.restorePair (0,z k)))^2
  else (Compact.Powers.delta (z k))^2

def gaussian (z : Product a) := ∏ k, g a z k
def vand (z : Product a) := ∏ k, v a z k

theorem block_eq (z : Product a) (k : Fin (blocks a)) :
    blockWeight a k (z k) = g a z k * v a z k := by
  unfold blockWeight g v
  split <;> rfl

theorem joint_eq (z : Product a) :
    jointWeight a z = gaussian a z * vand a z := by
  simp only [jointWeight,block_eq,Finset.prod_mul_distrib,gaussian,vand]

theorem gaussian_pos (z : Product a) : 0 < gaussian a z := by
  exact Finset.prod_pos (fun k _ => by unfold g; split <;> exact Real.exp_pos _)

theorem collision {p : ℕ} (X : Fin p → ℝ) (hz : (Compact.Powers.delta X)^2 = 0) :
    ∃ i j : Fin p, i < j ∧ X i = X j := by
  have h : Compact.Powers.delta X = 0 := by
    by_contra ne
    exact (pow_ne_zero 2 ne) hz
  unfold Compact.Powers.delta at h
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp h
  obtain ⟨j,hj,hij⟩ := Finset.prod_eq_zero_iff.mp hi
  exact ⟨i,j,Finset.mem_Ioi.mp hj,(sub_eq_zero.mp hij).symm⟩

theorem picked_collision (z : Product a) (h : vand a z = 0) :
    (∃ i j : Fin (topDim a + 1), i < j ∧
      Compact.Slice.restorePair (0,z (first a)) i =
      Compact.Slice.restorePair (0,z (first a)) j) ∨
    (∃ (k : Fin a.tail.length) (i j : Fin (laterDim a k)), i < j ∧
      z k.succ i = z k.succ j) := by
  obtain ⟨k,_,hk⟩ := Finset.prod_eq_zero_iff.mp h
  change Fin (a.tail.length+1) at k
  cases k using Fin.cases with
  | zero =>
    left
    change v a z (first a) = 0 at hk
    rw [v,if_pos rfl] at hk
    exact collision _ hk
  | succ k =>
    right
    rw [v,if_neg (show k.succ ≠ first a from Fin.succ_ne_zero _)] at hk
    exact ⟨k,collision _ hk⟩

#print axioms weight_split
#print axioms wall_zero
#print axioms joint_eq
#print axioms picked_collision
end OPAC038.Torus.Iterated.Fitted.Spin
