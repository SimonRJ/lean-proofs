import LaterWidth

/-!
# Actual prefixes and radial separation of the fitted blocks

The order is the original order of the block list. The mass of a
prefix includes the top block exactly once. The fitted height budget
separates every two distinct later depths by a factor of at least 64.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw

private theorem sum_before (l : List ℕ) (i : Fin l.length) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin l.length => j < i), l.get j) =
      (l.take i.val).sum := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Finset.sum_filter]
      change (∑ k : Fin (xs.length+1), if k < j.succ then (x::xs).get k else 0) = _
      rw [Fin.sum_univ_succ]
      have hz : (0 : Fin (xs.length+1)) < j.succ := Nat.zero_lt_succ j.val
      rw [if_pos hz]
      change x + (∑ k : Fin xs.length, if k.succ < j.succ then xs.get k else 0) =
        x + (xs.take j.val).sum
      rw [← ih j, Finset.sum_filter]
      simp only [Fin.succ_lt_succ_iff]

theorem fitted_previous (a : Sample) (i : Fin a.tail.length) :
    (∑ j ∈ Finset.univ.filter (fun j : Index a => j < i.succ),
      (a.fittedPlan.ks.get j:ℝ)) = (laterBefore a i:ℝ) := by
  rw [← Nat.cast_sum]
  change ((∑ j ∈ Finset.univ.filter (fun j : Fin a.ks.length => j < i.succ),
    a.ks.get j : ℕ) : ℝ) = (laterBefore a i:ℝ)
  rw [sum_before]
  simp only [Sample.ks, Fin.val_succ, List.take_succ_cons, List.sum_cons, laterBefore]

theorem fitted_rank (a : Sample) :
    ∑ j : Index a, (a.fittedPlan.ks.get j:ℝ) = (WindowLaw.rank a.row:ℝ) := by
  rw [← Nat.cast_sum,← List.sum_ofFn,List.ofFn_get]
  exact_mod_cast a.len

theorem laterDepth_stretch (a : Sample) (i j : Fin a.tail.length) (h : i < j) :
    64 * laterDepth a i ≤ laterDepth a j := by
  have t : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  have room : 192*((a.tail.length:ℝ)+1) ≤ Saddle.T a.M := by
    rw [t,List.length_cons]
    exact Saddle.room a.h a.S.toSampling a.g
  have mp : 0 < a.M := by have := big_M a.S.toSampling; omega
  have mo : 1 ≤ (a.M:ℝ) := by exact_mod_cast mp
  refine (Saddle.stretch (l:=i.val+1) mp (by omega) room).trans ?_
  simp only [laterDepth,Saddle.delta,Nat.succ_ne_zero,if_false]
  apply Real.rpow_le_rpow_of_exponent_le mo
  apply add_le_add (le_refl _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show i.val+1+1 ≤ j.val+1 by omega)

theorem laterDepth_half (a : Sample) (i j : Fin a.tail.length) (h : i<j) :
    laterDepth a i ≤ laterDepth a j / 2 := by
  linarith only [laterDepth_stretch a i j h,(laterDepth_bounds a i).1]

#print axioms fitted_previous
#print axioms fitted_rank
#print axioms laterDepth_stretch
#print axioms laterDepth_half
end OPAC038.Torus.Iterated.Fitted.Outside

