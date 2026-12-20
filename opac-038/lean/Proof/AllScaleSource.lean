import AllScaleTop
import CoupledTrace

/-! The actual source indexed by the entire list of all-degree blocks
and the active frequencies of its column. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

open Tilt.ExactDegree Coupled

def active (n : ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun k => 0 < Tilt.Sweep.cycles f k

def sizes (n : ℕ) (t : List ℕ) := N n :: B n :: t

abbrev Labels (n : ℕ) (t : List ℕ) := Fin (sizes n t).length

def source (n : ℕ) (t row : List ℕ) (f : ℕ → ℕ) :
    FiniteSource (Labels n t) (↥(active n f)) where
  top := ⟨0,Nat.zero_lt_succ _⟩
  size := (sizes n t).get
  height := fun i => row[((sizes n t).take i.val).sum]?.getD 0
  depth := fun i => depth n (B n :: t).length i.val
  width := Fin.cons (α:=fun _ : Fin ((B n :: t).length+1) => ℝ) (topTau n f) (later n t)
  frequency := fun k => k.val
  multiplicity := fun k => Tilt.Sweep.cycles f k.val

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


theorem prev (n : ℕ) (t row : List ℕ) (f : ℕ → ℕ) (i : Fin (B n :: t).length) :
    (source n t row f).previous i.succ = (before n t i : ℝ) := by
  rw [FiniteSource.previous,← Nat.cast_sum]
  change ((∑ j ∈ Finset.univ.filter (fun j : Labels n t => j < i.succ),
    (sizes n t).get j : ℕ) : ℝ) = (before n t i:ℝ)
  rw [sum_before]
  simp only [sizes,Fin.val_succ,List.take_succ_cons,List.sum_cons,before]

theorem size_bound (h : Ready γ n) (p : Chain γ n (N n+B n) t)
    (row : List ℕ) (f : ℕ → ℕ) :
    ∑ j, ((source n t row f).size j:ℝ) ≤ √(M n) := by
  rw [← Nat.cast_sum]
  change ((∑ j, (sizes n t).get j : ℕ):ℝ) ≤ _
  rw [← List.sum_ofFn,List.ofFn_get,sizes,List.sum_cons,List.sum_cons,←Nat.add_assoc]
  exact upper_root h p

theorem later_width (n : ℕ) (t row : List ℕ) (f : ℕ → ℕ) (i : Fin (B n :: t).length) :
    (source n t row f).width i.succ = later n t i := by
  simp only [source,Fin.cons_succ]

theorem depth_order (hγ : 0 < γ) (h1 : γ < 1) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) (f : ℕ → ℕ) (i j : Labels n t), i < j →
        (source n t row f).depth i ≤ (source n t row f).depth j / 2 := by
  filter_upwards [ready hγ h1,depth_gap hγ h1 2 0] with n h a
  intro t p row f i j lt
  change depth n (t.length+1) i.val ≤ depth n (t.length+1) j.val / 2
  have e : i.val < j.val := lt
  by_cases iz : i.val = 0
  · rw [iz,show depth n (t.length+1) 0 = 0 by simp [depth]]
    exact div_nonneg (depth_pos h (by omega)).le (by norm_num)
  have w := a t p i.val j.val (by omega) e
  rw [pow_zero,mul_one] at w
  linarith only [w]

#print axioms prev
#print axioms depth_order
end OPAC038.AllScale
