import AllMomentArcWeighted
import AllMomentArcTail

/-! Low-frequency logarithmic floor, uniformly over every phase. For
m tending to infinity the coefficient tends to one. -/
noncomputable section
open Finset Real MeasureTheory
namespace OPAC038.Tilt.AllMoment
open Arc Chord Comparison
variable {m L N H K j : ℕ} {R q : ℝ} {f : ℕ → ℕ}

theorem block (z : C) (hL : 0 < L) (hm : 100 ≤ m) (hj : m ≤ j) (hjN : j ≤ N)
    (near : m*j ≤ L) (cost : 16*(m:ℝ)^2*R ≤ (j:ℝ))
    (tests : ∀ v, |test L (angular N m v) f| ≤ variance (angular N m v) + R) :
    (1-27/(m:ℝ)) * (∑ i ∈ range j, Kernel.dist2 z (i+1)) ≤
      ∑ i ∈ range j, Kernel.dist2 z (i+1) * loadAt L f i := by
  have mp : 0 < m := by omega
  let v : ArcIndex N := (⟨j-1,by omega⟩, code (mesh (N^2)) z)
  let w := rep (mesh (N^2)) v.2
  have eq : code (mesh (N^2)) z = code (mesh (N^2)) w := (rep_code _ _).symm
  have p := (abs_le.mp (tests v)).1
  rw [angular_expand,angular_variance,show part v.1=j by unfold part v; simp;omega,
    neg_add_rev,add_comm,← sub_eq_add_neg] at p
  have a := scaled w hm hj cost (weighted w hL mp near p)
  have c : ∑ i ∈ range j, clipped m w i * signal L f i ≤
      ∑ i ∈ range j, energy z (i+1)*loadAt L f i := by
    apply sum_le_sum
    intro i hi
    by_cases b : i=0
    · simp [clipped,b,loadAt]
    rw [loadAt,if_neg b]
    exact mul_le_mul_of_nonneg_right
      (clip_near z w mp (hj.trans hjN) eq ((mem_range.mp hi).trans_le hjN))
      (by unfold signal number; positivity)
  have d : (1-27/(m:ℝ))*Arc.total z j ≤ ∑ i ∈ range j, energy z (i+1)*loadAt L f i := by
    have l : 0 ≤ 1-27/(m:ℝ) := by simpa using complement (show 27 ≤ m by omega) mp
    refine (mul_le_mul_of_nonneg_left (total_move z w mp hj hjN eq) l).trans
      (le_trans ?_ (a.trans c))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (total_pos w (by omega : 0 < j)).le
    rw [show 19/(m:ℝ) = 27/(m:ℝ)-8/(m:ℝ) by ring]
    linarith only [show 0 ≤ 27/(m:ℝ)*(8/(m:ℝ)) by positivity]
  simp_rw [energy_chord z,mul_right_comm (energy z _) (‖z.val-1‖^2) (loadAt _ _ _)]
  rw [← Finset.sum_mul,← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (sq_nonneg _)

theorem trimmed_floor (z : C) (hL : 0 < L) (hm : 100 ≤ m) (hH : m ≤ H) (le : H ≤ K)
    (hn : K ≤ N) (near : m*K ≤ L) (pos : 0 ≤ q) (lt : q < 1)
    (cost : 16*(m:ℝ)^2*R ≤ (H:ℝ))
    (tests : ∀ v, |test L (angular N m v) f| ≤ variance (angular N m v) + R) :
    (1-27/(m:ℝ)) * (Kernel.poly z q K - Kernel.poly z q H) * L ≤ chargeSum z q f K := by
  let a := fun i => if i < H then 0 else (1-27/(m:ℝ)) * Kernel.dist2 z (i+1)
  let b := fun i => Kernel.dist2 z (i+1) * loadAt L f i
  have hb (i : ℕ) : 0 ≤ b i := by
    apply mul_nonneg (Kernel.nonneg _ _)
    unfold loadAt signal number
    split <;> positivity
  have step (i : ℕ) : harmonic q (i+1) ≤ harmonic q i := by
    unfold harmonic
    refine (div_le_div_of_nonneg_right (pow_le_pow_of_le_one pos lt.le
      (show i+1 ≤ i+1+1 by omega)) (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith
  have cmp : ∀ j ≤ K, ∑ i ∈ range j, a i ≤ ∑ i ∈ range j,b i := by
    intro j hj
    by_cases sm : j < H
    · rw [Finset.sum_eq_zero (f:=a) (by
        intro i hi;exact if_pos ((mem_range.mp hi).trans sm))]
      exact sum_nonneg fun i _ => hb i
    have s := block z hL hm (by omega : m ≤ j) (by omega : j ≤ N)
      ((Nat.mul_le_mul_left m hj).trans near) (cost.trans (by exact_mod_cast (show H ≤ j by omega))) tests
    apply le_trans _ s
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    unfold a
    split
    · exact mul_nonneg (by simpa using complement (show 27 ≤ m by omega) (by omega)) (Kernel.nonneg _ _)
    · exact le_rfl
  have cmp' := Comparison.abel a b (harmonic q) (fun i => by unfold harmonic;positivity) step cmp
  have v : ∑ i ∈ range K, harmonic q i * a i =
      (1-27/(m:ℝ))*(Kernel.poly z q K - Kernel.poly z q H) := by
    rw [← sum_range_add_sum_Ico _ le,Kernel.poly,← sum_range_add_sum_Ico
      (fun i => q^(i+1)/((i:ℝ)+1)*Kernel.dist2 z (i+1)) le, Kernel.poly,
      add_sub_cancel_left,sum_eq_zero (s:=range H) (by
        intro i hi; simp only [a,if_pos (mem_range.mp hi),mul_zero]),zero_add,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show a i = (1-27/(m:ℝ))*Kernel.dist2 z (i+1) from if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    unfold harmonic
    ring
  rw [v] at cmp'
  rw [mul_comm _ (L:ℝ)]
  refine (mul_le_mul_of_nonneg_left cmp' (Nat.cast_nonneg (α:=ℝ) L)).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => (Comparison.convert (q:=q) (f:=f) hL z i).le


theorem sharp (z : C) (hL : 0 < L) (hm : 100 ≤ m) (hH : m ≤ H) (le : H ≤ K)
    (hn : K ≤ N) (near : m*K ≤ L) (pos : 0 ≤ q) (lt : q < 1)
    (cut : 2*(m:ℝ) ≤ (K:ℝ)*(1-q)) (far : (1+16*(H:ℝ)^2)^m ≤ q/(1-q)^2)
    (cost : 16*(m:ℝ)^2*R ≤ (H:ℝ))
    (tests : ∀ v, |test L (angular N m v) f| ≤ variance (angular N m v) + R) :
    (1-50/(m:ℝ))*Kernel.gain z q * L ≤ chargeSum z q f K := by
  have mp : 0 < m := by omega
  have a := tail_bound z mp pos lt cut
  have b := discard_bound z mp pos lt (by omega : 0 < H) far
  have c : (1-18/(m:ℝ))*Kernel.gain z q ≤ Kernel.poly z q K - Kernel.poly z q H := by
    rw [show (1-18/(m:ℝ))*Kernel.gain z q =
        (1-16/(m:ℝ))*Kernel.gain z q - (2/(m:ℝ))*Kernel.gain z q by ring]
    exact sub_le_sub a b
  have l : 0 ≤ 1-27/(m:ℝ) := by simpa using complement (show 27 ≤ m by omega) mp
  refine le_trans ?_ (trimmed_floor z hL hm hH le hn near pos lt cost tests)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c l)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gain_nonneg z pos)
  rw [show 50/(m:ℝ) = 27/(m:ℝ)+18/(m:ℝ)+5/(m:ℝ) by ring]
  linarith only [show 0 ≤ 27/(m:ℝ)*(18/(m:ℝ)) by positivity,
    show 0 ≤ 5/(m:ℝ) by positivity]

#print axioms block
#print axioms trimmed_floor
#print axioms sharp
end OPAC038.Tilt.AllMoment
