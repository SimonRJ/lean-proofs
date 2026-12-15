import AllScaleHeight
import AllScaleChain

/-! Strictly decreasing integer heights for the specified counts. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}


theorem stretch (h : Ready γ n) (p : 1 ≤ l) (room : 6*((L:ℝ)+1) ≤ slack γ*Tn n) :
    2*depth n L l ≤ slack γ * depth n L (l+1) := by
  have pm := h.mass
  have sp := slack_pos h
  have a : (2:ℝ) ≤ slack γ * (M n)^(1/(3*((L:ℝ)+1))) := by
    rw [Real.rpow_def_of_pos pm,← mul_div_assoc,mul_one]
    have q : 2 ≤ slack γ * (Tn n/(3*((L:ℝ)+1))) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [room]
    unfold Tn at q
    exact q.trans (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (log (M n)/(3*((L:ℝ)+1)))]) sp.le)
  simp only [depth,if_neg (by omega : l ≠ 0),Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  rw [add_div,← add_assoc,Real.rpow_add pm _ (1/(3*((L:ℝ)+1))),mul_comm (2:ℝ),
    mul_left_comm (slack γ)]
  exact mul_le_mul_of_nonneg_left a (by positivity)

theorem height_drop {w : ℕ} (h : Ready γ n) (u : Allowed γ n R b) (g : Allowed γ n (R+b) w)
    (p : 1 ≤ l) (le : l+1 ≤ L) (room : 6*((L:ℝ)+1) ≤ slack γ*Tn n) :
    H n L (l+1) (R+b) w < H n L l R b := by
  have q := u.R_pos
  have y := depth_pos (L:=L) h p
  have sp := slack_pos h
  have v := mul_le_mul (stretch h p room) (show (R:ℝ) ≤ (↑(R+b):ℝ) by
    exact_mod_cast Nat.le_add_right _ _) (by positivity)
    (mul_pos sp (depth_pos h (by omega))).le
  have a := ideal_large h g (by omega : 1 ≤ l+1) le
  have w' := mul_le_mul_of_nonneg_left v (show 0 ≤ ideal n L (l+1) (R+b) w by linarith)
  have z : 2*ideal n L (l+1) (R+b) w ≤ ideal n L l R b := by
    apply le_of_mul_le_mul_right _ (mul_pos y (by positivity : 0 < (R:ℝ)))
    linarith only [w',mul_le_mul_of_nonneg_left
      (height_bounds h g (by omega : 1 ≤ l+1) L).2 sp.le,(height_bounds h u p L).1]
  have j := (abs_le.mp (rounded h g (by omega) le).2).2
  have k := (abs_le.mp (rounded h u p (by omega : l ≤ L)).2).1
  exact_mod_cast (show (H n L (l+1) (R+b) w:ℝ) < H n L l R b by
    linarith only [j,k,z,a])

theorem initial_step (h : Ready γ n) : Allowed γ n (N n) (B n) := by
  obtain ⟨d,e,_⟩ := B_bounds h
  exact ⟨le_rfl,h.start,by omega,by linarith only [e,enough h (R:=N n) le_rfl]⟩

theorem following (h : Ready γ n) (g : N n ≤ R) (a : (R:ℝ) < goal γ n) :
    Allowed γ n R ⌈v n*R⌉₊ := by
  have e := enough h g
  have p : 0 < v n*R := by linarith
  exact ⟨g,a,Nat.ceil_pos.mpr p,by linarith only [e,Nat.ceil_lt_add_one p.le]⟩

theorem ladder (h : Ready γ n) (room : 6*((L:ℝ)+1) ≤ slack γ*Tn n)
    (st : Allowed γ n R b) (lo : 1 ≤ l) (top : l+t.length ≤ L)
    (g : Chain γ n (R+b) t) :
    (expand (blocks n L (l+1) (R+b) t)).Pairwise (· ≥ ·) ∧
    ∀ i ∈ expand (blocks n L (l+1) (R+b) t), 1 < i ∧ i < H n L l R b := by
  induction t generalizing R b l with
  | nil => simp [blocks,expand]
  | cons c t ih =>
    cases g with
    | more _ _ before next =>
      rw [List.length_cons] at top
      have new := following h (by have := st.wide;omega : N n ≤ R+b) before
      obtain ⟨a,d⟩ := ih new (by omega : 1 ≤ l+1) (by omega) next
      have z := height_drop h st new lo (by omega : l+1 ≤ L) room
      have e := (rounded h new (by omega : 1 ≤ l+1) (by omega : l+1 ≤ L)).1
      rw [blocks,expand]
      refine ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),a,?_⟩,?_⟩
      · intro i hi j hj
        rw [(List.mem_replicate.mp hi).2]
        exact (d j hj).2.le
      · intro i hi
        rcases List.mem_append.mp hi with w|w
        · rw [(List.mem_replicate.mp w).2];exact ⟨e,z⟩
        · exact ⟨(d i w).1,(d i w).2.trans z⟩


#print axioms height_drop
#print axioms ladder
end OPAC038.AllScale
