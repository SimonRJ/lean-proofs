import QuantHeight

/-!
# Recovering all later saddle heights from the physical row

The first block after the top is adjusted by an integer below N.
After it, the list of heights is precisely the rounded ladder with
the earlier counts as its input.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw

private theorem tail_valid_step {M A : ℕ} {t : List ℕ}
    (h : Tail M A t) (hs : 0 < step M ∧ step M ≤ 1/400) (ha : 400 ≤ A)
    (i : Fin t.length) : Saddle.ValidStep M (A+(t.take i.val).sum) (t.get i) := by
  induction h with
  | stop => exact Fin.elim0 i
  | more p t prev _ ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [List.get_cons_zero, Fin.val_zero, List.take_zero,List.sum_nil,Nat.add_zero]
      exact Saddle.following hs.1 hs.2 ha prev
    | succ j =>
      simpa only [Fin.val_succ,List.get_cons_succ,List.take_succ_cons,
        List.sum_cons,Nat.add_assoc] using ih (by omega) j

theorem fitted_valid_step (a : Sample) (i : Fin a.tail.length) :
    Saddle.ValidStep a.M (laterBefore a i) (laterDim a i) := by
  have hs := step_small (Saddle.initial a.h) a.S.toSampling
  have st := Saddle.initial_step a.h a.S.toSampling
  have wide : 400 ≤ 2^firstIndex a.M + second a.M := st.wide.trans (Nat.le_add_right _ _)
  have z : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  rw [Spin.suffix_size,laterBefore]
  revert i
  rw [z]
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [List.get_cons_zero,Fin.val_zero,List.take_zero,List.sum_nil,Nat.add_zero]
    exact st
  | succ j =>
    simpa only [Fin.val_succ,List.get_cons_succ,List.take_succ_cons,List.sum_cons,
      Nat.add_assoc,Saddle.startBlock] using tail_valid_step a.g.follows hs wide j

private theorem read_ladder (M L : ℕ) (t : List ℕ) (l p : ℕ) (i : Fin t.length)
    (hi : 0 < t.get i) :
    (expand (Saddle.heights M L l p t) ++ [1])[(t.take i.val).sum]? =
      some (Saddle.height M L (l+i.val) (p+(t.take i.val).sum) (t.get i)) := by
  induction t generalizing l p with
  | nil => exact Fin.elim0 i
  | cons b t ih =>
    rw [Saddle.heights,expand,List.append_assoc]
    cases i using Fin.cases with
    | zero =>
      simp only [List.get_cons_zero,Fin.val_zero,List.take_zero,List.sum_nil,Nat.add_zero] at hi ⊢
      rw [List.getElem?_append_left (by simpa only [List.length_replicate] using hi),
        List.getElem?_replicate,if_pos hi]
    | succ j =>
      simp only [Fin.val_succ,List.get_cons_succ,List.take_succ_cons,List.sum_cons] at hi ⊢
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate,Nat.add_sub_cancel_left,← Nat.add_assoc p,
        show l+(j.val+1) = l+1+j.val by omega]
      exact ih (l+1) (p+b) j hi

theorem fitted_adjustment (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) :
    let H := Saddle.height a.M a.tail.length (i.val+1) (laterBefore a i) (laterDim a i)
    H ≤ (fittedSource a f).height i.succ ∧
      (fittedSource a f).height i.succ ≤ H + N a := by
  have z : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  have eq : (fittedSource a f).height i.succ =
      a.row[Saddle.startBlock a.M + (a.tail.take i.val).sum]?.getD 0 := rfl
  dsimp only
  rw [eq,Spin.suffix_size,laterBefore]
  clear eq
  have hp : 0 < a.tail.get i := by rw [← Spin.suffix_size]; exact (laterRank a i).2.1
  revert i
  rw [z]
  intro i hp
  let A := Saddle.startBlock a.M
  let b := second a.M
  let ys := expand (Saddle.heights a.M (a.L.length+1) 2 (A+b) a.L)
  have row : a.row = List.replicate A a.x ++ (List.replicate b a.y ++ (ys ++ [1])) := by
    change ((List.replicate A a.x ++ (List.replicate b a.y ++ ys)) ++ [1]) = _
    rw [List.append_assoc,List.append_assoc]
  rw [row,List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_add_right _ _),
    List.length_replicate,Nat.add_sub_cancel_left]
  cases i using Fin.cases with
  | zero =>
    simp only [List.get_cons_zero,Fin.val_zero,List.take_zero,List.sum_nil,Nat.add_zero,
      List.length_cons] at hp ⊢
    rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hp),
      List.getElem?_replicate,if_pos hp]
    exact ⟨a.fit.adjustment.1,a.fit.adjustment.2.le⟩
  | succ j =>
    simp only [Fin.val_succ,List.get_cons_succ,List.take_succ_cons,List.sum_cons,
      List.length_cons] at hp ⊢
    rw [List.getElem?_append_right (by rw [List.length_replicate];exact Nat.le_add_right _ _),
      List.length_replicate,Nat.add_sub_cancel_left]
    have g := read_ladder a.M (a.L.length+1) a.L 2 (A+b) j hp
    change (ys ++ [1])[(a.L.take j.val).sum]? = _ at g
    rw [g,show 2+j.val = j.val+1+1 by omega,Nat.add_assoc A]
    exact ⟨le_rfl,Nat.le_add_right _ _⟩

theorem fitted_height_later (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) :
    |((fittedSource a f).height i.succ:ℝ) -
      Saddle.rawHeight a.M a.tail.length (i.val+1) (laterBefore a i) (laterDim a i)| ≤
      1 + (N a:ℝ) := by
  let H := Saddle.height a.M a.tail.length (i.val+1) (laterBefore a i) (laterDim a i)
  have h := (Saddle.rounded (fitted_valid_step a i) (by omega : 1 ≤ i.val+1) i.isLt).2
  obtain ⟨lo,hi⟩ := fitted_adjustment a f i
  have l : (H:ℝ) ≤ (fittedSource a f).height i.succ := by exact_mod_cast lo
  have u : ((fittedSource a f).height i.succ:ℝ) ≤ H + (N a:ℝ) := by exact_mod_cast hi
  unfold H at l u
  rw [abs_le] at h ⊢
  constructor <;> linarith only [l,u,h.1,h.2,Nat.cast_nonneg (α:=ℝ) (N a)]

#print axioms fitted_valid_step
#print axioms fitted_adjustment
#print axioms fitted_height_later
end OPAC038.Torus.Iterated.Fitted.Outside

