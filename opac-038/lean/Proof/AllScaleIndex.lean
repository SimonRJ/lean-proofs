import AllScaleRows

/-! Checked enumeration of the exact successive blocks starting with
the odd increment. Their relative errors tend to zero uniformly. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}


def before (n : ℕ) (t : List ℕ) (i : Fin (B n :: t).length) :=
  N n + ((B n :: t).take i.val).sum

def dim (n : ℕ) (t : List ℕ) (i : Fin (B n :: t).length) :=
  (B n :: t).get i

theorem entries (h : Ready γ n) (g : Chain γ n R t) (wide : N n ≤ R)
    (i : Fin t.length) :
    Allowed γ n (R+(t.take i.val).sum) (t.get i) ∧
    |(t.get i:ℝ) - v n*(R+(t.take i.val).sum:ℕ)| ≤ 1 := by
  induction g with
  | stop r u => exact Fin.elim0 i
  | more r t pre g ih =>
    rcases i with ⟨_|i,e⟩
    · simp only [List.get_eq_getElem,List.getElem_cons_zero,List.take_zero,List.sum_nil,
        add_zero]
      refine ⟨following h wide pre,?_⟩
      have a := Nat.le_ceil (v n*r)
      have p := h.step_pos
      have b := Nat.ceil_lt_add_one (by positivity : 0 ≤ v n*r)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have v := ih (by omega) ⟨i,by simpa using e⟩
      simp only [List.get_eq_getElem,List.getElem_cons_succ,List.take_succ_cons,List.sum_cons,
        ← Nat.add_assoc] at *
      exact v

theorem valid (h : Ready γ n) (p : Chain γ n (N n+B n) t) (i : Fin (B n :: t).length) :
    Allowed γ n (before n t i) (dim n t i) ∧
    |(dim n t i:ℝ)-v n * before n t i| ≤ 1 := by
  rcases i with ⟨_|i,e⟩
  · simp only [before,dim,List.get_eq_getElem,List.getElem_cons_zero,List.take_zero,List.sum_nil,
      add_zero]
    obtain ⟨_,a,b⟩ := B_bounds h
    exact ⟨initial_step h,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · have w := entries h p (Nat.le_add_right _ _) ⟨i,by simpa using e⟩
    simp only [before,dim,List.get_eq_getElem,List.getElem_cons_succ,List.take_succ_cons,
      List.sum_cons,← Nat.add_assoc] at *
    exact w

theorem tall_initial (h : Ready γ n) : U n * Tn n ≤ (N n:ℝ) := by
  have e : 1 ≤ Tn n := by linarith only [h.depth]
  have g : 2*Tn n^7 ≤ Tn n^10 := by
    rw [show 10=7+3 by rfl,pow_add,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((by linarith only [h.depth] : 2 ≤ Tn n).trans (le_self_pow₀ e (by decide))) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*Tn n^5)
  have f := mul_le_mul_of_nonneg_right h.small_log (by positivity : 0 ≤ Tn n^6)
  have a := g.trans (h.root_bound.trans h.N_room)
  linarith only [a,f]

theorem small_error (h : Ready γ n) (p : Chain γ n (N n+B n) t) (i : Fin (B n :: t).length) :
    |(dim n t i:ℝ)/(before n t i:ℝ)/v n - 1| ≤ 1/Tn n := by
  obtain ⟨u,vv⟩ := valid h p i
  have z := h.depth_pos
  have q := h.step_pos
  have w : 0 < (before n t i:ℝ) := by exact_mod_cast u.R_pos
  have a : U n * Tn n ≤ (before n t i:ℝ) :=
    (tall_initial h).trans (by exact_mod_cast u.wide)
  have b : Tn n ≤ v n * (before n t i:ℝ) := by
    have g := mul_le_mul_of_nonneg_left a q.le
    rw [←mul_assoc,h.scale,one_mul] at g
    exact g
  rw [div_div,mul_comm (before n t i:ℝ),div_sub_one (by positivity),abs_div,
    abs_of_pos (by positivity : 0 < v n * before n t i)]
  exact div_le_div₀ (by norm_num) vv z b

#print axioms valid
#print axioms small_error
end OPAC038.AllScale
