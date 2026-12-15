import CompactPowers

/-!
# Splitting the trace direction

The sum, rather than the mean, is the scalar coordinate. Its complement
consists of the last d centered entries. Two translations on product
measure spaces give the exact volume formula, including rank one.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset
namespace OPAC038.Compact.Slice

abbrev E (d : ℕ) := Fin (d+1) → ℝ

variable {d : ℕ}

/-- Record the trace and d free coordinates of the traceless part. -/
def send (x : E d) : E d :=
  Fin.cons (∑ i, x i) (fun j : Fin d => x j.succ - (∑ i, x i) / ((d:ℝ)+1))

/-- Fill in the missing traceless coordinate and add the mean. -/
def restore (y : E d) : E d :=
  Fin.cons (y 0 / ((d:ℝ)+1) - ∑ j : Fin d, y j.succ)
    (fun j : Fin d => y j.succ + y 0 / ((d:ℝ)+1))

@[simp] theorem send_zero (x : E d) : send x 0 = ∑ i, x i := by simp [send]

@[simp] theorem send_succ (x : E d) (i : Fin d) :
    send x i.succ = x i.succ - (∑ j, x j) / ((d:ℝ)+1) := by simp [send]

@[simp] theorem restore_zero (y : E d) :
    restore y 0 = y 0 / ((d:ℝ)+1) - ∑ j : Fin d, y j.succ := by simp [restore]

@[simp] theorem restore_succ (y : E d) (i : Fin d) :
    restore y i.succ = y i.succ + y 0 / ((d:ℝ)+1) := by simp [restore]

@[simp] theorem sum_restore (y : E d) : (∑ i, restore y i) = y 0 := by
  rw [Fin.sum_univ_succ]
  simp only [restore_zero, restore_succ, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

@[simp] theorem send_restore (y : E d) : send (restore y) = y := by
  funext i
  cases i using Fin.cases with
  | zero => rw [send_zero, sum_restore]
  | succ j => rw [send_succ, sum_restore, restore_succ, add_sub_cancel_right]

@[simp] theorem restore_send (x : E d) : restore (send x) = x := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [restore_zero, send_zero, send_succ, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_succ]
    field_simp
    ring
  | succ j => rw [restore_succ, send_zero, send_succ, sub_add_cancel]

@[fun_prop] theorem send_continuous (d : ℕ) : Continuous (send (d:=d)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [send_zero]; fun_prop
  | succ j => simp only [send_succ]; fun_prop

@[fun_prop] theorem restore_continuous (d : ℕ) : Continuous (restore (d:=d)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [restore_zero]; fun_prop
  | succ j => simp only [restore_succ]; fun_prop

def equiv (d : ℕ) : E d ≃ᵐ E d where
  toFun := send
  invFun := restore
  left_inv := restore_send
  right_inv := send_restore
  measurable_toFun := (send_continuous d).measurable
  measurable_invFun := (restore_continuous d).measurable

def restorePair (z : ℝ × (Fin d → ℝ)) : E d :=
  restore (Fin.cons z.1 z.2)

@[simp] theorem restorePair_zero (z : ℝ × (Fin d → ℝ)) :
    restorePair z 0 = z.1 / ((d:ℝ)+1) - ∑ j, z.2 j := by simp [restorePair]

@[simp] theorem restorePair_succ (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    restorePair z i.succ = z.2 i + z.1 / ((d:ℝ)+1) := by simp [restorePair]

@[simp] theorem sum_restorePair (z : ℝ × (Fin d → ℝ)) :
    (∑ i, restorePair z i) = z.1 := by simp [restorePair]

private def unpack (d : ℕ) : E d ≃ᵐ (ℝ × (Fin d → ℝ)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0

private theorem unpack_preserving (d : ℕ) : MeasurePreserving (unpack d) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0

private theorem unpack_apply (x : E d) :
    unpack d x = (x 0, fun i : Fin d => x i.succ) := by
  simp [unpack,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.zero_succAbove]
  rfl

private theorem unpack_symm (z : ℝ × (Fin d → ℝ)) :
    (unpack d).symm z = Fin.cons z.1 z.2 := by
  apply (unpack d).injective
  rw [MeasurableEquiv.apply_symm_apply,unpack_apply]
  simp

private def addTrace (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  ((∑ i, z.2 i) + z.1, z.2)

private def removeMean (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1, (fun _ : Fin d => -(z.1 / ((d:ℝ)+1))) + z.2)

private theorem addTrace_preserving (d : ℕ) :
    MeasurePreserving (addTrace (d:=d)) := by
  have h : MeasurePreserving (fun z : (Fin d → ℝ) × ℝ => (z.1, (∑ i, z.1 i) + z.2))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id (volume : Measure (Fin d → ℝ))).skew_product
      (g:=fun y t => (∑ i, y i) + t) ?_ ?_
    · unfold Function.uncurry
      exact Continuous.measurable (by fun_prop)
    · exact ae_of_all _ fun _ => map_add_left_eq_self volume _
  rw [volume_eq_prod]
  exact measurePreserving_swap.comp (h.comp measurePreserving_swap)

private theorem removeMean_preserving (d : ℕ) :
    MeasurePreserving (removeMean (d:=d)) := by
  rw [volume_eq_prod]
  refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g:=fun t x => (fun _ : Fin d => -(t / ((d:ℝ)+1))) + x) ?_ ?_
  · unfold Function.uncurry
    exact Continuous.measurable (by fun_prop)
  · exact ae_of_all _ fun _ => map_add_left_eq_self volume _

theorem send_preserving (d : ℕ) : MeasurePreserving (send (d:=d)) := by
  have e : send (d:=d) = (unpack d).symm ∘ removeMean ∘ addTrace ∘ (unpack d) := by
    funext x
    apply (unpack d).injective
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, unpack_apply,
      send_zero, send_succ, removeMean, addTrace, Fin.sum_univ_succ]
    refine Prod.ext (add_comm _ _) ?_
    funext i
    simp only [Pi.add_apply]
    ring
  rw [e]
  exact (MeasurePreserving.symm (unpack d) (unpack_preserving d)).comp ((removeMean_preserving d).comp
    ((addTrace_preserving d).comp (unpack_preserving d)))

theorem restore_preserving (d : ℕ) : MeasurePreserving (restore (d:=d)) :=
  MeasurePreserving.symm (equiv d) (send_preserving d)

theorem restorePair_preserving (d : ℕ) : MeasurePreserving (restorePair (d:=d)) := by
  have e : restorePair (d:=d) = restore ∘ (unpack d).symm := by
    funext z
    rw [Function.comp_apply,unpack_symm]
    rfl
  rw [e]
  exact (restore_preserving d).comp (unpack_preserving d).symm

/-- Lebesgue coordinates for integration on the trace slices. -/
def pairEquiv (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃ᵐ E d where
  toFun := restorePair
  invFun := (unpack d) ∘ send
  left_inv z := by
    simp only [Function.comp_apply, restorePair, send_restore, unpack_apply]
    simp
  right_inv x := by
    simp only [Function.comp_apply, restorePair, ← unpack_symm,
      MeasurableEquiv.symm_apply_apply, restore_send]
  measurable_toFun := (restorePair_preserving d).measurable
  measurable_invFun := (unpack_preserving d).measurable.comp (send_preserving d).measurable

@[simp] theorem pairEquiv_apply (z : ℝ × (Fin d → ℝ)) :
    pairEquiv d z = restorePair z := rfl

@[simp] theorem pairEquiv_symm_apply (x : E d) :
    (pairEquiv d).symm x = (∑ i, x i, fun i : Fin d =>
      x i.succ - (∑ j, x j) / ((d:ℝ)+1)) := by
  change unpack d (send x) = _
  simp only [unpack_apply,send_zero,send_succ]

theorem pairEquiv_preserving (d : ℕ) : MeasurePreserving (pairEquiv d) :=
  restorePair_preserving d

/-- Fubini in trace coordinates. There is no extra Jacobian factor. -/
theorem pair_integral {F : E d → ℝ} (h : Integrable F) :
    (∫ x, F x) = ∫ s : ℝ, ∫ y : Fin d → ℝ, F (restorePair (s,y)) := by
  have hi : Integrable (F ∘ pairEquiv d) (volume.prod volume) :=
    ((pairEquiv_preserving d).integrable_comp_emb (pairEquiv d).measurableEmbedding).mpr h
  rw [← (pairEquiv_preserving d).integral_comp' F]
  exact integral_prod _ hi

theorem pair_integral_swap {F : E d → ℝ} (h : Integrable F) :
    (∫ x, F x) = ∫ y : Fin d → ℝ, ∫ s : ℝ, F (restorePair (s,y)) := by
  have hi : Integrable (F ∘ pairEquiv d) (volume.prod volume) :=
    ((pairEquiv_preserving d).integrable_comp_emb (pairEquiv d).measurableEmbedding).mpr h
  rw [← (pairEquiv_preserving d).integral_comp' F]
  exact integral_prod_symm _ hi

theorem pair_lintegral {F : E d → ENNReal} (h : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, F (restorePair (s,y)) := by
  rw [MeasurePreserving.lintegral_map_equiv F (pairEquiv d) (pairEquiv_preserving d)]
  exact lintegral_prod _ (h.comp (pairEquiv_preserving d).measurable).aemeasurable

end OPAC038.Compact.Slice
