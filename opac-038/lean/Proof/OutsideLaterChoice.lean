import OutsideGroup
import OutsideCounts
import OutsideLater
import OutsideFixed

/-! The actual powers of later angular scales, including all partially
and entirely deleted blocks. A factor is divided only by the volume
of the coordinates that remain. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {L s v : ℝ} {S : Set (Coord a (first a))}

theorem kept_eq (J : Deleted a) (i : Fin a.tail.length) :
    laterDim a i - removed (a:=a) J i.succ + removed (a:=a) J i.succ = laterDim a i :=
  Nat.sub_add_cancel ((removed_le (a:=a) J i.succ).trans_eq (suffix_size a i).symm)

def laterChoice (a : Sample) (L s v : ℝ) (J : Deleted a)
    (i : Fin a.tail.length) : T (laterDim a i) → ℝ :=
  if removed (a:=a) J i.succ = 0 then
    fun x => fixedLater a L i.succ s x / s^(laterDim a i)
  else
    fun x => laterWeight (splitLater (a:=a) J i (kept_eq (a:=a) J i)) s L v x /
      s^(laterDim a i - removed (a:=a) J i.succ)

theorem laterChoice_certified (J : Deleted a) (i : Fin a.tail.length)
    (big : 10^6 ≤ L) (inner : sectionBox (dim a (first a)) (L/32) ⊆ S)
    (outer : S ⊆ sectionBox (dim a (first a)) L)
    (hs : 0 < s) (hw : s*L ≤ 1/2000) (lo : 0 ≤ v) (hi : v ≤ 1/2304) :
    Certified a S L J i.succ (laterChoice a L s v J i) := by
  have key : a.fittedPlan.ks.get i.succ = laterDim a i := (suffix_size a i).symm
  unfold laterChoice
  split
  · rename_i hz
    obtain ⟨nn,fin,eq⟩ := fixedLater_bound big inner outer i.succ (Fin.succ_ne_zero _) hs hw
    refine ⟨fun x => div_nonneg (nn x) (by positivity),fin.div_const _,?_⟩
    change (∫ y, fixedLater a L i.succ s y / s^(dim a i.succ)) ≤ _
    rw [integral_div,eq,mul_div_cancel_left₀ _ (by positivity),fee,hz,Nat.cast_zero,mul_zero,
      mul_zero,exp_zero,one_mul]
    exact (unchanged_control big inner outer i.succ).2
  · rename_i hn
    have hk : laterDim a i ∈ a.fittedPlan.ks := key ▸ List.get_mem _ _
    have eq := kept_eq (a:=a) J i
    let e := splitLater (a:=a) J i eq
    obtain ⟨_,fin,h⟩ := laterWeight_bound (a:=a) e hk eq (Nat.one_le_iff_ne_zero.mpr hn)
      big lo hi hs hw
    refine ⟨fun x => div_nonneg (laterWeight_nonneg e _ _ _ x) (by positivity),fin.div_const _,?_⟩
    change (∫ x, laterWeight e s L v x / s^(laterDim a i - removed (a:=a) J i.succ)) ≤ _
    rw [integral_div,fee,key,div_le_iff₀ (by positivity),mul_comm _ (s^_)]
    have b : Baseline a S L i.succ (boxMass (laterDim a i) L) :=
      Or.inl (by rw [key])
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (baseline_le big inner outer b) (exp_pos _).le) (by positivity))

/-- The indicator functions in the angular majorants are automatically
one on the appropriate cell. No ordering assumption on deleted labels. -/
theorem later_on_cell (D : Angles a) (z : Space a) (s : Fin a.tail.length → ℝ)
    (J : Deleted a) (i : Fin a.tail.length) (v : ℝ)
    (hz : z ∈ cell D (fun b => s (byBlock a b).1 * L) J)
    (hw : s i * L ≤ 1/2000) :
    let e := splitLater (a:=a) J i (kept_eq (a:=a) J i)
    let y : T (laterDim a i) := fun j => z.2 ((byBlock a).symm ⟨i,j⟩)
    laterWeight e (s i) L v y =
      ordinary (laterDim a i) (laterDim a i - removed (a:=a) J i.succ) (removed (a:=a) J i.succ) L v (fun r => Clipped.rel (y (e.symm (.inl r))) / s i) := by
  intro e y
  apply laterWeight_of_mem e hw
  intro u
  have h := splitLater_kept D _ z hz i (kept_eq (a:=a) J i) u
  simp only [Equiv.apply_symm_apply] at h
  exact h
#print axioms laterChoice_certified
#print axioms later_on_cell

end OPAC038.Torus.Iterated.Fitted.Outside

