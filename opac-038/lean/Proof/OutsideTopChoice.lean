import OutsideGroup
import OutsideCounts
import OutsideWide
import OutsideTop
import OutsideFixed

/-!
# A top-block weight for each deletion set

When a retained slice is used, divide by its angular Jacobian before
taking the independent product. The wide case has no retained slice.
A proper nonempty deletion missing the narrow count test cannot occur.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.Volume Stage.ClippedProduct Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {t L u : ℝ}

def topChoice (D : Angles a) (L t u : ℝ) (J : Deleted a) : T (topDim a+1) → ℝ :=
  let m := removed (a:=a) J (first a)
  let d := top a - m - 1
  if m = 0 then fun x => fixedTop D L t x / topScale t (topDim a)
  else if m = top a then wideAngular (topDim a+1) L u
  else if h : d+1+m = top a ∧ 9*top a ≤ 10*(d+1) then
    fun x => topAngular D (splitTop (a:=a) J h.1) t L u x / topScale t d
  else 0

theorem top_scaled (D : Angles a) (J : Deleted a) (big : 10^6 ≤ L)
    (ht : 0 < t) (db : D.b = t * L)
    {s Z : ℝ} (hs : 0 < s) (hz : Baseline a (traceRegion D t) L (first a) Z)
    {H : T (topDim a+1) → ℝ} (hn : ∀ x, 0 ≤ H x) (hI : Integrable H)
    (b : (∫ x, H x) ≤ s * (exp (4 * fee a J (first a)) * Z)) :
    Certified a (traceRegion D t) L J (first a) (fun x => H x / s) := by
  obtain ⟨inner,outer⟩ := trace_boxes D ht db
  refine ⟨fun x => div_nonneg (hn x) hs.le,hI.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ hs,mul_comm _ s]
  exact b.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (baseline_le big inner outer hz) (exp_pos _).le) hs.le)

theorem topChoice_certified (D : Angles a) (J : Deleted a) (big : 10^6 ≤ L)
    (ht : 0 < t) (db : D.b = t * L) (lo : 0 ≤ u) (hi : u ≤ 1/2304) :
    Certified a (traceRegion D t) L J (first a) (topChoice D L t u J) := by
  have hk : topDim a + 1 = top a := dim_top a
  have hf : fee a J (first a) = (top a:ℝ) * removed (a:=a) J (first a) := rfl
  have pos (d : ℕ) : 0 < topScale t d := by unfold topScale; positivity
  unfold topChoice
  dsimp only
  split
  · rename_i hm
    obtain ⟨nn,fi,b⟩ := fixedTop_bound D big ht db
    apply top_scaled D J big ht db (pos _) (.inr (.inr rfl)) nn fi
    rw [hf,hm,Nat.cast_zero,mul_zero,mul_zero,exp_zero,one_mul,b]
  · rename_i hm
    have pm : 1 ≤ removed (a:=a) J (first a) := Nat.one_le_iff_ne_zero.mpr hm
    split
    · rename_i hw
      have mem : topDim a+1 ∈ a.fittedPlan.ks := by
        rw [hk]
        exact List.get_mem _ (first a)
      obtain ⟨fi,b⟩ := wideAngular_bound (a:=a) mem (by omega) big lo hi
      obtain ⟨inner,outer⟩ := trace_boxes D ht db
      refine ⟨wideAngular_nn _ _ _,fi,b.trans ?_⟩
      rw [hf,hw,hk]
      exact mul_le_mul_of_nonneg_left
        (baseline_le (a:=a) big inner outer (i:=first a) (.inl rfl)) (exp_pos _).le
    · split
      · rename_i h
        let e := splitTop (a:=a) J h.1
        obtain ⟨fi,b⟩ := topAngular_bound (a:=a) D e ht db hk (h.1.trans hk.symm) pm
          (by rw [hk]; exact h.2) big lo hi
        apply top_scaled D J big ht db (pos _) (.inr (.inl ⟨rfl,rfl⟩))
          (topAngular_nn D e t L u) fi
        rw [hf]
        exact b.trans_eq (by rw [hk])
      · refine ⟨fun x => le_rfl,integrable_zero _ _ _,?_⟩
        have hp : 0 < original a (traceRegion D t) L (first a) :=
          (block_properties a _ L big (trace_boxes D ht db).1 (trace_boxes D ht db).2
            (first a)).2.2.2.1
        simp only [Pi.zero_apply,integral_zero]
        positivity

/-- On any nonempty cell with some top coordinates retained the
angular weight uses their actual scaled positions, with no cut-off. -/
theorem top_on_cell (D : Angles a) (w : Fin (tail a) → ℝ) (z : Space a)
    {J : Deleted a} (hz : z ∈ cell D w J) {d : ℕ}
    (hp : d+1 + removed (a:=a) J (first a) = top a) (t L u : ℝ) :
    let e := splitTop (a:=a) J hp
    let x := topVector D e t z.1
    topAngular D e t L u z.1 = exp ((∑ i, x i)^2/2) *
      ordinary (topDim a+1) (d+1) (removed (a:=a) J (first a)) L u x := by
  intro e x
  have h : z.1 ∈ topArea D e :=
    ⟨(splitTop_kept D w z hz hp 0).1, fun i => (splitTop_kept D w z hz hp i).2.le⟩
  exact Set.indicator_of_mem h _

theorem partial_top_valid (D : Angles a) (w : Fin (tail a) → ℝ) (z : Space a)
    {J : Deleted a} (hz : z ∈ cell D w J) (hw : removed (a:=a) J (first a) ≠ top a) :
    let m := removed (a:=a) J (first a)
    let d := top a - m - 1
    d+1+m = top a ∧ 9*top a ≤ 10*(d+1) := by
  intro m d
  have le : m ≤ top a := removed_le (a:=a) J (first a)
  have eq : d+1+m = top a := by change m ≠ top a at hw; unfold d; omega
  rcases retained_top_cases D w z hz eq with h | h
  · exact ⟨eq,h.2.1⟩
  · exact False.elim (Nat.succ_ne_zero _ h.2)

#print axioms top_on_cell
#print axioms partial_top_valid
#print axioms top_scaled
#print axioms topChoice_certified
end OPAC038.Torus.Iterated.Fitted.Outside

