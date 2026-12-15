import OutsideExact
import OutsideZero

/-! Ordered pairs include the diagonal, hence the removed Jacobian at a
padded zero is counted once. No lower bound on a retained difference is
needed. The analytic estimates supplying these inputs are separate. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {m k : ℕ}

def eraseLog (B : Finset (Fin k)) (L : Fin k → Fin k → ℂ) : ℂ :=
  ∑ i, ∑ j, if i ∈ B ∨ j ∈ B then L i j else 0

theorem eraseLog_bound (B : Finset (Fin k)) (L : Fin k → Fin k → ℂ)
    (h : ∀ i j, i ∈ B ∨ j ∈ B → ‖L i j‖ ≤ 1/2) :
    ‖eraseLog B L‖ ≤ (k:ℝ)*B.card := by
  let q := fun i => if i ∈ B then (1/2:ℝ) else 0
  have sq : ∑ i, q i = (B.card:ℝ)/2 := by
    unfold q
    rw [← Finset.sum_filter]
    simp [div_eq_mul_inv]
  have e (i j) : ‖if i ∈ B ∨ j ∈ B then L i j else 0‖ ≤ q i + q j := by
    by_cases p : i ∈ B ∨ j ∈ B
    · rw [if_pos p]
      refine (h i j p).trans ?_
      rcases p with a|b
      · simp only [q,if_pos a]
        split <;> norm_num
      · simp only [q,if_pos b]
        split <;> norm_num
    · rw [if_neg p,norm_zero]
      push_neg at p
      simp [q,p]
  unfold eraseLog
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum (fun j _ => e i j)))).trans_eq ?_)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sq]
  ring

abbrev LogPairs (a : Sample) :=
  (i : Index a) → Fin (a.fittedPlan.ks.get i) → Fin (a.fittedPlan.ks.get i) → ℂ

def deletedIn (a : Sample) (J : Deleted a) (i : Index a) :=
  univ.filter fun v : Fin (a.fittedPlan.ks.get i) => (⟨i,v⟩ : NameAt a) ∈ J

def defect (a : Sample) (J : Deleted a) (L : LogPairs a) :=
  ∑ i, eraseLog (deletedIn a J i) (L i)

theorem defect_le (J : Deleted a) (L : LogPairs a)
    (h : ∀ i v w, v ∈ deletedIn a J i ∨ w ∈ deletedIn a J i → ‖L i v w‖ ≤ 1/2) :
    ‖defect a J L‖ ≤ Iterated.price (a:=a) J := by
  rw [price_eq]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have q : (deletedIn a J i).card = removed (a:=a) J i := by
    rw [← card_deleted,Fintype.card_subtype]
    rfl
  rw [← q]
  exact eraseLog_bound _ _ (h i)

theorem pure_trace {β : ℂ} (h : β.re = 0) (t : ℝ) :
    (β * t).re = 0 := by
  simp [Complex.mul_re,h]

namespace Geometry
variable (g : Geometry a) (x : Circles a)

theorem retained_nonneg : 0 ≤ g.Wret x :=
  prod_nonneg fun i _ => (g.records x i).base_nn

theorem slice_sum (P : Index a → ℂ) (E : ℂ)
    (hP : ∀ i, ‖P i‖ ≤ (g.records x i).fluct / 4608)
    (he : ‖E‖ ≤ g.fluctTotal x / 4608) :
    (∑ i, P i).re + E.re ≤ g.fluctTotal x / 2304 := by
  have z := (Complex.re_le_norm _).trans ((norm_sum_le univ P).trans
    (sum_le_sum fun i _ => hP i))
  rw [← sum_div] at z
  change _ ≤ g.fluctTotal x / 4608 at z
  linarith only [z,he,Complex.re_le_norm E]

/-- The exact deleted exponent is removed with the correct sign.
The two 1/4608 bounds combine to 1/2304. -/
theorem reference_bound {c : ℝ} (hc : 0 ≤ c) (J : Deleted a) (L : LogPairs a)
    (hL : ∀ i v w, v ∈ deletedIn a J i ∨ w ∈ deletedIn a J i → ‖L i v w‖ ≤ 1/2)
    (P : Index a → ℂ) (E β : ℂ) (t : ℝ)
    (hP : ∀ i, ‖P i‖ ≤ (g.records x i).fluct / 4608)
    (he : ‖E‖ ≤ g.fluctTotal x / 4608) (hb : β.re = 0) :
    c * g.Wret x *
      ‖Complex.exp (β*t + ((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E - defect a J L)‖ ≤
      exp (Iterated.price (a:=a) J) * (c * g.paddedProduct x) := by
  have hd : -(defect a J L).re ≤ Iterated.price (a:=a) J := by
    rw [← Complex.neg_re]
    exact (Complex.re_le_norm _).trans (by rw [norm_neg]; exact defect_le J L hL)
  rw [Complex.norm_exp,Complex.sub_re,Complex.add_re,Complex.add_re,Complex.add_re,
    pure_trace hb,Complex.ofReal_re]
  have u := g.slice_sum x P E hP he
  have h : 0 + g.Gsq x/2 + (∑ i, P i).re + E.re - (defect a J L).re ≤
      Iterated.price (a:=a) J + (g.Gsq x/2 + g.fluctTotal x/2304) := by linarith only [u,hd]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (mul_nonneg hc (g.retained_nonneg x))).trans ?_
  rw [exp_add]
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g.product_lower x) hc)
    (exp_pos (Iterated.price (a:=a) J)).le using 1
  ring

/-- The two estimates before integration, with the deleted logarithms
still visible. The first is the high/low loss, the second is the
pointwise calculation for the modified list. -/
theorem equation29 {f : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (L : LogPairs a)
    (hL : ∀ i v w, v ∈ deletedIn a (g.deleted x) i ∨ w ∈ deletedIn a (g.deleted x) i →
      ‖L i v w‖ ≤ 1/2)
    (P : Index a → ℂ) (E β : ℂ) (t : ℝ)
    (hP : ∀ i, ‖P i‖ ≤ (g.records x i).fluct / 4608)
    (he : ‖E‖ ≤ g.fluctTotal x / 4608) (hb : β.re = 0)
    (A : ℝ)
    (loss : ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-8 * Iterated.price (a:=a) (g.deleted x)) * A)
    (identity : A = c * g.Wret x *
      ‖Complex.exp (β*t + ((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E - defect a (g.deleted x) L)‖) :
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x) := by
  have bd := identity.trans_le (g.reference_bound x hc _ L hL P E β t hP he hb)
  refine loss.trans ((mul_le_mul_of_nonneg_left bd (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add,show ∀ w : ℝ, -8*w+w = -7*w by intro w;ring]

#print axioms equation29
#print axioms eraseLog_bound
#print axioms defect_le
#print axioms slice_sum
#print axioms reference_bound
end Geometry

end OPAC038.Torus.Iterated.Fitted.Outside

