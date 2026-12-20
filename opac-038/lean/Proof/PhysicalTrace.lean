import FittedTight
import FittedPairIdentity
import FittedEntries

/-! Exact aligned denominator and normalized power sums on physical
lists of full block lengths. These estimates allow repeated entries,
including any number of padded zero coordinates. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep WindowLaw Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

abbrev NodeList (a : Sample) := (i : Index a) → Fin (a.fittedPlan.ks.get i) → ℂ

theorem fitted_size_pos (a : Sample) (i : Index a) : 0 < a.fittedPlan.ks.get i :=
  lt_of_lt_of_le (by norm_num : 0 < 16) (a.all_large (List.get_mem _ _))

theorem physical_aligned_pos (p : ↥(powers a f)) : 0 < (fittedSource a f).aligned p := by
  have hp : 0 < (fittedSource a f).size (fittedSource a f).top :=
    fitted_size_pos a (first a)
  exact lt_of_lt_of_le (by exact_mod_cast hp) ((fittedSource a f).aligned_top p rfl)

theorem fitted_weight_sum (p : ↥(powers a f)) :
    ∑ j, (fittedSource a f).weight p j = ((fittedSource a f).aligned p : ℂ) := by
  simp only [FiniteSource.weight_real,FiniteSource.aligned,Complex.ofReal_sum]

theorem fitted_node_power (p : ↥(powers a f)) (U : Fields a R) (i : Index a) (x : ℂ) :
    (fittedNode f U i x)^p.val =
      Complex.exp (-(p.val:ℂ) * ((fittedSource a f).depth i : ℂ)) *
      Complex.exp (Complex.I * (p.val:ℂ) * ((fittedSource a f).width i : ℂ) *
        FiniteSource.node U.u i x) := by
  rw [fittedNode,← Complex.exp_nat_mul,← Complex.exp_add,FiniteSource.node]
  congr 1
  ring

theorem physical_block_identity (p : ↥(powers a f)) (U : Fields a R) (i : Index a)
    (X : Fin (a.fittedPlan.ks.get i) → ℂ) :
    (a.fittedPlan.ks.get i : ℂ) *
        (((∑ v, (fittedNode f U i (X v))^p.val) - (fittedSource a f).weight p i) /
          ((fittedSource a f).aligned p : ℂ)) =
      ∑ v, (fittedSource a f).A p i (FiniteSource.node U.u i (X v)) := by
  let s := fittedSource a f
  let D := (s.aligned p : ℂ)
  let n := a.fittedPlan.ks.get i
  let B := Complex.exp (-(p.val:ℂ) * (s.depth i : ℂ))
  have eq : s.weight p i = (n:ℂ)*B := rfl
  have total : (∑ _ : Fin n, B) = s.weight p i := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq]
  change (n:ℂ) * (((∑ v, (fittedNode f U i (X v))^p.val) - s.weight p i) / D) = _
  rw [← total,← sum_sub_distrib,sum_div,mul_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [fitted_node_power,FiniteSource.A,fitted_weight_sum,
      show (fittedSource a f).frequency p = p.val from rfl]
  change (n:ℂ) * ((B * Complex.exp _ - B) / D) =
    (n:ℂ)*B / D * (Complex.exp _ - 1)
  ring

theorem entry_trace_cost (p : ↥(powers a f)) (U : Fields a R)
    (i : Index a) {x : ℂ} (hx : ‖x‖ ≤ R) :
    ‖(fittedSource a f).A p i (FiniteSource.node U.u i x)‖ ≤
      (fittedSource a f).traceCost R p i := by
  have b : ‖Coupled.ext (U.u i) x‖ ≤ 1/4 :=
    (Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u i).trans U.bound)
  have h : ‖FiniteSource.node U.u i x‖ ≤ R+1 :=
    (norm_add_le _ _).trans (by linarith only [hx,b])
  unfold FiniteSource.A FiniteSource.traceCost
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (OPAC038.Torus.Dominance.exp_difference _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))) le_rfl) (by norm_num)

theorem physical_block_cost (p : ↥(powers a f)) (U : Fields a R) (i : Index a)
    (X : Fin (a.fittedPlan.ks.get i) → ℂ) (hx : ∀ v, ‖X v‖ ≤ R) :
    ‖((∑ v, (fittedNode f U i (X v))^p.val) - (fittedSource a f).weight p i) /
          ((fittedSource a f).aligned p : ℂ)‖ ≤ (fittedSource a f).traceCost R p i := by
  apply le_of_mul_le_mul_left _
    (show 0 < (a.fittedPlan.ks.get i:ℝ) by exact_mod_cast fitted_size_pos a i)
  rw [← Complex.norm_natCast,← norm_mul,physical_block_identity]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun v _ =>
    entry_trace_cost p U i (hx v))).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.norm_natCast]

theorem physical_trace_bound (p : ↥(powers a f)) (U : Fields a R)
    (X : NodeList a) (hx : ∀ i v, ‖X i v‖ ≤ R)
    (h : ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    ‖(∑ i, ∑ v, (fittedNode f U i (X i v))^p.val) /
       ((fittedSource a f).aligned p : ℂ) - 1‖ ≤ 1/100 := by
  have ne : ((fittedSource a f).aligned p : ℂ) ≠ 0 := by
    exact_mod_cast (physical_aligned_pos p).ne'
  have e : (∑ i, (fittedSource a f).weight p i) / ((fittedSource a f).aligned p : ℂ) = 1 := by
    rw [fitted_weight_sum,div_self ne]
  rw [← e,← sub_div,← sum_sub_distrib,sum_div]
  exact (norm_sum_le _ _).trans
    ((sum_le_sum (fun i _ => physical_block_cost p U i (X i) (hx i))).trans h)

theorem physical_trace_ne (p : ↥(powers a f)) (U : Fields a R)
    (X : NodeList a) (hx : ∀ i v, ‖X i v‖ ≤ R)
    (h : ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    (∑ i, ∑ v, (fittedNode f U i (X i v))^p.val) ≠ 0 := by
  intro hz
  have b := physical_trace_bound p U X hx h
  rw [hz,zero_div,zero_sub,norm_neg,norm_one] at b
  norm_num at b

theorem physical_trace_ratio (p : ↥(powers a f)) (U : Fields a R)
    (X : NodeList a) (hx : ∀ i v, ‖X i v‖ ≤ R)
    (h : ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    let C := ∑ i, ∑ v, (fittedNode f U i (X i v))^p.val
    99/100 ≤ ‖C‖ / (fittedSource a f).aligned p ∧
    ‖C‖ / (fittedSource a f).aligned p ≤ 101/100 := by
  let C := ∑ i, ∑ v, (fittedNode f U i (X i v))^p.val
  have b := physical_trace_bound p U X hx h
  have e := (abs_norm_sub_norm_le (C / ((fittedSource a f).aligned p : ℂ)) 1).trans b
  rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (physical_aligned_pos p)] at e
  change 99/100 ≤ ‖C‖ / (fittedSource a f).aligned p ∧
    ‖C‖ / (fittedSource a f).aligned p ≤ 101/100
  rcases abs_le.mp e with ⟨l,r⟩
  constructor <;> linarith only [l,r]

theorem physical_trace_upper (p : ↥(powers a f)) (U : Fields a R)
    (X : NodeList a) (hx : ∀ i v, ‖X i v‖ ≤ R)
    (h : ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    ‖(∑ i, ∑ v, (fittedNode f U i (X i v))^p.val)‖ ≤
      101/100 * (fittedSource a f).aligned p :=
  (div_le_iff₀ (physical_aligned_pos p)).mp (physical_trace_ratio p U X hx h).2

theorem physical_trace_lower (p : ↥(powers a f)) (U : Fields a R)
    (X : NodeList a) (hx : ∀ i v, ‖X i v‖ ≤ R)
    (h : ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    99/100 * (fittedSource a f).aligned p ≤
      ‖(∑ i, ∑ v, (fittedNode f U i (X i v))^p.val)‖ :=
  (le_div_iff₀ (physical_aligned_pos p)).mp (physical_trace_ratio p U X hx h).1

theorem physical_trace_log (p : ↥(powers a f)) (U : Fields a R)
    (X : NodeList a) (hx : ∀ i v, ‖X i v‖ ≤ R)
    (h : ∑ i, (fittedSource a f).traceCost R p i ≤ 1/100) :
    ‖Complex.log ((∑ i, ∑ v, (fittedNode f U i (X i v))^p.val) /
       ((fittedSource a f).aligned p : ℂ))‖ ≤ 3/200 := by
  have b := physical_trace_bound p U X hx h
  have q := Complex.norm_log_one_add_half_le_self (b.trans (by norm_num : (1:ℝ)/100 ≤ 1/2))
  rw [add_sub_cancel] at q
  linarith only [b,q]

#print axioms physical_trace_ratio
#print axioms physical_trace_upper
#print axioms physical_trace_lower
#print axioms physical_trace_log

namespace Geometry
variable (g : Geometry a) (x : Circles a)

theorem saved_trace_bound (p : ↥(powers a f)) (U : Fields a g.L)
    (h : ∑ i, (fittedSource a f).traceCost g.L p i ≤ 1/100) :
    ‖(∑ i, ∑ v, (fittedNode f U i (g.savedEntry x i v))^p.val) /
       ((fittedSource a f).aligned p : ℂ) - 1‖ ≤ 1/100 :=
  physical_trace_bound p U (g.savedEntry x) (g.saved_bound x) h

theorem saved_trace_ne (p : ↥(powers a f)) (U : Fields a g.L)
    (h : ∑ i, (fittedSource a f).traceCost g.L p i ≤ 1/100) :
    (∑ i, ∑ v, (fittedNode f U i (g.savedEntry x i v))^p.val) ≠ 0 :=
  physical_trace_ne p U (g.savedEntry x) (g.saved_bound x) h

end Geometry

theorem fitted_saved_traces (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (U : Fields a R) (x : Circles a) (p : ↥(powers a f)),
        let C := ∑ i, ∑ v, (fittedNode f U i ((w.geom U).savedEntry x i v))^p.val
        ‖C / ((fittedSource a f).aligned p : ℂ) - 1‖ ≤ 1/100 ∧ C ≠ 0 := by
  obtain ⟨m,hm⟩ := fitted_trace_cost R hR
  refine ⟨m,?_⟩
  intro a ha bd f hf reg w U x p
  have h := hm a ha bd f hf reg p
  exact ⟨(w.geom U).saved_trace_bound x p U h,(w.geom U).saved_trace_ne x p U h⟩

#print axioms Geometry.saved_trace_bound
#print axioms Geometry.saved_trace_ne
#print axioms fitted_saved_traces

#print axioms physical_block_identity
#print axioms physical_trace_bound
#print axioms physical_trace_ne
end OPAC038.Torus.Iterated.Fitted.Outside

