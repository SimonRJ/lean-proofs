import QuantRateDeficitDir
import QuantRateQuietDen
import QuantRateTopBase
import QuantScalarDamp

/-! Exact active-frequency indexing of the saved pair deficit and
a local lower bound on the attenuated reference denominator. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Coupled Chord
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem deficit_sum_eq (reg : Sweep.Regular (index a.u) a.M f) (z : Chord.Circle)
    (q : ℝ) (S : ℕ → ℂ) :
    Sweep.deficit z q f S (standard a.M) =
      ∑ k : ↥(powers a f), if standard a.M < k.val then 0 else Sweep.term z q f S k.val := by
  let F := fun k : ℕ => if standard a.M < k then 0 else Sweep.term z q f S k
  let B := Ico 1 (standard a.M+1)
  have e : ∑ k ∈ powers a f, F k = ∑ k ∈ B, F k := by
    have lo : ∑ k ∈ powers a f ∩ B, F k = ∑ k ∈ powers a f, F k := by
      refine sum_subset inter_subset_left ?_
      intro k hk h
      have h1 := (mem_Icc.mp (mem_filter.mp hk).1).1
      have hn : standard a.M < k := by
        by_contra! t
        exact h (mem_inter.mpr ⟨hk,mem_Ico.mpr ⟨h1, Nat.lt_succ_of_le t⟩⟩)
      exact if_pos hn
    refine lo.symm.trans (sum_subset inter_subset_right ?_)
    intro k hk h
    have c : Sweep.cycles f k = 0 := by
      by_contra! ne
      exact h (mem_inter.mpr ⟨(powers_iff reg k).mpr
        ⟨(mem_Ico.mp hk).1,Nat.pos_of_ne_zero ne⟩,hk⟩)
    simp [F,Sweep.term,c]
  symm
  refine (sum_attach (powers a f) F).trans (e.trans ?_)
  unfold B
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj => ?_
  have t := mem_range.mp hj
  unfold F
  rw [add_comm 1 j,if_neg (by omega)]

theorem deficit_dir_dist {r : ℕ} (ρ : Radii) (x : T r) (e : Pairs.Edge r) (k : ℕ) :
    D (Pairs.angle ρ x e).val k ≤ (k:ℝ) *
      ‖(Damping.directions ρ x e.1).val - (Damping.directions ρ x e.2).val‖ := by
  rw [Pairs.angle,Damping.dist]
  exact Chord.power_step (Damping.directions ρ x e.1).property
    (Damping.directions ρ x e.2).property k

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def savedDir (k : Fin (rank a.row)) := (Damping.directions (p.savedRadius U x) (0:T (rank a.row)) k).val

def savedDist (e : Formula.Edge a) := ‖p.savedDir U x e.1 - p.savedDir U x e.2‖

def savedProd (e : Formula.Edge a) := Pairs.product (p.savedRadius U x) (0:T (rank a.row)) e

def savedDirPair (e : Formula.Edge a) := Pairs.angle (p.savedRadius U x) (0:T (rank a.row)) e

theorem saved_total_eq (reg : Sweep.Regular (index a.u) a.M f) (e : Formula.Edge a) :
    p.savedTotal U x e = ∑ k : ↥(powers a f), if standard a.M < k.val then 0 else
      Sweep.term (p.savedDirPair U x e) (p.savedProd U x e) f (p.savedSums U x) k.val := by
  rw [savedTotal,Pairs.total,deficit_sum_eq reg]
  simp only [Sweep.term,saved_power_norm]
  rfl

theorem saved_prod_exp (e : Formula.Edge a) :
    p.savedProd U x e =
      exp (-(p.savedExponent U x (physicalLabel a e.1) + p.savedExponent U x (physicalLabel a e.2))) := by
  have h (k : Fin (rank a.row)) :
      ‖Damping.node (p.savedRadius U x) (0:T (rank a.row)) k‖ =
        exp (-p.savedExponent U x (physicalLabel a k)) := by
    rw [p.saved_node,savedPhysicalNode,norm_mul,p.phase_unit,one_mul]
    exact p.replaced_norm U x (physicalLabel a k)
  rw [savedProd,Pairs.product,h,h,← exp_add,neg_add]

theorem saved_prefix (i : Fin a.tail.length) (k : ↥(powers a f)) :
    (laterBefore a i:ℝ)/2 * exp (-(k.val:ℝ) * (laterDepth a i/8)) ≤ ‖p.savedSums U x k.val‖ := by
  let s := fittedSource a f
  have hp : (laterBefore a i:ℝ) * exp (-(k.val:ℝ) * (laterDepth a i/8)) ≤ s.aligned k := by
    rw [← fitted_previous,Finset.sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j : Index a => j < i.succ) univ)
      (f:=s.realWeight k) (fun j _ _ => s.weight_nonneg k j))
    refine sum_le_sum fun j hj => ?_
    have t := separation_all a f i j (mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (show s.depth j ≤ laterDepth a i/8 by unfold s; linarith only [t.1,t.2])
      (neg_nonpos.mpr (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)
  let g := p.safe.widths.geom U
  refine le_trans ?_ (physical_trace_lower k U (g.savedEntry x) (g.saved_bound x) (p.cost _))
  linarith only [hp,physical_aligned_pos k]

theorem saved_prod_decay (i : Fin a.tail.length) (e : Formula.Edge a)
    (h₁ : (physicalLabel a e.1).1 = i.succ) (h₂ : (physicalLabel a e.2).1 ≤ i.succ) :
    p.savedProd U x e ≤ exp (-(3*laterDepth a i/4)) := by
  have h := (abs_le.mp ((p.saved_depth_close U x (physicalLabel a e.1)).trans
    (scale_tiny p i _ h₁.le))).1
  rw [h₁,depth_later] at h
  have k := (abs_le.mp ((p.saved_depth_close U x (physicalLabel a e.2)).trans
    (scale_tiny p i _ h₂))).1
  have l : 0 ≤ (fittedSource a f).depth (physicalLabel a e.2).1 := by
    rcases h₂.eq_or_lt with eq|lt
    · rw [eq,depth_later]; exact (later_pos a i).le
    exact (separation_all a f i _ lt).1
  rw [p.saved_prod_exp,Real.exp_le_exp]
  linarith only [h,k,l,later_pos a i]

#print axioms saved_total_eq
#print axioms saved_prefix
#print axioms saved_prod_decay
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

