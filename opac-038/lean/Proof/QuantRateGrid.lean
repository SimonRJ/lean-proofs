import QuantExteriorIdentity
import QuantLogSource

/-! On an active chart every clipped point is unchanged, including
the restored first coordinate. The Gaussian and Vandermonde factors
are the ones on the complete fitted grid. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift QuantSeries Empirical Stage.Volume Stage.ClippedProduct Compact.Powers Compact.Slice
open Outside (Geometry Index)
open Outside.ExteriorProduct
variable {a : Sample} {z : Product a}

private theorem point_cast {n m : ℕ} (b : FullList) (u : Fin n → ℝ) (h : 1 ≤ n)
    (e : b = ⟨n,h,u⟩) (k : Fin n) (t : n = m) (w : b.n = m) :
    b.points (finCongr w.symm (Fin.cast t k)) = u k := by
  subst b
  subst m
  rfl

theorem grid_first (g : Geometry a) (hz : active g.D g.L g.t z) (k : Fin (topDim a+1)) :
    grid g.L (first a) (z (first a)) (Fin.cast (dim_top a) k) =
      (restorePair (0,z (first a)) k:ℂ) := by
  have e := coords_first a (byBlock a) (coords a (byBlock a) z).1 (coords a (byBlock a) z).2
  simp only [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] at e
  have hx : z (first a) ∈ sectionBox (topDim a) g.L := by
    rw [e]
    exact (trace_boxes g.D g.ht g.db).2 hz.2.1
  have h := abs_le.mp (cube_iff.mp hx k)
  have l : full (first a) (z (first a)) =
      ⟨topDim a+1,Nat.succ_pos _,restorePair (0,z (first a))⟩ := by rw [full,dif_pos rfl]
  refine Eq.trans (congrArg (fun r : ℝ => (clip g.L r:ℂ))
    (point_cast _ _ _ l k (dim_top a) (list_size (first a) (z (first a))))) ?_
  change (clip g.L (restorePair (0,z (first a)) k):ℂ) = _
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem grid_later (g : Geometry a) (hz : active g.D g.L g.t z)
    (i : Fin a.tail.length) (k : Fin (laterDim a i)) :
    grid g.L i.succ (z i.succ) (Fin.cast (suffix_size a i) k) = (z i.succ k:ℂ) := by
  have ne : i.succ ≠ first a := Fin.succ_ne_zero _
  have h := abs_le.mp (cube_iff.mp (active_cube hz _ ne) k)
  have l : full i.succ (z i.succ) =
      ⟨laterDim a i,dim_pos a _ ne,z i.succ⟩ := by rw [full,dif_neg ne]
  refine Eq.trans (congrArg (fun r : ℝ => (clip g.L r:ℂ))
    (point_cast _ _ _ l k (suffix_size a i) (list_size i.succ (z i.succ)))) ?_
  change (clip g.L (z i.succ k):ℂ) = _
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem grid_re (R : ℝ) (i : Block a) (x : Coord a i) (k : Fin (a.fittedPlan.ks.get i)) :
    ((grid R i x k).re:ℂ) = grid R i x k := rfl

private theorem delta_cast {n m : ℕ} (u : Fin m → ℂ) (y : Fin n → ℝ)
    (e : n = m) (h : ∀ k, u (Fin.cast e k) = (y k:ℂ)) :
    (Compact.Powers.delta y)^2 = deltaSq ∅ (fun k => (u k).re) := by
  subst m
  have q : (fun k => (u k).re) = y := by
    ext k
    rw [show u k = (y k:ℂ) from h k,Complex.ofReal_re]
  rw [q,delta_empty]

theorem vand_grid (g : Geometry a) (hz : active g.D g.L g.t z) :
    (vand a z:ℂ) = ∏ i : Index a, (deltaSq ∅
      (fun u : Fin (a.fittedPlan.ks.get i) => (grid g.L i (z i) u).re):ℂ) := by
  rw [vand,Complex.ofReal_prod]
  refine prod_congr rfl (fun i _ => congrArg Complex.ofReal ?_)
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    rw [v,if_pos (show (0:Fin (a.tail.length+1)) = first a from rfl)]
    exact delta_cast _ _ (dim_top a) (grid_first g hz)
  | succ i =>
    rw [v,if_neg (show i.succ ≠ first a from Fin.succ_ne_zero i)]
    exact delta_cast _ _ (suffix_size a i) (grid_later g hz i)

private theorem gaussian_cast {n m : ℕ} (u : Fin m → ℂ) (y : Fin n → ℝ)
    (e : n = m) (h : ∀ k, u (Fin.cast e k) = (y k:ℂ)) :
    (densityGauss y:ℂ) = Complex.exp (-(∑ k, (m:ℂ)*(u k)^2/2)) := by
  subst m
  have q : ∀ k, u k = (y k:ℂ) := fun k => h k
  simp only [densityGauss,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Complex.ofReal_pow,q,← sum_div,← mul_sum,neg_mul,neg_div]

theorem gaussian_grid (g : Geometry a) (hz : active g.D g.L g.t z) :
    (gaussian a z:ℂ) = Complex.exp (-(∑ i : Index a, ∑ u : Fin (a.fittedPlan.ks.get i),
      (a.fittedPlan.ks.get i:ℂ) * (grid g.L i (z i) u)^2 / 2)) := by
  rw [gaussian,Complex.ofReal_prod,←sum_neg_distrib,Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    rw [Spin.g,if_pos (show (0:Fin (a.tail.length+1)) = first a from rfl)]
    exact gaussian_cast _ _ (dim_top a) (grid_first g hz)
  | succ i =>
    rw [Spin.g,if_neg (show i.succ ≠ first a from Fin.succ_ne_zero i)]
    exact gaussian_cast _ _ (suffix_size a i) (grid_later g hz i)

#print axioms grid_first
#print axioms grid_later
#print axioms vand_grid
#print axioms gaussian_grid
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
