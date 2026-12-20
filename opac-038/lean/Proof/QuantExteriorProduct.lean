import FittedSolution
import FittedPairIdentity

/-! All within-block pairs and scalar derivatives on the padded contour.
    The left side is the physical product for distinct labels, with the
    assigned squared scale on every deleted pair. The right side uses the
    unmodified list length in the power of the scale. At no point do we
    divide by a difference of coordinates. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {n : ℕ}

/-- Pack both orientations into the upper triangle, leaving the diagonal
    exactly once. -/
def upper {α : Type} [Monoid α] (A : Fin n → Fin n → α) (i j : Fin n) : α :=
  if i < j then A i j * A j i else if i = j then A i j else 1

theorem upper_prod {α : Type} [CommMonoid α] (A : Fin n → Fin n → α) :
    (∏ i, ∏ j, upper A i j) = ∏ i, ∏ j, A i j := by
  let B := fun i j => if i ≤ j then A i j else 1
  let C := fun i j => if j < i then A i j else 1
  have one (i j : Fin n) : upper A i j = B i j * C j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [upper,B,C,h,h.le]
    · simp [upper,B,C]
    · simp [upper,B,C,not_le.mpr h,not_lt.mpr h.le,ne_of_gt h]
  have two (i j : Fin n) : B i j * C i j = A i j := by
    by_cases h : i ≤ j
    · simp [B,C,h,not_lt.mpr h]
    · simp [B,C,h,lt_of_not_ge h]
  simp_rw [one,prod_mul_distrib]
  rw [prod_comm (f:=fun i j => C j i)]
  simp only [← prod_mul_distrib,two]

def off (τ : ℂ) (i j : Fin n) := if i = j then 1 else τ

theorem off_prod (n : ℕ) (τ : ℂ) :
    (∏ i : Fin n, ∏ j, off τ i j) = τ ^ (n*(n-1)) := by
  have a (i : Fin n) : (∏ j, off τ i j) = τ ^ (n-1) := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    have z : (∏ j ∈ univ.erase i, off τ i j) = ∏ _j ∈ univ.erase i, τ := by
      apply prod_congr rfl
      intro j hj
      simp [off,(mem_erase.mp hj).1.symm]
    rw [z,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    simp [off]
  simp_rw [a]
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm]

def sep (B : Finset (Fin n)) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j ∨ i ∈ B ∨ j ∈ B then 1 else |x i - x j|

def deltaSq (B : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, sep B x i j

def used (B : Finset (Fin n)) (L : Fin n → Fin n → ℂ) (i j : Fin n) : ℂ :=
  if i ∈ B ∨ j ∈ B then 1 else Complex.exp (L i j)

def raw (τ : ℂ) (B : Finset (Fin n)) (node slope : Fin n → ℂ) (i j : Fin n) : ℂ :=
  if i < j then
    if i ∈ B ∨ j ∈ B then τ^2
    else (1-node i/node j)*(1-node j/node i)
  else if i=j then (if i ∈ B then 1 else 1+slope i)
  else 1

theorem block (τ : ℂ) (B : Finset (Fin n)) (x : Fin n → ℝ)
    (L : Fin n → Fin n → ℂ) (node slope : Fin n → ℂ)
    (diag : ∀ i, i ∉ B → Complex.exp (L i i) = 1+slope i)
    (pair : ∀ i j, i < j → i ∉ B → j ∉ B →
        τ^2 * ((x i:ℂ)-x j)^2 * (Complex.exp (L i j)*Complex.exp (L j i)) =
          (1-node i/node j)*(1-node j/node i)) :
    (∏ i, ∏ j, raw τ B node slope i j) =
      τ^(n*(n-1)) * (deltaSq B x:ℂ) * ∏ i, ∏ j, used B L i j := by
  let A := fun i j => off τ i j * (sep B x i j : ℂ) * used B L i j
  have elem (i j : Fin n) : raw τ B node slope i j = upper A i j := by
    rcases lt_trichotomy i j with h|rfl|h
    · by_cases hB : i ∈ B ∨ j ∈ B
      · have hB' := hB.symm
        simp [raw,upper,A,off,sep,used,h,h.ne,h.ne.symm,hB,hB',sq]
      · obtain ⟨hi,hj⟩ := not_or.mp hB
        have sqx : (↑|x i-x j|:ℂ)^2 = ((x i:ℂ)-x j)^2 := by
          rw [← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow,Complex.ofReal_sub]
        simp only [raw,upper,A,off,sep,used,if_pos h,h.ne,h.ne.symm,hi,hj,or_self,
          if_false,abs_sub_comm (x j) (x i)]
        rw [← pair i j h hi hj,← sqx]
        ring
    · by_cases hi : i ∈ B
      · simp [raw,upper,A,off,sep,used,hi]
      · simp [raw,upper,A,off,sep,used,hi,diag i hi]
    · simp [raw,upper,not_lt.mpr h.le,ne_of_gt h]
  simp_rw [elem]
  rw [upper_prod]
  simp only [A,prod_mul_distrib,off_prod,deltaSq,Complex.ofReal_prod]

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def scale (a : Sample) (f : ℕ → ℕ) : ℂ :=
  ∏ i, ((fittedSource a f).width i : ℂ) ^
    (a.fittedPlan.ks.get i * (a.fittedPlan.ks.get i - 1))

def deltaProduct (g : Geometry a) (x : Circles a) : ℝ :=
  ∏ i, deltaSq (deletedIn a (g.deleted x) i) (g.scaledEntry x i)

def wallJac (s : Solution a f R) (w : Widths a f R) (x : Circles a) : ℂ :=
  let g := s.geometry w
  ∏ i, ∏ u, ∏ v,
    raw ((fittedSource a f).width i) (deletedIn a (g.deleted x) i)
      (fun j => fittedNode f s.U i (g.savedEntry x i j))
      (fun j => deriv (Coupled.ext (s.U.u i)) (g.savedEntry x i j)) u v

set_option maxHeartbeats 700000 in
theorem wallJac_identity (s : Solution a f R) (w : Widths a f R) (x : Circles a) :
    let g := s.geometry w
    let L := s.pairLogs w x
    wallJac s w x = scale a f * (deltaProduct g x:ℂ) *
      Complex.exp ((∑ i, ∑ u, ∑ v, L i u v) - defect a (g.deleted x) L) := by
  intro g L
  rw [defect_exp,scale,deltaProduct,Complex.ofReal_prod,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply block
  · intro u _
    exact missingLog_diagonal w s.U i (g.saved_bound x i u)
  · intro u v _ hu hv
    have h := missingLog_pair_ordered w s.U i (g.saved_bound x i u) (g.saved_bound x i v)
    have su : g.savedEntry x i u = (g.scaledEntry x i u : ℂ) := if_neg hu
    have sv : g.savedEntry x i v = (g.scaledEntry x i v : ℂ) := if_neg hv
    rw [← su,← sv]
    exact h

#print axioms upper_prod
#print axioms block
#print axioms wallJac_identity
end OPAC038.Torus.Iterated.Fitted.Outside.ExteriorProduct

