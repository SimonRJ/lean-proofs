import QuantScalarBase

/-! Uniform replacement of aligned later weights by the local
logistic profile, with a gain exceeding any fixed power of log M. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

namespace Scalar
variable {ι κ : Type} [Fintype ι] [LinearOrder ι]
    (s : FiniteSource ι κ) {G : ℝ}

theorem discrepancy (j : ι) (k : κ) (hg : 0 < G) (hd : ∀ i, 0 ≤ s.depth i)
    (sep : ∀ i j, i < j → G*s.depth i ≤ s.depth j) :
    let x := (s.frequency k:ℝ)*s.depth j
    G*x*|s.aligned k - (s.previous j + s.realWeight k j)| ≤
      (∑ i, (s.size i:ℝ))*(1+x^2) := by
  intro x
  have xp : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (hd _)
  let ideal := fun i => (if i < j then (s.size i:ℝ) else 0) +
    (if i = j then s.realWeight k i else 0)
  have eq : (∑ i, ideal i) = s.previous j + s.realWeight k j := by
    simp only [ideal,sum_add_distrib,FiniteSource.previous,Finset.sum_filter,Finset.sum_ite_eq',mem_univ,if_true]
  rw [← eq,FiniteSource.aligned,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (mul_nonneg hg.le xp)).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let y := (s.frequency k:ℝ)*s.depth i
  have yp : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (hd _)
  have eqi : s.realWeight k i = (s.size i:ℝ)*exp (-y) := by
    simp only [FiniteSource.realWeight,y,neg_mul]
  have np := Nat.cast_nonneg (α:=ℝ) (s.size i)
  rcases lt_trichotomy i j with h|h|h
  · have z : G*y ≤ x := by
      unfold y x
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sep _ _ h) (Nat.cast_nonneg _)
    simp only [ideal,if_pos h,if_neg h.ne,add_zero,eqi]
    rw [show (s.size i:ℝ)*exp (-y)-s.size i = s.size i * (exp (-y)-1) by ring,abs_mul,
      abs_of_nonneg np]
    linarith only [mul_le_mul_of_nonneg_left (earlier hg xp yp z) np]
  · subst i
    simp only [ideal,lt_self_iff_false,if_false,if_true,zero_add,sub_self,abs_zero,mul_zero]
    positivity
  · have z : G*x ≤ y := by
      unfold y x
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sep _ _ h) (Nat.cast_nonneg _)
    simp only [ideal,if_neg (not_lt.mpr h.le),if_neg h.ne',add_zero,sub_zero,eqi,abs_mul,
      abs_of_nonneg np]
    linarith only [mul_le_mul_of_nonneg_left (later z) np]
end Scalar

def frac (p x : ℝ) := p * exp (-x) / (1 + p*exp (-x))

theorem scalar_one (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length)
    (k : ↥(powers a f)) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 3)
    {G : ℝ} (hg : 0 < G)
    (sep : ∀ i j, i < j → G * (fittedSource a f).depth i ≤ (fittedSource a f).depth j) :
    let s := fittedSource a f
    let x := (s.frequency k:ℝ) * laterDepth a i
    G * |s.realWeight k i.succ / s.aligned k * x^r -
        frac (laterRatio a i) x * x^r| ≤ 512 * (Saddle.T a.M)^12 := by
  intro s x
  have xp : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (later_pos a i).le
  have hd (j : Index a) : 0 ≤ s.depth j := by
    change Fin (a.tail.length+1) at j
    induction j using Fin.cases with
    | zero => exact le_rfl
    | succ j => rw [show s.depth j.succ = laterDepth a j from depth_later a f j]; exact (later_pos a j).le
  let A := (laterBefore a i:ℝ)
  let C := (s.size i.succ:ℝ)
  have ap : 0 < A := by unfold A; exact_mod_cast (laterRank a i).1
  have cp : 0 ≤ C := Nat.cast_nonneg _
  have ci : s.size i.succ = laterDim a i := (suffix_size a i).symm
  have prev : s.previous i.succ = A := fitted_previous a i
  have Np : 0 < (N a:ℝ) := by unfold N Saddle.startBlock; positivity
  have NA : (N a:ℝ) ≤ A := by
    unfold A
    exact_mod_cast Nat.le_add_right (N a) (a.tail.take i.val).sum
  have hd0 : 0 < A + C*exp (-x) := by positivity
  have NI : (N a:ℝ) ≤ A + C*exp (-x) := NA.trans (le_add_of_nonneg_right (by positivity))
  have ND : (N a:ℝ) ≤ s.aligned k := s.aligned_top k rfl
  have rp : 0 < (rank a.row:ℝ) := by exact_mod_cast a.rank_pos
  have e1 : s.realWeight k i.succ = C * exp (-x) := by
    unfold FiniteSource.realWeight C x
    rw [show s.depth i.succ = laterDepth a i by exact depth_later a f i,neg_mul]
  have e2 : frac (laterRatio a i) x = C * exp (-x) / (A+C*exp (-x)) := by
    have p : laterRatio a i = C/A := by unfold C A; rw [ci]; rfl
    rw [p,frac]
    field_simp
  rw [e1,e2]
  apply Scalar.ratio_err (Np.trans_le ND) hd0 cp rp xp hr hr'
  · have w := Scalar.discrepancy s i.succ k hg hd sep
    have rs : (∑ j, (s.size j:ℝ)) = (rank a.row:ℝ) := fitted_rank a
    simp only [prev,rs,e1,show s.depth i.succ = laterDepth a i from depth_later a f i] at w
    exact w
  · have q : C * (rank a.row:ℝ) ≤ ((N a:ℝ)*Saddle.T a.M^6) * ((N a:ℝ)*Saddle.T a.M^6) :=
      mul_le_mul (gap_size_ratio a f i.succ (first a)) (gap_rank a f (first a))
        rp.le (cp.trans (gap_size_ratio a f i.succ (first a)))
    refine q.trans ?_
    have hd1 := mul_le_mul ND NI Np.le (Np.trans_le ND).le
    convert mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ (Saddle.T a.M)^12) using 1 <;> ring

theorem scalar_replace {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ i : Fin a.tail.length, ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
      let s := fittedSource a f
      |(∑ k, (s.multiplicity k:ℝ) * (s.realWeight k i.succ / s.aligned k) *
        ((s.frequency k:ℝ) * laterDepth a i)^r) -
       ∑ k, (s.multiplicity k:ℝ) * frac (laterRatio a i) ((s.frequency k:ℝ)*laterDepth a i) *
        ((s.frequency k:ℝ)*laterDepth a i)^r| ≤ a.M / (B*Saddle.T a.M ^ d) := by
  obtain ⟨m,H⟩ := fitted_gap (by positivity : 0 < 512 * 13000 * B) (d+14)
  refine ⟨m,?_⟩
  intro a am f hf reg i r hr hr' s
  let G := 512 * 13000 * B * Saddle.T a.M ^ (d+14)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have gp : 0 < G := by unfold G; positivity
  have sep : ∀ i j, i < j → G*s.depth i ≤ s.depth j := fun i j ij => (H a am f hf reg i j ij).2
  apply le_of_mul_le_mul_left _ gp
  rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) gp.le).trans ?_
  rw [mul_sum]
  refine le_trans (b := (∑ k, (s.multiplicity k:ℝ)) * (512 * Saddle.T a.M^12)) ?_ ?_
  · rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [mul_assoc (s.multiplicity k : ℝ),mul_assoc (s.multiplicity k : ℝ),← mul_sub,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scalar_one a f i k hr hr' gp sep) (Nat.cast_nonneg _)
  · refine (mul_le_mul_of_nonneg_right (scalar_mass reg) (by positivity : 0 ≤ 512 * Saddle.T a.M^12)).trans_eq ?_
    unfold G
    rw [pow_add]
    field_simp
    ring

#print axioms scalar_mass
#print axioms Scalar.ratio_err
#print axioms Scalar.discrepancy
#print axioms scalar_one
#print axioms scalar_replace

end OPAC038.Torus.Iterated.Fitted.Outside

