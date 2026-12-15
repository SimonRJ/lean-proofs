import FittedConstruction

/-! Suppression beyond the frequency cutoff and an explicit estimate for
the fraction of the aligned trace carried by the top block. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}


theorem above_decay (a : Sample) (i : Fin a.tail.length) (k : ℕ) (hk : standard a.M < k) :
    (a.M:ℝ)^2 * exp (-(k:ℝ)*laterDepth a i) ≤ (15:ℝ)^15 := by
  have mp : 1 ≤ (a.M:ℝ) := by exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling;omega)
  have pos : 0 < (a.M:ℝ) := by linarith
  have kg : (a.M:ℝ)^4 ≤ (k:ℝ)^5 := by
    exact_mod_cast (standard_range (big_M a.S.toSampling)).1.trans (Nat.pow_le_pow_left hk.le 5)
  have dp := (Saddle.radii (L:=a.tail.length) (l:=i.val+1) mp (by omega) i.isLt).1
  change (a.M:ℝ)^(-(2:ℝ)/3) ≤ laterDepth a i at dp
  have dg := pow_le_pow_left₀ (Real.rpow_nonneg pos.le _) dp 15
  rw [← Real.rpow_mul_natCast pos.le,show -(2:ℝ)/3 * ↑(15:ℕ) = -↑(10:ℕ) by norm_num,
    Real.rpow_neg pos.le,Real.rpow_natCast] at dg
  let x := (k:ℝ)*laterDepth a i
  have xp : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (later_pos a i).le
  have mg : (a.M:ℝ)^2 ≤ x^15 := by
    have q := pow_le_pow_left₀ (by positivity) kg 3
    rw [← pow_mul,← pow_mul] at q
    unfold x
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul q dg (by positivity) (by positivity))
    change (a.M:ℝ)^2 ≤ (a.M:ℝ)^12 * ((a.M:ℝ)^10)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
  have e : (x/15)^15 ≤ exp x := by
    have t := pow_le_pow_left₀ (by positivity : 0 ≤ x/15)
      (show x/15 ≤ exp (x/15) by linarith only [Real.add_one_le_exp (x/15)]) 15
    rwa [← Real.exp_nat_mul,show (↑(15:ℕ):ℝ)*(x/15)=x by push_cast;ring] at t
  rw [div_pow,div_le_iff₀ (by norm_num)] at e
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm ((15:ℝ)^15)]
  exact mg.trans e

theorem aligned_error (a : Sample) (f : ℕ → ℕ) (p : ↥(powers a f)) (hp : standard a.M < p.val) :
    ((fittedSource a f).aligned p - N a) * (a.M:ℝ)^2 ≤ (a.M:ℝ)*15^15 := by
  let s := fittedSource a f
  have ht : s.realWeight p (first a) = (N a:ℝ) := by
    change (N a : ℝ)*exp (-(p.val:ℝ) * 0) = _
    simp
  have rk : (WindowLaw.rank a.row:ℝ) ≤ a.M := by
    exact_mod_cast ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by rw [sq];exact a.fit.upper)
      : WindowLaw.rank a.row ≤ a.M)
  change ((∑ i, s.realWeight p i) - N a) * _ ≤ _
  rw [← add_sum_erase _ _ (mem_univ (first a)),ht,add_sub_cancel_left,Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ univ.erase (first a), (s.size i:ℝ)*15^15 := by
      apply sum_le_sum
      intro j hj
      have ne := (mem_erase.mp hj).1
      have b : exp (-(p.val:ℝ)*s.depth j) * (a.M:ℝ)^2 ≤ 15^15 := by
        clear hj
        change Fin (a.tail.length+1) at j
        induction j using Fin.cases with
        | zero => exact False.elim (ne rfl)
        | succ i =>
          rw [mul_comm]
          change (a.M:ℝ)^2 * exp (-(p.val:ℝ)*(fittedSource a f).depth i.succ) ≤ _
          rw [depth_later]
          exact above_decay a i _ hp
      rw [Coupled.FiniteSource.realWeight,mul_assoc]
      exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
    _ ≤ ∑ i, (s.size i:ℝ)*15^15 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((fitted_rank a).le.trans rk) (by positivity)

theorem top_aligned_near {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : ↥(powers a f), standard a.M < p.val →
      |(N a:ℝ)/(fittedSource a f).aligned p - 1| ≤ ε := by
  obtain ⟨m,h⟩ := exists_nat_gt ((15:ℝ)^15/ε)
  refine ⟨m,?_⟩
  intro b hb g _ _ p hi
  have hm : 0 < (b.M:ℝ) := by exact_mod_cast (show 0 < b.M by have := big_M b.S.toSampling;omega)
  have h1 : 1 ≤ (N b:ℝ) := by
    have z := b.all_large (k:=Saddle.startBlock b.M) List.mem_cons_self
    exact_mod_cast (show 1 ≤ Saddle.startBlock b.M by omega)
  have h2 : (N b:ℝ) ≤ (fittedSource b g).aligned p := (fittedSource b g).aligned_top p rfl
  have hp : 0 < (fittedSource b g).aligned p := by linarith
  have t : (fittedSource b g).aligned p - N b ≤ ε := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (b.M:ℝ)^2)
    refine (aligned_error b g p hi).trans ?_
    have hh := (div_le_iff₀ he).mp (h.le.trans (Nat.cast_le.mpr hb))
    linarith only [mul_le_mul_of_nonneg_left hh hm.le]
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_of_nonpos (sub_nonpos.mpr h2),div_le_iff₀ hp]
  linarith only [t,le_mul_of_one_le_right he.le (h1.trans h2)]

#print axioms above_decay
#print axioms aligned_error
#print axioms top_aligned_near
end OPAC038.Torus.Iterated.Fitted.Outside

