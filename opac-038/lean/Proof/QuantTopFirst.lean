import QuantTopMass
import QuantTopAligned
import ShiftDegree

/-! First-order weights at the top of the fitted source. Both the omitted
low frequencies and the height mismatch cost at most 1024/log M. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}


theorem top_first_small (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    ((a.M:ℝ)^2/(Saddle.T a.M)^6) * topTau a f / (N a:ℝ)^2 ≤ 1024/Saddle.T a.M := by
  have hn : 0 < (N a:ℝ) := by
    exact_mod_cast (show 0 < Saddle.startBlock a.M by have := (Saddle.first_room a.h a.S.toSampling).1;omega)
  have ht : 0 < Saddle.T a.M := by linarith only [a.large]
  have hm : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling;omega)
  have hp := topMoment_pos hf reg
  have x : (a.M:ℝ)*√(a.M:ℝ) ≤ 512*√(topMoment a f) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hm.le,mul_pow 512,sq_sqrt hp.le]
    linarith only [(topMoment_bounds hf reg).1]
  have y : √(a.M:ℝ) ≤ (N a:ℝ)*(2*(Saddle.T a.M)^5) :=
    (Saddle.first_room a.h a.S.toSampling).2.2
  have z := mul_le_mul x y (Real.sqrt_nonneg _) (by positivity)
  rw [mul_assoc,Real.mul_self_sqrt hm.le] at z
  unfold topTau
  have hs : 0 < √(topMoment a f) := Real.sqrt_pos.mpr hp
  field_simp [hn.ne', ht.ne', hs.ne']
  rw [div_le_div_iff₀ (by positivity) ht]
  linarith only [mul_le_mul_of_nonneg_right z (mul_nonneg hn.le ht.le)]

theorem top_first_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 1024/Saddle.T a.M ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (1024/ε))
  refine ⟨m,?_⟩
  intro b hb
  have d := Real.log_le_log (Real.exp_pos _) (hm.le.trans (Nat.cast_le.mpr hb))
  rw [Real.log_exp] at d
  rw [div_le_iff₀ (by linarith only [b.large] : 0 < Saddle.T b.M)]
  unfold Saddle.T
  linarith only [(div_le_iff₀ he).mp d]

theorem top_low_degree (a : Sample) (f : ℕ → ℕ) :
    (∑ p : ↥(powers a f), if standard a.M < p.val then (0:ℝ)
      else (Sweep.cycles f p.val:ℝ)*p.val) ≤ OPAC038.weight (standard a.M) f := by
  have w (n : ℕ) : ∑ k ∈ Icc 1 n, k*f k = OPAC038.weight n f := by
    induction n with
    | zero => simp [OPAC038.weight,total]
    | succ n ih =>
      rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by ext x; simp; omega,
        sum_insert (by simp),add_comm,ih]
      rfl
  rw [sum_coe_sort (powers a f)
      (fun k => if standard a.M < k then (0:ℝ) else (Sweep.cycles f k:ℝ)*k),← w]
  simp_rw [← ite_not (standard a.M < _),not_lt]
  rw [← sum_filter,Nat.cast_sum]
  have sub : (powers a f).filter (fun k => k ≤ standard a.M) ⊆ Icc 1 (standard a.M) := by
    intro k hk
    obtain ⟨j,h⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp j).1).1,h⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro k _
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold Sweep.cycles; split <;> omega))
    (Nat.cast_nonneg _)

theorem topFirst_low {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∑ p : ↥(powers a f), (if standard a.M < p.val then (0:ℝ) else
        (Sweep.cycles f p.val:ℝ)*((p.val:ℝ)*topTau a f)/(N a:ℝ)^2) ≤ ε := by
  obtain ⟨m,H⟩ := top_first_threshold he
  refine ⟨m,?_⟩
  intro b hb g hf reg
  have z : 0 ≤ topTau b g := by unfold topTau; positivity
  refine le_trans ?_ ((top_first_small hf reg).trans (H b hb))
  have x := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((top_low_degree b g).trans (Shift.degree_low b.h b.S.toSampling reg.estimates)) z)
    (sq_nonneg (N b:ℝ))
  rw [sum_mul,sum_div] at x
  refine le_trans (sum_le_sum ?_) x
  intro p _
  split <;> simp [*,mul_assoc]

def topBand (a : Sample) (f : ℕ → ℕ) : ℕ :=
  ∑ p : ↥(powers a f), if standard a.M < p.val then Sweep.cycles f p.val * p.val else 0

theorem topBand_eq (reg : Sweep.Regular (index a.u) a.M f) :
    (topBand a f:ℝ) = Shift.bandDegree (index a.u) (standard a.M) f := by
  have hM := big_M a.S.toSampling
  have large : 0 < standard a.M := by
    have b := (standard_range hM).1
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow (by decide)] at b
    have mp : 0 < a.M := by omega
    exact (not_lt_of_ge b) (by positivity)
  have sub : (powers a f).filter (fun i => standard a.M < i) ⊆
      Outlier.band (index a.u) (standard a.M) := by
    intro i hi
    obtain ⟨p,g⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨g,Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp p).1).2⟩
  rw [topBand,sum_coe_sort (powers a f)
    (fun k => if standard a.M < k then Sweep.cycles f k * k else 0),← sum_filter,
    Nat.cast_sum,Shift.bandDegree]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset sub ?_)
  · intro k hk
    have h := (mem_filter.mp hk).2
    simp only [Sweep.cycles,if_neg (by omega : k ≠ 1),Nat.cast_mul]
  · intro k hk hn
    have j := (mem_Ico.mp hk).1
    have eq : f k = 0 := by
      by_contra! ne
      apply hn
      rw [mem_filter,powers_iff reg,Sweep.cycles,if_neg (by omega : k ≠ 1)]
      omega
    simp [eq]

#print axioms topFirst_low
#print axioms topBand_eq
end OPAC038.Torus.Iterated.Fitted.Outside

