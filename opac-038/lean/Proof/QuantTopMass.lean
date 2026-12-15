import FittedConstruction

/-! The low and high masses are taken over the same active power labels
as the actual finite-source gradient. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}


def topMass (a : Sample) (f : ℕ → ℕ) (p : ↥(powers a f)) : ℝ :=
  (Sweep.cycles f p.val:ℝ) * ((p.val:ℝ)*topTau a f)^2/(N a:ℝ)^2

theorem topMass_pos (p : ↥(powers a f)) : 0 ≤ topMass a f p := by
  unfold topMass
  positivity

theorem topMass_eq (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (p : ↥(powers a f)) :
    topMass a f p = (p.val:ℝ)^2 * Sweep.cycles f p.val / topMoment a f := by
  have n : (0:ℝ) < N a := by
    have h := a.all_large (k:=Saddle.startBlock a.M) List.mem_cons_self
    exact_mod_cast (show 0 < Saddle.startBlock a.M by omega)
  have d := topMoment_pos hf reg
  rw [topMass,topTau,mul_pow,div_pow,sq_sqrt d.le]
  field_simp
  <;> ring

theorem topMass_high (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    ∑ p : ↥(powers a f), (if standard a.M < p.val then topMass a f p else 0) = 1 := by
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
  have aux : (∑ k ∈ (powers a f).filter (fun i => standard a.M < i),
      (k:ℝ)^2 * Sweep.cycles f k) = topMoment a f := by
    rw [topMoment_sum]
    refine Eq.trans (sum_congr rfl ?_) (sum_subset sub ?_)
    · intro k hk
      have h := (mem_filter.mp hk).2
      simp only [Sweep.cycles,if_neg (by omega : k ≠ 1)]
    · intro k hk hn
      have j := (mem_Ico.mp hk).1
      have eq : f k = 0 := by
        by_contra! ne
        apply hn
        rw [mem_filter,powers_iff reg,Sweep.cycles,if_neg (by omega : k ≠ 1)]
        omega
      simp [eq]
  simp_rw [topMass_eq hf reg]
  rw [sum_coe_sort (powers a f) (fun k => if standard a.M < k then
    (k:ℝ)^2 * Sweep.cycles f k / topMoment a f else 0)]
  rw [← sum_filter,← sum_div,aux,div_self (topMoment_pos hf reg).ne']

theorem active_degree (hf : Profile a.n f) :
    ∑ p : ↥(powers a f), (p.val:ℝ)*Sweep.cycles f p.val ≤ (a.n:ℝ) := by
  have w (n : ℕ) : ∑ k ∈ Icc 1 n, k*f k = OPAC038.weight n f := by
    induction n with
    | zero => simp [OPAC038.weight,total]
    | succ n ih =>
      rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by ext x; simp; omega,
        sum_insert (by simp),add_comm,ih]
      rfl
  have sub : powers a f ⊆ Icc 1 a.n := by
    intro k hk
    have ck := (mem_filter.mp hk).2
    apply mem_Icc.mpr
    refine ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,?_⟩
    by_contra! big
    simp [Sweep.cycles,hf.2.1 k big] at ck
  have z : ∑ k ∈ powers a f, k*Sweep.cycles f k ≤ a.n :=
    calc
      _ ≤ ∑ k ∈ powers a f, k*f k := sum_le_sum fun k _ =>
        Nat.mul_le_mul_left _ (by unfold Sweep.cycles; split <;> omega)
      _ ≤ ∑ k ∈ Icc 1 a.n, k*f k := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := (w _).trans hf.2.2
  rw [sum_coe_sort (powers a f) (fun k => (k:ℝ)*Sweep.cycles f k)]
  exact_mod_cast z

theorem standard_small {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → (standard a.M:ℝ) ≤ ε * a.M := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε^10)
  refine ⟨m,?_⟩
  intro b h
  have mp : 0 < (b.M:ℝ) := by
    exact_mod_cast (show 0 < b.M by have := big_M b.S.toSampling; omega)
  have d : 1 ≤ (b.M:ℝ)*ε^10 := (div_le_iff₀ (by positivity)).mp
    (hm.le.trans (Nat.cast_le.mpr h))
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
  calc
    _ ≤ (b.M:ℝ)^9 := by exact_mod_cast (standard_range (big_M b.S.toSampling)).2
    _ ≤ (b.M:ℝ)^9 * ((b.M:ℝ)*ε^10) := le_mul_of_one_le_right (by positivity) d
    _ = _ := by ring

theorem topMass_low {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∑ p : ↥(powers a f), (if standard a.M < p.val then (0:ℝ) else topMass a f p) ≤ ε := by
  obtain ⟨m,h⟩ := standard_small (show 0 < ε/524288 by positivity)
  refine ⟨m,?_⟩
  intro b hm g hf reg
  have mp : 1 ≤ (b.M:ℝ) := by exact_mod_cast (show 1 ≤ b.M by have := big_M b.S.toSampling;omega)
  have dn : (b.n:ℝ) ≤ 2*(b.M:ℝ)^2 := by
    have w : (b.n:ℝ) ≤ (b.M:ℝ)*b.M+b.M := by exact_mod_cast b.S.toSampling.upperSquare
    nlinarith only [w,mp]
  have pos := topMoment_pos hf reg
  calc
    _ ≤ ∑ p : ↥(powers b g), (standard b.M:ℝ)*((p.val:ℝ)*Sweep.cycles g p.val) / topMoment b g := by
      apply sum_le_sum
      intro p _
      split
      · positivity
      · rename_i j
        rw [topMass_eq hf reg]
        apply div_le_div_of_nonneg_right _ pos.le
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp j)) (by positivity)
    _ ≤ (standard b.M:ℝ)*(b.n:ℝ)/topMoment b g := by
      rw [← sum_div,← Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (active_degree hf) (by positivity)) pos.le
    _ ≤ ε := by
      rw [div_le_iff₀ pos]
      refine (mul_le_mul (h b hm) dn (by positivity) (by positivity)).trans ?_
      exact le_trans (by ring_nf; exact le_rfl :
        ε/524288 * (b.M:ℝ) * (2*(b.M:ℝ)^2) ≤ ε*((b.M:ℝ)^3/262144))
        (mul_le_mul_of_nonneg_left (topMoment_bounds hf reg).1 he.le)

#print axioms topMass_high
#print axioms topMass_low
#print axioms active_degree
end OPAC038.Torus.Iterated.Fitted.Outside

