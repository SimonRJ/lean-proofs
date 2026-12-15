import AllIntegralVariableSource

/-! Prefix and scalar estimates on a variable tilt scale.
The harmonic cutoff uses an exponent of 17d+3. -/
noncomputable section
open Real Finset
namespace OPAC038.Flex.Torus.Iterated.Fitted.Outside
open OPAC038.Adapt.Torus.Iterated.Fitted.Outside
open OPAC038.Adapt.Shift.Sample
open Tilt Tilt.Sweep WindowLaw
variable (σ : Tilt.ScaleData)
namespace IdealAbel
variable {f : ℕ → ℕ}
theorem unbounded_prefix (a : Adapt.Shift.Sample σ) (hf : Profile (n σ a) f)
    (reg : Tilt.Flex.Admissible σ (index (u σ a)) (M σ a) f) (j : ℕ) :
    |(OPAC038.weight j f : ℝ) - j*(σ.scale (index (u σ a)):ℝ)| ≤
      (σ.scale (index (u σ a)):ℝ)*√(j:ℝ)*factor (index (u σ a)) + (j:ℝ)^2 := by
  have nn : 0 ≤ factor (index (u σ a)) := by unfold factor; positivity
  by_cases hz : j = 0
  · simp [hz,OPAC038.weight,OPAC038.total]
  by_cases h : j ≤ Tilt.Flex.width σ (index (u σ a))
  · exact reg.estimates.abel _ (by omega) h
  have l : (n σ a) ≤ Tilt.Flex.width σ (index (u σ a)) := (S σ a).banded.2
  have b : (n σ a) ≤ j := l.trans (le_of_not_ge h)
  have w : OPAC038.weight j f = (n σ a) := by
    rw [← hf.2.2]
    unfold OPAC038.weight
    exact Divisor.extend _ b (by intro k hk; rw [hf.2.1 k hk,mul_zero])
  have ul : (σ.scale (index (u σ a)):ℝ) ≤ j := by
    have p : 0 < σ.scale (index (u σ a)) := σ.pos _
    exact_mod_cast le_trans (by unfold Tilt.Flex.width; nlinarith : σ.scale (index (u σ a)) ≤ Tilt.Flex.width σ (index (u σ a)))
      (le_of_not_ge h)
  have v : (OPAC038.weight j f:ℝ) ≤ j := by rw [w];exact_mod_cast b
  have jp : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have r : |(OPAC038.weight j f : ℝ) - j*(σ.scale (index (u σ a)):ℝ)| ≤ (j:ℝ)^2 := by
    rw [abs_le]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left ul (Nat.cast_nonneg (α:=ℝ) j),
        Nat.cast_nonneg (α:=ℝ) (OPAC038.weight j f)]
    · nlinarith only [v,jp,show 0 ≤ (j:ℝ)*σ.scale (index (u σ a)) by positivity]
  exact r.trans (le_add_of_nonneg_left (by positivity))


end IdealAbel
namespace LaterAbel
open OPAC038.Torus.Iterated.Fitted.Outside.LaterAbel
variable {a : Adapt.Shift.Sample σ} {f : ℕ → ℕ}
theorem prefix_upper (reg : Tilt.Flex.Admissible σ (index (u σ a)) (M σ a) f)
    (j : ℕ) (hj : j ≤ Tilt.Flex.Moments.cutoff σ (index (u σ a))) :
    (∑ k ∈ range j, ((k:ℝ)+1) * f (k+1)) ≤
      ∑ k ∈ range j, avg ((2:ℝ)^(index (u σ a))) (M σ a) k := by
  by_cases h : j = 0
  · simp [h]
  let H := 2^(index (u σ a))
  have hc : H ≤ Tilt.Flex.Moments.cutoff σ (index (u σ a)) := by
    have y : H ≤ σ.scale (index (u σ a)) := (Nat.pow_le_pow_right (by decide)
      (by omega : index (u σ a) ≤ 8*index (u σ a))).trans (σ.low _)
    exact y.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 82+48*index (u σ a)))
  have z := Tilt.Flex.Moments.low_mass σ (S σ a).big reg.estimates (le_max_right j H)
    ((max_le hj hc).trans (Tilt.Flex.Moments.range_cut σ (S σ a).big).2)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left j H))
    (fun k _ _ => by positivity)).trans ?_
  rw [← Tilt.weight_eq]
  have ul : 2*σ.scale (index (u σ a)) ≤ 10*(M σ a) := by have := (S σ a).scaleLower; omega
  have v := z.trans (Nat.mul_le_mul ul (show max j H ≤ j+H from max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
  have w : 0 ∈ range j := mem_range.mpr (by omega)
  simp only [avg, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_ite_eq', w, if_true]
  refine ((Nat.cast_le (α:=ℝ)).mpr v).trans_eq ?_
  unfold H
  push_cast
  ring


end LaterAbel
theorem scalar_mass {a : Adapt.Shift.Sample σ} {f : ℕ → ℕ}
    (reg : Tilt.Flex.Admissible σ (index (u σ a)) (M σ a) f) :
    let s := fittedSource σ a f
    ∑ k, (s.multiplicity k:ℝ) ≤ 13000 * ((M σ a):ℝ) * (Saddle.T (M σ a))^2 := by
  let d := index (u σ a)
  let K := Tilt.Flex.Moments.cutoff σ d
  have hv : K ≤ 2^(17*d+3) := by
    refine (Tilt.Flex.Moments.range_cut σ (S σ a).big).2.trans ?_
    unfold Tilt.Flex.width
    refine (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (σ.high d) 2)).trans ?_
    rw [← pow_mul,mul_comm,show 8=(2:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v := sum_le_sum_of_subset_of_nonneg (range_mono hv)
    (f:=fun i : ℕ => 1/((i:ℝ)+1)) (fun _ _ _ => by positivity)
  have z := v.trans (TailTest.doubling (17*d+3))
  push_cast at z
  have hn : ∑ k ∈ range K, 1/((k:ℝ)+1) ≤ 20 * Saddle.T (M σ a) := by
    have y : (d:ℝ) ≤ Saddle.T (M σ a) := Adapt.TailTest.index_le σ (S σ a)
    linarith only [z,y,large σ a]
  have sub : powers σ a f ⊆ Ico 1 (K+1) := by
    intro k hk
    have h := mem_Icc.mp (mem_filter.mp hk).1
    exact mem_Ico.mpr ⟨h.1,Nat.lt_succ_of_le h.2⟩
  apply (sum_attach (powers σ a f) (fun k => (Sweep.cycles f k:ℝ))).trans_le
  refine (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => Nat.cast_nonneg _)).trans ?_
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have q := gap_cutoff σ a
  have upper := mul_le_mul q hn
    (sum_nonneg (fun _ _ => by positivity)) ((Nat.cast_nonneg _).trans q)
  refine le_trans ?_ (upper.trans_eq (by ring))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have a1 := reg.estimates.cap (i+1)
  push_cast at a1
  rw [add_comm 1 i,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (i:ℝ)+1))
    (a1.trans_eq ?_)
  · exact_mod_cast (show cycles f (i+1) ≤ f (i+1) by unfold cycles; split <;> omega)
  · unfold Tilt.Flex.Moments.cutoff Tilt.factor
    push_cast
    ring


#print axioms IdealAbel.unbounded_prefix
#print axioms LaterAbel.prefix_upper
#print axioms scalar_mass
end OPAC038.Flex.Torus.Iterated.Fitted.Outside
