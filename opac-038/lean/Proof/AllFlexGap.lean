import AllFlexGapCore
import AllIntegralVariableBase

/-! Real gaps and integer band estimates on variable sampling scales. -/
noncomputable section
open Real
namespace OPAC038.Tilt.Flex.Sweep
open OPAC038.Tilt.Sweep

variable (σ : ScaleData) {d n M K u : ℕ} {t : ℝ}

theorem size_bracket (S : Flex.Sampling σ d n M) :
    2^(8*d-3) ≤ M ∧ M ≤ 2^(8*d+2+d/100) :=
  FlexGap.bracket S.big (σ.low d) (σ.high d) S.scaleLower S.scaleUpper

theorem size_lower (S : Flex.Sampling σ d n M) : 2^(8*d-3) ≤ M :=
  (size_bracket σ S).1

theorem cutoffs (S : Flex.Sampling σ d n M) (c : cutoff_range M K) :
    reach d ≤ K ∧ 1000*K ≤ σ.scale d := by
  obtain ⟨a,b⟩ := size_bracket σ S
  obtain ⟨lo,hi⟩ := FlexGap.cutoffs S.big a b c
  exact ⟨lo,hi.trans (σ.low d)⟩

theorem radial (S : Flex.Sampling σ d n M) (c : gap_range M t) : gaps d t := by
  obtain ⟨a,b⟩ := size_bracket σ S
  exact FlexGap.radial S.big a b c

theorem big_M (S : Flex.Sampling σ d n M) : 2^24 ≤ M := by
  have hd := S.big
  exact (Nat.pow_le_pow_right (by decide) (by omega : 24 ≤ 8*d-3)).trans (size_lower σ S)

theorem band_fit (h : 64 ≤ u) (g : gaps (index u) t) (k : reach (index u) ≤ K)
    (top : 1000*K ≤ σ.scale (index u)) :
    2^(index u) ≤ bandIndex t ∧ bandIndex t ≤ σ.scale (index u) ∧
    4*bandIndex t ≤ K ∧ 1/2 ≤ (bandIndex t:ℝ)*t ∧ (bandIndex t:ℝ)*t ≤ 1 := by
  have hd : 64 ≤ index u := by unfold index;omega
  obtain ⟨p,a⟩ := gap_size hd g
  have lo : 2^(index u) ≤ bandIndex t := by
    apply Nat.le_floor
    rw [le_div_iff₀ p]
    push_cast
    exact (mul_le_mul_of_nonneg_right (pow_mono _ (2*index u) (by omega)) p.le).trans g.2
  have le := (le_div_iff₀ p).mp
    (Nat.floor_le (by positivity : 0 ≤ 1/t))
  have hi : (bandIndex t:ℝ)*t ≤ 1 := le
  have up := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (1/t))
  have mid : 1/2 ≤ (bandIndex t:ℝ)*t := by unfold bandIndex;linarith only [a,up]
  have big := (conditions h (radius_fit hd g) k).2.2.1
  have b : (6400:ℝ) ≤ K*t := by
    linarith only [big,mul_le_mul_of_nonneg_left (add_one_le_exp (-t))
      (Nat.cast_nonneg (α:=ℝ) K)]
  have c : 4*(bandIndex t:ℝ) ≤ K := by
    apply le_of_mul_le_mul_right _ p
    linarith only [b,hi]
  have ci : 4*bandIndex t ≤ K := by exact_mod_cast c
  exact ⟨lo,by omega,ci,mid,hi⟩

#check @size_bracket
#print axioms size_bracket
#print axioms cutoffs
#print axioms radial
#print axioms big_M
#print axioms band_fit
end OPAC038.Tilt.Flex.Sweep
