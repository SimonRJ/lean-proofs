import CycleWeights
import FermionLower
import VirtualCycles

/-!
# Second moment under the exact cycle-index weights
For every exponent pair, including repeated and negative exponents,
the moment satisfies a finite lowering recurrence.
-/
noncomputable section
namespace OPAC038.Fermion
open FrobeniusPoly CycleWeights SignCharacter Finset
variable {r n k : ℕ}

theorem insert_cycle (r : ℕ) (hk : 1 ≤ k) (kn : k ≤ n)
    {f : ProfileFn} (hf : Profile (n-k) f) :
    allCycles r n (CycleWeights.add k f) = allCycles r (n-k) f * powers r k := by
  classical
  have g : Profile n (CycleWeights.add k f) := by
    have h := mem_image_of_mem (CycleWeights.add k) (CycleWeights.mem.mpr hf)
    rw [← inserted hk kn] at h
    exact CycleWeights.mem.mp (mem_filter.mp h).1
  have eq : expand n (CycleWeights.add k f) = expand (n-k) f + {k} := by
    apply Multiset.ext.mpr
    intro i
    rw [Multiset.count_add,count_of_profile g,count_of_profile hf]
    by_cases e : i=k <;> simp [CycleWeights.add,Singletons.put,e]
  rw [Virtual.by_profile,Virtual.by_profile,eq,Multiset.map_add,Multiset.prod_add]
  simp

def coeff (n : ℕ) (x : E r) (f : ProfileFn) : ℚ :=
  ((vandermonde r * allCycles r n f) x : ℤ)

def gram (n : ℕ) (x y : E r) := avg n fun f => coeff n x f * coeff n y f

theorem coeff_add (x : E r) (hk : 1 ≤ k) (kn : k ≤ n)
    {f : ProfileFn} (hf : Profile (n-k) f) :
    coeff n x (CycleWeights.add k f) = ∑ i, coeff (n-k) (lower x i k) f := by
  simp only [coeff,insert_cycle r hk kn hf,← mul_assoc,lowering,Int.cast_sum]

theorem gram_zero (x y : E r) : gram 0 x y =
    (vandermonde r x : ℚ) * (vandermonde r y : ℚ) := by
  have h : rows 0 = {fun _ => 0} := by
    ext f
    rw [CycleWeights.mem,mem_singleton]
    constructor
    · intro p
      funext i
      cases i with
      | zero => exact p.1
      | succ i => exact p.2.1 _ (by omega)
    · rintro rfl; exact ⟨rfl,fun _ _ => rfl,rfl⟩
  simp [gram,avg,h,cost,coeff,allCycles]

theorem gram_rec (n : ℕ) (x y : E r) :
    n * gram n x y = ∑ k ∈ Icc 1 n, ∑ i, ∑ j,
      gram (n-k) (lower x i k) (lower y j k) := by
  rw [gram,derivative]
  apply sum_congr rfl
  intro k hk
  obtain ⟨kp,kn⟩ := mem_Icc.mp hk
  unfold avg
  have e (f : ProfileFn) (hf : f ∈ rows (n-k)) :
      coeff n x (CycleWeights.add k f) * coeff n y (CycleWeights.add k f) /
        (cost (n-k) f : ℚ) =
      ∑ i, ∑ j, coeff (n-k) (lower x i k) f * coeff (n-k) (lower y j k) f /
        (cost (n-k) f : ℚ) := by
    rw [coeff_add x kp kn (CycleWeights.mem.mp hf),coeff_add y kp kn (CycleWeights.mem.mp hf),
      sum_mul]
    simp_rw [mul_sum,div_eq_mul_inv,sum_mul]
  rw [sum_congr rfl e,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  rfl

#print axioms gram_rec
end OPAC038.Fermion
