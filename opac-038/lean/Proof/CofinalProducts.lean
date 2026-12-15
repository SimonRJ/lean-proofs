import CofinalLayout
import ReferenceNodes
import BlockGrowth

/-!
Cofinal angular product bounds and an admissible multiplicity sequence.
The final implication records precisely where the chart estimates are used.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Growth
open Sweep Layout WindowLaw
variable {u n M : ℕ} {t : List ℕ}

structure Heights (M : ℕ) (t : List ℕ) where
  H : ℕ
  rest : List (ℕ × ℕ)
  shape : counts rest = t
  sorted : (expand rest).Pairwise (· ≥ ·)
  next : 1 < H
  later : ∀ i ∈ expand rest, 1 < i ∧ i < H
  high : 2*(H+2^firstIndex M) ≤ M*M.sqrt

/-- A witness for nonemptiness of the combinatorial constraints.
    The saddle heights in the analytic argument have to be chosen separately. -/
def stairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | i::l => (i,l.length+2)::stairs l

theorem stairs_spec (l : List ℕ) : counts (stairs l) = l ∧
    (expand (stairs l)).Pairwise (· ≥ ·) ∧
    ∀ i ∈ expand (stairs l), 1 < i ∧ i < l.length+2 := by
  induction l with
  | nil => simp [stairs,counts,expand]
  | cons m l ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [stairs,expand]
    refine ⟨by simp [counts] at a ⊢;exact a, List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (.inr le_rfl),b,?_⟩,?_⟩
    · intro i hi j hj
      rw [(List.mem_replicate.mp hi).2]
      exact (c j hj).2.le
    · intro i hi
      rw [List.length_cons]
      rcases List.mem_append.mp hi with w|w
      · rw [(List.mem_replicate.mp w).2];omega
      · have := c i w;omega

def staircase (big : 2^24 ≤ M) (g : Recipe M t) : Heights M t where
  H := t.length+2
  rest := stairs t
  shape := (stairs_spec t).1
  sorted := (stairs_spec t).2.1
  next := by omega
  later := (stairs_spec t).2.2
  high := by
    have b := g.upper
    have a := List.length_le_sum_of_one_le t g.pos
    have j := Nat.le_self_pow (by decide : 2 ≠ 0) (2^firstIndex M+second M+t.sum)
    have sm : 4 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
    have v := Nat.mul_le_mul_left M sm
    omega

def plan (g : Recipe M t) (Y : Heights M t) : Plan M where
  k := firstIndex M
  b := second M
  H := Y.H
  rest := Y.rest
  odd := by unfold second nextOdd;omega
  sorted := Y.sorted
  next := Y.next
  later := Y.later
  high := Y.high
  lower := by rw [lengthOf,lengths,Y.shape,← sq];exact g.lower
  upper := by rw [lengthOf,lengths,Y.shape,← sq];have := g.upper;omega

theorem fitted (S : Sampling (index u) n M) (g : Recipe M t) (Y : Heights M t) :
    ∃ x y, Built n (plan g Y) x y ∧
      (plan g Y).ks = 2^firstIndex M :: second M :: t ∧
      0 < rank ((plan g Y).row x y) ∧
      200*(rank ((plan g Y).row x y))^2 ≤ 129*M := by
  obtain ⟨x,y,h⟩ := build S (plan g Y)
  have c : (plan g Y).ks = 2^firstIndex M :: second M :: t := by simp [Plan.ks,plan,Y.shape]
  have r := h.len.symm
  rw [c,List.sum_cons,List.sum_cons,← Nat.add_assoc] at r
  refine ⟨x,y,h,c,?_,?_⟩
  · rw [r];positivity
  · rw [r];exact g.upper

end Growth

namespace Sweep
open Growth Singletons Layout WindowLaw Torus.Dominance Reduction

structure Regular (d M : ℕ) (f : ℕ → ℕ) : Prop where
  singleton : 1 ≤ f 1 ∧ f 1 ≤ cut M
  estimates : Estimates d f
  paid : Paid M f
  product : Pairs.ProductBound M f

variable {u n M : ℕ} {f : ℕ → ℕ}

theorem regular (h : 64 ≤ u) (S : Sampling (index u) n M)
    (prof : Profile n f) (e : eligible (index u) M f = true) : Regular (index u) M f := by
  simp only [eligible,Singletons.window,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at e
  have hp := paid h S prof e.2
  exact ⟨e.1,estimates S f prof (Bool.or_eq_false_iff.mp e.2).1,hp,
    Pairs.product_bound h S hp⟩

/-- The choice of a row precedes the profile quantifier. Heights are free
    subject to the exact ordering and room constraints. No contour is assumed
    to exist and no sign is inferred. -/
theorem cofinal_products (B : ℕ) :
    ∃ u n M t, B ≤ n ∧ 4096 ≤ u ∧ Joint (index u) n M ∧ ∃ g : Recipe M t,
      Nonempty (Heights M t) ∧
      ∀ Y : Heights M t, ∃ x y, Built n (plan g Y) x y ∧
        (plan g Y).ks = 2^firstIndex M :: second M :: t ∧ 0 < rank ((plan g Y).row x y) ∧
        200*(rank ((plan g Y).row x y))^2 ≤ 129*M ∧
        534*p n ≤ 1000*((columns n).filter (eligible (index u) M)).length ∧
        ∀ f ∈ columns n, eligible (index u) M f = true → Regular (index u) M f := by
  obtain ⟨u,n,M,h,hu,b,S⟩ := cofinal_joint B 4096
  obtain ⟨t,g⟩ := recipe hu S.toSampling
  refine ⟨u,n,M,t,b,hu,S,g,⟨staircase (big_M S.toSampling) g⟩,?_⟩
  intro Y
  obtain ⟨x,y,d,k,r,w⟩ := fitted S.toSampling g Y
  exact ⟨x,y,d,k,r,w,eligible_mass S,
    fun f hf e => regular h S.toSampling ((mem_columns n f).mp hf) e⟩

end Sweep

namespace Sweep
open Growth Singletons Layout WindowLaw Torus.Dominance Reduction
variable {u n M : ℕ}

/-- The selected profiles already carry the full product inequality.
    Constructing the actual charts and bounding their integrals is open. -/
theorem assemble (h : 64 ≤ u) (S : Joint (index u) n M) (P : Plan M)
    {x y : ℕ} (R : Built n P x y)
    (proof : ∀ f, Profile n f → Regular (index u) M f → Controlled n (P.row x y) P.ks f) :
    Coverage n M (P.row x y) P.ks (reject (index u)) := by
  refine ⟨S.large,S.lowerSquare,S.upperSquare,R.valid,R.last,R.len,R.same,
    R.lower,R.upper,?_,?_⟩
  · have := S.both; omega
  · intro f prof w a
    exact proof f prof (regular h S.toSampling prof (by simp [eligible,w,a]))

theorem cofinal_of_charts
    (charts : ∃ u₀, ∀ u n M, u₀ ≤ u → Joint (index u) n M →
      ∀ t (g : Recipe M t), ∃ Y : Heights M t, ∀ x y, Built n (plan g Y) x y →
        ∀ f, Profile n f → Regular (index u) M f →
          Controlled n ((plan g Y).row x y) (plan g Y).ks f) :
    CofinalCoverage := by
  obtain ⟨u₀,control⟩ := charts
  intro B
  obtain ⟨u,n,M,h,hu,b,S⟩ := cofinal_joint B (4096+u₀)
  obtain ⟨t,g⟩ := recipe (by omega : 4096 ≤ u) S.toSampling
  obtain ⟨Y,w⟩ := control u n M (by omega) S t g
  obtain ⟨x,y,a,_,_,_⟩ := fitted S.toSampling g Y
  exact ⟨n,M,(plan g Y).row x y,(plan g Y).ks,reject (index u),b,
    assemble h S _ a (w x y a)⟩

end Sweep

end OPAC038.Tilt
