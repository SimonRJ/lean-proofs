import CofinalProfiles

/-!
# Fitting the proposed blocks to the selected degree

Any array of multiplicities and integer heights satisfying Plan has enough
room for the exact binary adjustment. The analytic choice of those data
is still open.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons PartitionTail Reduction
variable {d n M : ℕ}

namespace Layout
open Character EqualBlock WindowLaw Torus.Dominance

/-- Each pair is (multiplicity, height). -/
def expand : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (m,h)::t => List.replicate m h ++ expand t

def counts (t : List (ℕ × ℕ)) := t.map Prod.fst

theorem lengths (t : List (ℕ × ℕ)) : (expand t).length = (counts t).sum := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨m,h⟩
    simp only [expand,List.length_append,List.length_replicate,ih,counts,List.map_cons,
      List.sum_cons]

theorem aligned (t : List (ℕ × ℕ)) (pre : List ℕ) :
    matchesAt (target (pre ++ (expand t ++ [1]))) pre.length (counts t) := by
  induction t generalizing pre with
  | nil => trivial
  | cons p t ih =>
    rcases p with ⟨m,h⟩
    rw [expand,counts,List.map_cons,matchesAt]
    constructor
    · intro i hl hu
      have flatAt (j : ℕ) (lo : pre.length ≤ j) (hi : j < pre.length+m) :
          target (pre ++ ((List.replicate m h ++ expand t) ++ [1])) j = h := by
        rw [target,List.getElem?_append_right lo,List.append_assoc,
          List.getElem?_append_left (by simp; omega),List.getElem?_replicate,
          if_pos (by omega)]
        rfl
      rw [flatAt i hl hu,flatAt pre.length le_rfl (by dsimp only at hu;omega)]
    · simpa only [List.append_assoc,List.length_append,List.length_replicate,counts]
        using ih (pre ++ List.replicate m h)

def lengthOf (k b : ℕ) (t : List (ℕ × ℕ)) := 2^k + b + (expand t).length

structure Plan (M : ℕ) where
  k : ℕ
  b : ℕ
  H : ℕ
  rest : List (ℕ × ℕ)
  odd : b%2 = 1
  sorted : (expand rest).Pairwise (· ≥ ·)
  next : 1 < H
  later : ∀ i ∈ expand rest, 1 < i ∧ i < H
  high : 2*(H+2^k) ≤ M*M.sqrt
  lower : 16*M ≤ 25*(lengthOf k b rest * lengthOf k b rest)
  upper : lengthOf k b rest * lengthOf k b rest ≤ M

def Plan.row (P : Plan M) (x y : ℕ) := Fit.shape (2^P.k) P.b x y (expand P.rest)
def Plan.ks (P : Plan M) := (2^P.k)::P.b::counts P.rest

theorem sum_cap (l : List ℕ) (H : ℕ) (h : ∀ i ∈ l, 1 < i ∧ i < H) :
    l.sum ≤ l.length * H := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := (h i (by simp)).2
    have b := ih (fun j hj => h j (by simp [hj]))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem room (S : Sampling d n M) (P : Plan M) :
    (expand P.rest).sum+1+P.b*P.H+P.b*(2^P.k-1)+2^P.k*(P.H+2^P.k) ≤ n := by
  have tall : 4 ≤ M := by have := S.large; unfold threshold PartitionTail.slack at this;omega
  have sn := S.lowerSquare
  have v := Nat.mul_le_mul_right M tall
  have len : lengthOf P.k P.b P.rest ≤ M.sqrt := Nat.le_sqrt.mpr P.upper
  have b := (Nat.mul_le_mul len P.high).trans
    (show M.sqrt*(M*M.sqrt) ≤ M*M by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.sqrt_le M))
  have c := Nat.mul_le_mul_left P.b (show 2^P.k-1 ≤ 2^P.k from Nat.sub_le _ _)
  have q := sum_cap _ _ P.later
  unfold lengthOf at b
  nlinarith only [sn,v,b,c,q,Nat.zero_le ((expand P.rest).length * 2^P.k),tall]

structure Built (n : ℕ) (P : Plan M) (x y : ℕ) : Prop where
  adjustment : P.H ≤ y ∧ y < P.H+2^P.k
  order : y < x
  valid : Valid n (P.row x y)
  last : (P.row x y).getLast? = some 1
  len : P.ks.sum = rank (P.row x y)
  same : matchesAt (target (P.row x y)) 0 P.ks
  lower : 16*M ≤ 25*(rank (P.row x y)*rank (P.row x y))
  upper : rank (P.row x y)*rank (P.row x y) ≤ M

theorem build (S : Sampling d n M) (P : Plan M) :
    ∃ x y, Built n P x y := by
  obtain ⟨x,y,u,v,w,q,t⟩ := Fit.layout _ _ _ _ P.odd _ P.sorted P.next P.later (room S P)
  have z : rank (P.row x y) = lengthOf P.k P.b P.rest := by
    rw [rank,Plan.row,t,Nat.add_sub_cancel]
    rfl
  refine ⟨x,y,⟨u,v⟩,w,q,List.getLast?_concat,?_,?_,?_,?_⟩
  · rw [z,Plan.ks,lengthOf,List.sum_cons,List.sum_cons,lengths,Nat.add_assoc]
  · simpa only [List.nil_append,List.length_nil,expand,counts,List.map_cons,
      Plan.ks,Plan.row,Fit.shape] using
      aligned ((2^P.k,x)::(P.b,y)::P.rest) []
  · rw [z]; exact P.lower
  · rw [z]; exact P.upper

/-- Exactly the pointwise task after statistical selection. It says
    nothing about sign counts, coefficients or the number of exceptions. -/
def IntegralTask (d n : ℕ) (P : Plan M) (x y : ℕ) : Prop :=
  ∀ f, Profile n f → (1 ≤ f 1 ∧ f 1 ≤ cut M) → Estimates d f →
    Controlled n (P.row x y) P.ks f

theorem assemble (S : Sampling d n M) (P : Plan M) {x y : ℕ}
    (R : Built n P x y) (h : IntegralTask d n P x y) :
    Coverage n M (P.row x y) P.ks (lost d) := by
  refine ⟨S.large,S.lowerSquare,S.upperSquare,R.valid,R.last,R.len,R.same,
    R.lower,R.upper,?_,?_⟩
  · have := S.scarce; omega
  · intro f prof w g
    exact h f prof (of_decide_eq_true w) (estimates S f prof g)

/-- A choice of the geometric plans and control on their regular profiles
    would complete the cofinal argument. This input is open. -/
def UniformIntegralTask : Prop :=
  ∃ d₀ : ℕ, ∀ d n M, d₀ ≤ d → Sampling d n M → ∃ P : Plan M,
    ∀ x y, Built n P x y → IntegralTask d n P x y

theorem cofinal_of_integrals (h : UniformIntegralTask) : CofinalCoverage := by
  obtain ⟨a,ha⟩ := h
  intro B
  let d := 64+a+16*B
  obtain ⟨n,M,S⟩ := sample d (by unfold d;omega)
  obtain ⟨P,u⟩ := ha d n M (by unfold d;omega) S
  obtain ⟨x,y,R⟩ := build S P
  have t := (scale_big S.big).2
  have v := S.banded.1
  have z := Nat.le_self_pow (by decide : 2 ≠ 0) (scale d)
  have b : 16*B ≤ d := by unfold d;omega
  exact ⟨n,M,P.row x y,P.ks,lost d,by omega,assemble S P R (u x y R)⟩

theorem consequence (h : UniformIntegralTask) : ¬EventualMaximum :=
  Torus.Dominance.consequence (cofinal_of_integrals h)

end Layout

end OPAC038.Tilt
