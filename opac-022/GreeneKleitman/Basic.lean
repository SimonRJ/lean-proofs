module

public import Mathlib.Tactic

@[expose] public section

/-!
# OPAC-021/022: generalized Greene–Kleitman duality

Skeleton definitions for Frank Y. Lu, *A Generalization of the
Greene–Kleitman Duality Theorem*, arXiv:2101.11078, Theorem 2.1 and
Corollary 7.1 (localized Greene's theorem).

## Design choice: reindexing by `h`

Lu's data (§2) is a poset `P` on elements `e₁, …, eₙ`, a bijection
`h : P → {1, …, n}`, and a relation `C_P` satisfying

1. `x < y` in `P` and `h x < h y` imply `(x, y) ∈ C_P`;
2. `(x, y) ∈ C_P` implies `h x < h y`;
3. `C_P` is transitive.

We reindex the elements by `h` once and for all: the element in
position `i` (0-based) is `h⁻¹ (i + 1)`, so elements are `Fin n`,
`h` becomes the identity, and condition 2 becomes `C i j → i < j`
in the natural order on `Fin n`.  This eliminates the bijection
from every subsequent definition; recovering Lu's formulation for a
general `h` is just transport along the reindexing, and the two
corollaries are obtained from the constructors `localizedData` and
`classicalData` below.

The poset order is stored as an explicit strict relation `lt` with
irreflexivity and transitivity axioms, rather than a `PartialOrder
(Fin n)` instance argument: `Fin n` already carries its natural
order (which is `h`), and a second, competing `≤`/`<` on the same
type would make every statement ambiguous.  Lu only ever uses the
strict order (`asc` counts `sⱼ < sⱼ₊₁`; `desc` uses `sᵢ ≮ sⱼ`), so
no reflexive closure is needed.  Irreflexivity + transitivity give
asymmetry, i.e. a strict partial order.

`A'` and `D'` are defined as `sSup` of the set of achievable sums.
The empty family shows `0` is achievable and (TODO) `asc S ≤
S.length ≤ n` bounds the set by `k * n`, so the `sSup` is a genuine
maximum; the boundedness/nonemptiness lemmas, and a characterisation
of `A'`/`D'` as attained maxima, are the first TODOs before the
proof proper.  An alternative is a `Finset.sup` over an explicit
finite type of families; see the README.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

/-- The data of Lu §2, reindexed by `h`: a strict partial order `lt`
on `Fin n` (the poset `P`, transported along `h⁻¹`) and a transitive
relation `C` with `C i j → i < j` and `i < j → lt i j → C i j`
(Lu's conditions (2), (3) and (1) respectively). -/
structure GreeneData (n : ℕ) where
  /-- The strict poset order on the reindexed elements. -/
  lt : Fin n → Fin n → Prop
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  /-- Lu's relation `C_P`, transported along `h⁻¹`. -/
  C : Fin n → Fin n → Prop
  C_trans : ∀ {x y z}, C x y → C y z → C x z
  /-- Lu's condition (2): `C` refines the `h`-order. -/
  C_lt_index : ∀ {i j}, C i j → i < j
  /-- Lu's condition (1): `C` contains `P ∩ h`-order. -/
  lt_C : ∀ {i j}, i < j → lt i j → C i j

namespace GreeneData

variable {n : ℕ} (D : GreeneData n)

/-- Asymmetry of the strict poset order, from irreflexivity and
transitivity. -/
theorem lt_asymm {x y : Fin n} (hxy : D.lt x y) (hyx : D.lt y x) : False :=
  D.lt_irrefl x (D.lt_trans hxy hyx)

/-- A sequence is *adjacentable* (Lu §2) if consecutive terms are
related by `C`.  Distinctness is imposed separately where Lu
requires it. -/
def Adjacentable (S : List (Fin n)) : Prop :=
  S.IsChain D.C

/-- A sequence is *`h`-ordered* (Lu §2) if consecutive terms increase
in the `h`-order, i.e. in the natural order on `Fin n` after
reindexing. -/
def HOrdered (_D : GreeneData n) (S : List (Fin n)) : Prop :=
  S.IsChain (· < ·)

/-- Adjacentable sequences are `h`-ordered (Lu §2). -/
theorem Adjacentable.hOrdered {S : List (Fin n)} (hS : D.Adjacentable S) :
    D.HOrdered S :=
  hS.imp fun _ _ h => D.C_lt_index h

/-- `asc S` (Lu §2): `0` if `S` is empty, else one plus the number
of indices `j` with `sⱼ < sⱼ₊₁` in the poset order. -/
noncomputable def asc : List (Fin n) → ℕ
  | [] => 0
  | [_] => 1
  | x :: y :: rest => (if D.lt x y then 1 else 0) + asc (y :: rest)

@[simp] theorem asc_nil : D.asc [] = 0 := rfl

@[simp] theorem asc_singleton (x : Fin n) : D.asc [x] = 1 := rfl

/-- A list is a *descending subsequence* in Lu's sense if no earlier
term is `<` a later term in the poset order. -/
def IsDesc (T : List (Fin n)) : Prop :=
  T.Pairwise fun x y => ¬ D.lt x y

/-- `desc S` (Lu §2): the length of the longest subsequence of `S`
in which no earlier term is `<` a later term.  Defined as a
`Finset.sup` over the (finitely many) sublists of `S`; the empty
sublist always qualifies, so this is a genuine maximum. -/
noncomputable def desc (S : List (Fin n)) : ℕ :=
  (S.sublists.toFinset.filter D.IsDesc).sup List.length

@[simp] theorem desc_nil : D.desc [] = 0 := by
  simp [desc, IsDesc]

/-- Two sequences are *semi-overlapping* (Lu §2) if some term of the
second is `C`-related to a term of the first and some term of the
first is `C`-related to a term of the second. -/
def SemiOverlapping (S T : List (Fin n)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, ∃ c ∈ S, ∃ d ∈ T, D.C b a ∧ D.C c d

theorem SemiOverlapping.symm {S T : List (Fin n)}
    (h : D.SemiOverlapping S T) : D.SemiOverlapping T S := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h₁, h₂⟩ := h
  exact ⟨d, hd, c, hc, b, hb, a, ha, h₂, h₁⟩

/-- `A'_k` (Lu §2): the maximum, over `k` pairwise disjoint
adjacentable sequences of distinct elements, of the sum of their
`asc` values.  See the module docstring for the `sSup` design and
its outstanding boundedness/attainment lemmas. -/
noncomputable def A' (k : ℕ) : ℕ :=
  sSup {m | ∃ S : Fin k → List (Fin n),
    (∀ i, D.Adjacentable (S i) ∧ (S i).Nodup) ∧
    (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
    m = ∑ i, D.asc (S i)}

/-- `D'_k` (Lu §2): the maximum, over `k` pairwise disjoint
`h`-ordered sequences of distinct elements, no two semi-overlapping,
of the sum of their `desc` values. -/
noncomputable def D' (k : ℕ) : ℕ :=
  sSup {m | ∃ S : Fin k → List (Fin n),
    (∀ i, D.HOrdered (S i) ∧ (S i).Nodup) ∧
    (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
    (∀ i j, i ≠ j → ¬ D.SemiOverlapping (S i) (S j)) ∧
    m = ∑ i, D.desc (S i)}

/-- The parts `λₖ₊₁ = A'_{k+1} - A'_k` of Lu's Theorem 2.1, indexed
from `0`.  That these form a partition of `n` is part of the
theorem, not of the definition. -/
noncomputable def lam (k : ℕ) : ℕ :=
  D.A' (k + 1) - D.A' k

/-- The parts `μₖ₊₁ = D'_{k+1} - D'_k` of Lu's Theorem 2.1, indexed
from `0`. -/
noncomputable def mu (k : ℕ) : ℕ :=
  D.D' (k + 1) - D.D' k

end GreeneData

/-- Provisional conjugacy predicate for sequences indexed from `0`:
`mu k = #{i < n | k < lam i}`.  The bound `i < n` is legitimate
only once `lam i = 0` for `i ≥ n` is known; the final statement of
Theorem 2.1 must additionally assert that `lam` and `mu` are
weakly decreasing with sum `n` (i.e. partitions of `n`), which this
predicate alone does not.  Coordinator decision: keep this
sequence-level formulation, or move to Mathlib's `Nat.Partition`
with an explicit conjugate-partition construction. -/
def IsConjugate {n : ℕ} (lam mu : ℕ → ℕ) : Prop :=
  ∀ k, mu k = ((Finset.range n).filter fun i => k < lam i).card

/-- The data for Corollary 7.1 (localized Greene), after reindexing
by `h = σ⁻¹`: the element in position `i` is `σ i`, the poset is
the natural order on values, so `lt i j ↔ σ i < σ j`, and `C` is
the full `h`-order `i < j`.  No bijectivity of `σ` is needed for
the data to satisfy Lu's conditions; it will be needed for the
conclusion (the parts sum to `n`). -/
def localizedData {n : ℕ} (σ : Fin n → Fin n) : GreeneData n where
  lt i j := σ i < σ j
  lt_irrefl _ := lt_irrefl _
  lt_trans := fun h₁ h₂ => lt_trans h₁ h₂
  C i j := i < j
  C_trans := fun h₁ h₂ => lt_trans h₁ h₂
  C_lt_index h := h
  lt_C h _ := h

/-- The data for the classical Greene–Kleitman theorem (Lu's
Corollary 7.2), after reindexing by a linear extension `h`: `C` is
the poset order itself.  The hypothesis `hlin` is exactly that `h`
is a linear extension, in reindexed form. -/
def classicalData {n : ℕ} (lt : Fin n → Fin n → Prop)
    (lt_irrefl : ∀ x, ¬ lt x x)
    (lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hlin : ∀ i j, lt i j → i < j) : GreeneData n where
  lt := lt
  lt_irrefl := lt_irrefl
  lt_trans := lt_trans
  C := lt
  C_trans := lt_trans
  C_lt_index h := hlin _ _ h
  lt_C _ h := h

end GreeneKleitman
