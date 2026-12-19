module

public import Mathlib.Tactic

@[expose] public section

/-!
# Stanley-06: a Cohen–Macaulay complex that is not partitionable

Definitions for the formalisation of Duval–Goeckner–Klivans–Martin,
*A non-partitionable Cohen–Macaulay simplicial complex* (arXiv:1504.04279),
which disproves Stanley's Partitionability Conjecture (Stanley problem 6):
every Cohen–Macaulay simplicial complex is partitionable.

Following the paper (§2.2), Cohen–Macaulayness is taken in Reisner's
homological form: for every face `σ`, the reduced integral homology of
`link σ` vanishes in degrees below `dim (link σ)`.  Reduced homology
vanishing is stated concretely: every cycle is a boundary, for the
augmented simplicial chain complex over `ℤ`.
-/

namespace Stanley06

variable {V : Type*} [DecidableEq V] [LinearOrder V] [Fintype V]

/-- A finite abstract simplicial complex on vertex type `V`, given by its
finset of faces.  The empty face is required to be present (the void
complex is excluded, as in the paper's complexes). -/
structure Complex (V : Type*) [DecidableEq V] where
  faces : Finset (Finset V)
  empty_mem : ∅ ∈ faces
  downward : ∀ {σ τ : Finset V}, σ ∈ faces → τ ⊆ σ → τ ∈ faces

namespace Complex

variable (Δ : Complex V)

/-- A facet is a maximal face. -/
def IsFacet (F : Finset V) : Prop :=
  F ∈ Δ.faces ∧ ∀ G ∈ Δ.faces, F ⊆ G → G = F

/-- A complex is pure if all facets have the same cardinality. -/
def Pure : Prop :=
  ∀ F G : Finset V, Δ.IsFacet F → Δ.IsFacet G → F.card = G.card

/-- The link of a face `σ`: faces disjoint from `σ` whose union with `σ`
is a face.  (Defined for any `σ`; for `σ ∉ Δ` this is not used.) -/
def link (σ : Finset V) (hσ : σ ∈ Δ.faces) : Complex V where
  faces := Δ.faces.filter (fun τ => Disjoint τ σ ∧ τ ∪ σ ∈ Δ.faces)
  empty_mem := by
    simp only [Finset.mem_filter]
    exact ⟨Δ.empty_mem, Finset.disjoint_empty_left σ, by simpa using hσ⟩
  downward := by
    intro τ ρ hτ hρτ
    simp only [Finset.mem_filter] at hτ ⊢
    refine ⟨Δ.downward hτ.1 hρτ, hτ.2.1.mono_left hρτ, Δ.downward hτ.2.2 ?_⟩
    exact Finset.union_subset_union hρτ (Finset.Subset.refl σ)

omit [LinearOrder V] [Fintype V] in
@[simp] theorem mem_link {σ τ : Finset V} (hσ : σ ∈ Δ.faces) :
    τ ∈ (Δ.link σ hσ).faces ↔ τ ∈ Δ.faces ∧ Disjoint τ σ ∧ τ ∪ σ ∈ Δ.faces := by
  simp [link]

/-- Dimension of a complex: one less than the largest face cardinality,
as an integer (so the complex `{∅}` has dimension `-1`). -/
def dim : ℤ :=
  ((Δ.faces.sup Finset.card : ℕ) : ℤ) - 1

/-- Faces of a given cardinality, as a finset. -/
def facesOfCard (n : ℕ) : Finset (Finset V) :=
  Δ.faces.filter (fun σ => σ.card = n)

omit [LinearOrder V] [Fintype V] in
@[simp] theorem mem_facesOfCard {n : ℕ} {σ : Finset V} :
    σ ∈ Δ.facesOfCard n ↔ σ ∈ Δ.faces ∧ σ.card = n := by
  simp [facesOfCard]

end Complex

/-- The sign with which the face `τ` occurs in the boundary of
`insert v τ` (for `v ∉ τ`): `(-1)` to the number of elements of `τ`
below `v`, for the given linear order on vertices. -/
def sign (τ : Finset V) (v : V) : ℤ :=
  (-1) ^ (τ.filter (· < v)).card

omit [DecidableEq V] [Fintype V] in
theorem sign_sq (τ : Finset V) (v : V) : sign τ v * sign τ v = 1 := by
  simp [sign, ← pow_add]

/-- Chains of cardinality `n` (homological degree `n - 1`) with integer
coefficients: functions on the faces of cardinality `n`. -/
abbrev Chain (Δ : Complex V) (n : ℕ) : Type _ :=
  {σ // σ ∈ Δ.facesOfCard n} → ℤ

/-- The boundary map of the augmented chain complex.  For `n ≥ 1` this is
the alternating sum over vertex deletions; for `n = 0` it is the zero map
(the augmentation `C₀ → C₋₁` is `boundary` at `n = 1`, since the unique
face of cardinality `0` is `∅` and every vertex deletes to it with
sign `+1`). -/
def boundary (Δ : Complex V) (n : ℕ) (z : Chain Δ (n + 1)) : Chain Δ n :=
  fun τ =>
    ∑ v ∈ (Finset.univ.filter (fun v => v ∉ τ.1 ∧ insert v τ.1 ∈ Δ.faces)).attach,
      sign τ.1 v.1 * z ⟨insert v.1 τ.1, by
        rw [Complex.mem_facesOfCard]
        have hv := (Finset.mem_filter.mp v.2).2
        refine ⟨hv.2, ?_⟩
        have hτ : τ.1.card = n := ((Complex.mem_facesOfCard Δ).mp τ.2).2
        rw [Finset.card_insert_of_notMem hv.1, hτ]⟩

/-- Reduced homology of `Δ` vanishes in degree `n - 1`: every cycle of
cardinality `n` is a boundary.  For `n = 0` this says the augmentation
`C₀ → C₋₁` is surjective, i.e. `Δ` has a vertex. -/
def HomologyVanishes (Δ : Complex V) : ℕ → Prop
  | 0 => ∀ z : Chain Δ 0, ∃ w : Chain Δ 1, boundary Δ 0 w = z
  | n + 1 => ∀ z : Chain Δ (n + 1), boundary Δ n z = 0 →
      ∃ w : Chain Δ (n + 2), boundary Δ (n + 1) w = z

/-- Cohen–Macaulay in Reisner's form, as in Duval–Goeckner–Klivans–Martin
§2.2: for every face `σ`, reduced homology of `link σ` vanishes below
`dim (link σ)`.  Degree `i = n - 1` ranges over `n < dim (link σ) + 1`. -/
def CohenMacaulay (Δ : Complex V) : Prop :=
  ∀ σ (hσ : σ ∈ Δ.faces), ∀ n : ℕ, (n : ℤ) < (Δ.link σ hσ).dim + 1 →
    HomologyVanishes (Δ.link σ hσ) n

/-- Partitionable: the faces are partitioned into Boolean intervals
`[R F, F]`, one for each facet `F`, with `R F ⊆ F`.  Stated as: every
face `σ` lies in exactly one interval, i.e. there is a unique facet `F`
with `R F ⊆ σ ⊆ F`. -/
def Partitionable (Δ : Complex V) : Prop :=
  ∃ R : Finset V → Finset V,
    (∀ F, Δ.IsFacet F → R F ⊆ F) ∧
    ∀ σ ∈ Δ.faces, ∃! F, Δ.IsFacet F ∧ R F ⊆ σ ∧ σ ⊆ F

end Stanley06
