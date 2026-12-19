module

public import GreeneKleitman.Basic

@[expose] public section

/-!
# OPAC-021/022: the flow network, states, and invariants I0–I3

This module sets up the state machine of the proof design (§4, §5.2):
the bipartite flow network with vertices `src`, `top i`, `bot i`, `snk`
(`i : Fin n`), edges `src → top i`, `top i → bot i`, `bot i → snk`, and
`bot i → top j` when `D.C i j`, with costs `0`, `0`, `-1`, and
`-[D.lt i j]` respectively.  A `State` is a Boolean flow `f` together
with integer potentials `pot`.  We define the derived status functions,
the value and cost of a flow, the invariant predicates I0 (`FlowOK`),
I1 (`CS`, complementary slackness), I2 (`TightLinks`), I3 (`Diagonal`),
the initial state `s0`, the structure lemmas I4 derived from `FlowOK`
alone, and `A'flow`, the maximum of `-costF` over flows of value `≤ k`.

## Interface choices (for downstream modules)

* `covered`, `start`, `isEnd`, `link` are `Bool`-valued functions of the
  flow `f` alone (not of a whole `State`), so that `A'flow` and the
  optimality comparison can quantify over bare flows.  Lemmas state them
  as `covered f i = true` etc.  (`end` is a Lean keyword, hence `isEnd`.)
* `value f = #{i | start f i}` and counts generally are `Finset.card` of
  a filter; `value_eq_sum` and friends convert to indicator sums.
* `costF D f = ∑ u w, if f u w then cost D u w else 0`.
* `FlowOK D f` is a structure (fields `offEdge`, `consTop`, `consBot`)
  about a bare flow; `CS`, `TightLinks`, `Diagonal`, `potSrc`, `potGe`
  are predicates on a `State D`.
* `State.α`, `State.β`, `State.σ`, `State.q`, `State.value`,
  `State.costF` are the derived quantities of a state.
* `D.C` and `D.lt` are arbitrary propositions, so `edge` and `cost` are
  necessarily noncomputable: `cost` uses a classical `if D.lt i j`, and
  the `Decidable (edge D u w)` instance is the classical one.  Nothing
  downstream should rely on computability of either.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {D : GreeneData n}

/-! ## Vertices -/

/-- Vertices of the flow network: a source, a top and bottom copy of each
element `i : Fin n`, and a sink. -/
inductive Vertex (n : ℕ) where
  | src : Vertex n
  | top (i : Fin n) : Vertex n
  | bot (i : Fin n) : Vertex n
  | snk : Vertex n
deriving DecidableEq, Repr

namespace Vertex

/-- The obvious equivalence `Vertex n ≃ Unit ⊕ Fin n ⊕ Fin n ⊕ Unit`,
used to get the `Fintype` instance and to split sums over vertices. -/
def equivSum : Vertex n ≃ Unit ⊕ Fin n ⊕ Fin n ⊕ Unit where
  toFun
    | .src => .inl ()
    | .top i => .inr (.inl i)
    | .bot i => .inr (.inr (.inl i))
    | .snk => .inr (.inr (.inr ()))
  invFun
    | .inl _ => .src
    | .inr (.inl i) => .top i
    | .inr (.inr (.inl i)) => .bot i
    | .inr (.inr (.inr _)) => .snk
  left_inv u := by cases u <;> rfl
  right_inv u := by
    cases u with
    | inl u => cases u; rfl
    | inr u =>
      cases u with
      | inl i => rfl
      | inr u =>
        cases u with
        | inl i => rfl
        | inr u => cases u; rfl

instance : Fintype (Vertex n) :=
  Fintype.ofEquiv _ equivSum.symm

@[simp] theorem equivSum_symm_inl (u : Unit) : (equivSum (n := n)).symm (.inl u) = .src := by
  cases u; rfl

@[simp] theorem equivSum_symm_inr_inl (i : Fin n) :
    equivSum.symm (.inr (.inl i)) = .top i := rfl

@[simp] theorem equivSum_symm_inr_inr_inl (i : Fin n) :
    equivSum.symm (.inr (.inr (.inl i))) = .bot i := rfl

@[simp] theorem equivSum_symm_inr_inr_inr (u : Unit) :
    (equivSum (n := n)).symm (.inr (.inr (.inr u))) = .snk := by
  cases u; rfl

/-- Splitting a sum over vertices into source, top, bottom, and sink
parts.  This is the workhorse for all counting arguments below. -/
theorem sum_vertex {M : Type*} [AddCommMonoid M] (g : Vertex n → M) :
    ∑ u, g u = g .src + (∑ i, g (.top i)) + (∑ i, g (.bot i)) + g .snk := by
  have h : ∑ u, g u = ∑ x : Unit ⊕ Fin n ⊕ Fin n ⊕ Unit, g (equivSum.symm x) :=
    Fintype.sum_equiv equivSum g (fun x => g (equivSum.symm x)) (fun u => by cases u <;> rfl)
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, equivSum_symm_inl,
    equivSum_symm_inr_inl, equivSum_symm_inr_inr_inl, equivSum_symm_inr_inr_inr]
  ac_rfl

end Vertex

/-! ## Edges and costs -/

/-- Edges of the network: `src → top i`, `top i → bot i`, `bot i → snk`,
and `bot i → top j` when `D.C i j`.  Noncomputable only through `D.C`;
the `Decidable` instance below is classical. -/
noncomputable def edge (D : GreeneData n) : Vertex n → Vertex n → Prop
  | .src, .top _ => True
  | .top i, .bot j => i = j
  | .bot _, .snk => True
  | .bot i, .top j => D.C i j
  | _, _ => False

noncomputable instance (D : GreeneData n) (u w : Vertex n) : Decidable (edge D u w) :=
  Classical.propDecidable _

@[simp] theorem edge_src_top (i : Fin n) : edge D .src (.top i) := trivial

@[simp] theorem edge_top_bot_iff {i j : Fin n} :
    edge D (.top i) (.bot j) ↔ i = j := Iff.rfl

@[simp] theorem edge_bot_snk (i : Fin n) : edge D (.bot i) .snk := trivial

@[simp] theorem edge_bot_top_iff {i j : Fin n} :
    edge D (.bot i) (.top j) ↔ D.C i j := Iff.rfl

/-- Case analysis on an edge: every edge is one of the four kinds. -/
theorem edge_cases {u w : Vertex n} (h : edge D u w) :
    (∃ i, u = .src ∧ w = .top i) ∨ (∃ i, u = .top i ∧ w = .bot i) ∨
    (∃ i, u = .bot i ∧ w = .snk) ∨
    (∃ i j, u = .bot i ∧ w = .top j ∧ D.C i j) := by
  cases u with
  | src =>
    cases w with
    | src => simp [edge] at h
    | top i => exact Or.inl ⟨i, rfl, rfl⟩
    | bot i => simp [edge] at h
    | snk => simp [edge] at h
  | top i =>
    cases w with
    | src => simp [edge] at h
    | top j => simp [edge] at h
    | bot j =>
      have hij : i = j := h
      subst hij
      exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
    | snk => simp [edge] at h
  | bot i =>
    cases w with
    | src => simp [edge] at h
    | top j => exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, h⟩))
    | bot j => simp [edge] at h
    | snk => exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
  | snk => cases w <;> simp [edge] at h

/-- Edge costs: `bot i → snk` costs `-1`, `bot i → top j` costs `-1` if
`D.lt i j` and `0` otherwise, everything else costs `0`.  The `if` is
classical since `D.lt` is an arbitrary proposition. -/
noncomputable def cost (D : GreeneData n) : Vertex n → Vertex n → ℤ
  | .bot _, .snk => -1
  | .bot i, .top j => if D.lt i j then -1 else 0
  | _, _ => 0

@[simp] theorem cost_src_top (i : Fin n) : cost D .src (.top i) = 0 := rfl

@[simp] theorem cost_top_bot (i j : Fin n) : cost D (.top i) (.bot j) = 0 := rfl

@[simp] theorem cost_bot_snk (i : Fin n) : cost D (.bot i) .snk = -1 := rfl

theorem cost_bot_top (i j : Fin n) :
    cost D (.bot i) (.top j) = if D.lt i j then -1 else 0 := rfl

theorem cost_bot_top_of_lt {i j : Fin n} (h : D.lt i j) :
    cost D (.bot i) (.top j) = -1 := by simp [cost_bot_top, h]

theorem cost_bot_top_of_not_lt {i j : Fin n} (h : ¬ D.lt i j) :
    cost D (.bot i) (.top j) = 0 := by simp [cost_bot_top, h]

/-- Every cost is `0` or `-1`; in particular costs are nonpositive. -/
theorem cost_nonpos (u w : Vertex n) : cost D u w ≤ 0 := by
  cases u <;> cases w <;> simp [cost]
  split <;> norm_num

theorem neg_one_le_cost (u w : Vertex n) : -1 ≤ cost D u w := by
  cases u <;> cases w <;> simp [cost]
  split <;> norm_num

/-! ## States and derived quantities -/

/-- A state of the machine: a Boolean flow `f` on the network and
integer potentials `pot` on vertices. -/
structure State {n : ℕ} (D : GreeneData n) where
  /-- The flow: `f u w = true` means the edge `u → w` carries flow. -/
  f : Vertex n → Vertex n → Bool
  /-- Vertex potentials. -/
  pot : Vertex n → ℤ

/-- `i` is covered if the diagonal edge `top i → bot i` carries flow. -/
def covered (f : Vertex n → Vertex n → Bool) (i : Fin n) : Bool :=
  f (.top i) (.bot i)

/-- `i` is a start if `src → top i` carries flow. -/
def start (f : Vertex n → Vertex n → Bool) (i : Fin n) : Bool :=
  f .src (.top i)

/-- `i` is an end if `bot i → snk` carries flow.  (Not called `end`:
that is a Lean keyword.) -/
def isEnd (f : Vertex n → Vertex n → Bool) (i : Fin n) : Bool :=
  f (.bot i) .snk

/-- There is a link `i → j` if `bot i → top j` carries flow. -/
def link (f : Vertex n → Vertex n → Bool) (i j : Fin n) : Bool :=
  f (.bot i) (.top j)

/-- The value of a flow: the number of starts. -/
def value (f : Vertex n → Vertex n → Bool) : ℕ :=
  (Finset.univ.filter fun i => start f i).card

theorem value_eq_sum (f : Vertex n → Vertex n → Bool) :
    value f = ∑ i, if start f i then 1 else 0 := by
  rw [value, Finset.card_filter]

/-- The cost of a flow: sum of costs of edges carrying flow. -/
noncomputable def costF (D : GreeneData n) (f : Vertex n → Vertex n → Bool) : ℤ :=
  ∑ u, ∑ w, if f u w then cost D u w else 0

namespace State

variable {D : GreeneData n} (s : State D)

/-- `α i = pot (top i)`. -/
def α (i : Fin n) : ℤ := s.pot (.top i)

/-- `β i = pot (bot i)`. -/
def β (i : Fin n) : ℤ := s.pot (.bot i)

/-- `σ = pot snk`. -/
def σ : ℤ := s.pot .snk

/-- `q = -σ`. -/
def q : ℤ := -s.σ

/-- The value `v` of the state's flow. -/
def value : ℕ := GreeneKleitman.value s.f

/-- The cost of the state's flow. -/
noncomputable def costF : ℤ := GreeneKleitman.costF D s.f

end State

/-! ## Invariants I0–I3 -/

/-- I0 (flow part): `f` is supported on edges and flow is conserved at
every `top i` and `bot i` (inflow count = outflow count, as `ℕ` sums
over all vertices). -/
structure FlowOK (D : GreeneData n) (f : Vertex n → Vertex n → Bool) : Prop where
  /-- No flow off edges. -/
  offEdge : ∀ u w, ¬ edge D u w → f u w = false
  /-- Conservation at `top i`. -/
  consTop : ∀ i, (∑ u, if f u (.top i) then 1 else 0) =
    ∑ w, if f (.top i) w then 1 else 0
  /-- Conservation at `bot i`. -/
  consBot : ∀ i, (∑ u, if f u (.bot i) then 1 else 0) =
    ∑ w, if f (.bot i) w then 1 else 0

namespace FlowOK

variable {f : Vertex n → Vertex n → Bool}

/-- Flow-carrying pairs are edges. -/
theorem edge_of_f (h : FlowOK D f) {u w : Vertex n} (huw : f u w = true) :
    edge D u w := by
  by_contra hne
  rw [h.offEdge u w hne] at huw
  exact Bool.false_ne_true huw

end FlowOK

/-- I1 (complementary slackness): on every edge, the potential
difference is `≤ cost` if the edge carries no flow and `≥ cost` if it
does. -/
def CS {D : GreeneData n} (s : State D) : Prop :=
  ∀ u w, edge D u w →
    (s.f u w = false → s.pot w - s.pot u ≤ cost D u w) ∧
    (s.f u w = true → s.pot w - s.pot u ≥ cost D u w)

/-- I2 (linked-edge tightness): links are tight for the potentials. -/
def TightLinks {D : GreeneData n} (s : State D) : Prop :=
  ∀ i j, link s.f i j = true → s.α j - s.β i = cost D (.bot i) (.top j)

/-- I3 (diagonal): `β i - α i ∈ {0, 1}`, and `= 0` if `i` is uncovered. -/
def Diagonal {D : GreeneData n} (s : State D) : Prop :=
  ∀ i, (s.β i - s.α i = 0 ∨ s.β i - s.α i = 1) ∧
    (covered s.f i = false → s.β i - s.α i = 0)

/-- The source potential is pinned at `0`. -/
def potSrc {D : GreeneData n} (s : State D) : Prop :=
  s.pot .src = 0

/-! ## The initial state -/

/-- Initial potentials: `pot₀ src = 0`, `pot₀ (top i) = pot₀ (bot i) =
-(i+1)`, `pot₀ snk = -(n+1)`. -/
def initialPot (_D : GreeneData n) : Vertex n → ℤ
  | .src => 0
  | .top i => -((i : ℤ) + 1)
  | .bot i => -((i : ℤ) + 1)
  | .snk => -((n : ℤ) + 1)

@[simp] theorem initialPot_src : initialPot D .src = 0 := rfl

@[simp] theorem initialPot_top (i : Fin n) :
    initialPot D (.top i) = -((i : ℤ) + 1) := rfl

@[simp] theorem initialPot_bot (i : Fin n) :
    initialPot D (.bot i) = -((i : ℤ) + 1) := rfl

@[simp] theorem initialPot_snk : initialPot D .snk = -((n : ℤ) + 1) := rfl

/-- Potentials only increase from their initial values. -/
def potGe {D : GreeneData n} (s : State D) : Prop :=
  ∀ u, initialPot D u ≤ s.pot u

/-- The initial state: zero flow, initial potentials. -/
def s0 (D : GreeneData n) : State D where
  f := fun _ _ => false
  pot := initialPot D

@[simp] theorem s0_f : (s0 D).f = fun _ _ => false := rfl

@[simp] theorem s0_pot : (s0 D).pot = initialPot D := rfl

/-- The zero flow satisfies I0. -/
theorem flowOK_zero : FlowOK D (fun _ _ => false) where
  offEdge _ _ _ := rfl
  consTop _ := by simp
  consBot _ := by simp

theorem s0_flowOK : FlowOK D (s0 D).f := flowOK_zero

theorem s0_CS : CS (s0 D) := by
  intro u w huw
  constructor
  · intro _
    rcases edge_cases huw with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, hC⟩
    · simp
    · simp
    · simp only [s0_pot, initialPot_snk, initialPot_bot, cost_bot_snk]
      have hi : (i : ℤ) + 1 ≤ n := by exact_mod_cast i.isLt
      linarith
    · have hij : (i : ℤ) < j := by exact_mod_cast D.C_lt_index hC
      simp only [s0_pot, initialPot_top, initialPot_bot, cost_bot_top]
      split <;> linarith
  · intro h
    simp at h

theorem s0_tightLinks : TightLinks (s0 D) := by
  intro i j h
  simp [link] at h

theorem s0_diagonal : Diagonal (s0 D) := by
  intro i
  constructor
  · left
    simp [State.α, State.β]
  · intro _
    simp [State.α, State.β]

theorem s0_potSrc : potSrc (s0 D) := rfl

theorem s0_potGe : potGe (s0 D) := fun _ => le_rfl

theorem s0_value : (s0 D).value = 0 := by
  simp [State.value, value, start]

theorem s0_costF : (s0 D).costF = 0 := by
  simp [State.costF, costF]

theorem s0_q : (s0 D).q = (n : ℤ) + 1 := by
  simp [State.q, State.σ]


/-! ## Counts -/

/-- Number of covered elements. -/
def coveredCount (f : Vertex n → Vertex n → Bool) : ℕ :=
  (Finset.univ.filter fun i => covered f i).card

/-- Number of ends. -/
def endCount (f : Vertex n → Vertex n → Bool) : ℕ :=
  (Finset.univ.filter fun i => isEnd f i).card

/-- Number of links `{(i, j) | link f i j}`. -/
def linkCount (f : Vertex n → Vertex n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => link f p.1 p.2).card

/-- Number of `≺`-links `{(i, j) | link f i j ∧ D.lt i j}`.  The filter
uses classical decidability since `D.lt` is arbitrary. -/
noncomputable def ltLinkCount (D : GreeneData n)
    (f : Vertex n → Vertex n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => link f p.1 p.2 ∧ D.lt p.1 p.2).card

/-- A Boolean indicator is at most `1`. -/
private theorem bool_ind_le_one (b : Bool) : (if b then (1 : ℕ) else 0) ≤ 1 := by
  cases b <;> simp

private theorem bool_eq_true_of_ind_eq_one {b : Bool}
    (h : (if b then (1 : ℕ) else 0) = 1) : b = true := by
  cases b <;> simp_all

private theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

/-! ## Structure lemmas from I0 (I4) -/

namespace FlowOK

variable {f : Vertex n → Vertex n → Bool}

/-- Master count at `top i`: starts plus incoming links equals covered.
This is conservation at `top i` with the off-edge terms removed. -/
theorem top_count (h : FlowOK D f) (i : Fin n) :
    (if start f i then 1 else 0) +
      (Finset.univ.filter fun j => link f j i).card =
    if covered f i then 1 else 0 := by
  have htop := h.consTop i
  rw [Vertex.sum_vertex, Vertex.sum_vertex] at htop
  have hz1 : ∀ j, f (.top j) (.top i) = false :=
    fun j => h.offEdge _ _ (by simp [edge])
  have hz2 : f .snk (.top i) = false := h.offEdge _ _ (by simp [edge])
  have hz3 : f (.top i) .src = false := h.offEdge _ _ (by simp [edge])
  have hz4 : ∀ j, f (.top i) (.top j) = false :=
    fun j => h.offEdge _ _ (by simp [edge])
  have hz5 : f (.top i) .snk = false := h.offEdge _ _ (by simp [edge])
  have hdiag : (∑ j, if f (.top i) (.bot j) then 1 else 0) =
      if covered f i then 1 else 0 := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hij : i ≠ j := fun hij => hji hij.symm
      have : f (.top i) (.bot j) = false := h.offEdge _ _ (by simp [edge, hij])
      simp [this]
    · intro hi
      simp at hi
  simp only [hz1, hz2, hz3, hz4, hz5, hdiag, Bool.false_eq_true, ite_false,
    Finset.sum_const_zero, add_zero, zero_add] at htop
  rw [Finset.card_filter]
  exact htop

/-- Master count at `bot i`: covered equals ends plus outgoing links. -/
theorem bot_count (h : FlowOK D f) (i : Fin n) :
    (if covered f i then 1 else 0) =
    (if isEnd f i then 1 else 0) +
      (Finset.univ.filter fun j => link f i j).card := by
  have hbot := h.consBot i
  rw [Vertex.sum_vertex, Vertex.sum_vertex] at hbot
  have hz1 : f .src (.bot i) = false := h.offEdge _ _ (by simp [edge])
  have hz2 : ∀ j, f (.bot j) (.bot i) = false :=
    fun j => h.offEdge _ _ (by simp [edge])
  have hz3 : f .snk (.bot i) = false := h.offEdge _ _ (by simp [edge])
  have hz4 : f (.bot i) .src = false := h.offEdge _ _ (by simp [edge])
  have hz5 : ∀ j, f (.bot i) (.bot j) = false :=
    fun j => h.offEdge _ _ (by simp [edge])
  have hdiag : (∑ j, if f (.top j) (.bot i) then 1 else 0) =
      if covered f i then 1 else 0 := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      have : f (.top j) (.bot i) = false := h.offEdge _ _ (by simp [edge, hji])
      simp [this]
    · intro hi
      simp at hi
  simp only [hz1, hz2, hz3, hz4, hz5, hdiag, Bool.false_eq_true, ite_false,
    Finset.sum_const_zero, add_zero, zero_add] at hbot
  rw [Finset.card_filter, add_comm (if isEnd f i then 1 else 0)]
  exact hbot

/-- At most one link into each `i`. -/
theorem link_in_unique (h : FlowOK D f) {i j j' : Fin n}
    (hj : link f j i = true) (hj' : link f j' i = true) : j = j' := by
  by_contra hne
  have h2 : 2 ≤ (Finset.univ.filter fun k => link f k i).card := by
    have hsub : ({j, j'} : Finset (Fin n)) ⊆
        Finset.univ.filter fun k => link f k i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hj, hj']
    calc 2 = ({j, j'} : Finset (Fin n)).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub
  have hcount := h.top_count i
  have hc := bool_ind_le_one (covered f i)
  omega

/-- At most one link out of each `i`. -/
theorem link_out_unique (h : FlowOK D f) {i j j' : Fin n}
    (hj : link f i j = true) (hj' : link f i j' = true) : j = j' := by
  by_contra hne
  have h2 : 2 ≤ (Finset.univ.filter fun k => link f i k).card := by
    have hsub : ({j, j'} : Finset (Fin n)) ⊆
        Finset.univ.filter fun k => link f i k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hj, hj']
    calc 2 = ({j, j'} : Finset (Fin n)).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub
  have hcount := h.bot_count i
  have hc := bool_ind_le_one (covered f i)
  omega

/-- Covered iff start or has a predecessor link. -/
theorem covered_iff (h : FlowOK D f) (i : Fin n) :
    covered f i = true ↔ start f i = true ∨ ∃ j, link f j i = true := by
  have hcount := h.top_count i
  constructor
  · intro hcov
    by_cases hs : start f i = true
    · exact Or.inl hs
    · right
      have hs' : start f i = false := bool_eq_false_of_ne_true hs
      simp [hcov, hs'] at hcount
      have hpos : 0 < (Finset.univ.filter fun j => link f j i).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j, hj⟩
  · intro hor
    have hc := bool_ind_le_one (covered f i)
    apply bool_eq_true_of_ind_eq_one
    rcases hor with hs | ⟨j, hj⟩
    · simp [hs] at hcount
      omega
    · have h1 : 1 ≤ (Finset.univ.filter fun k => link f k i).card :=
        Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      omega

/-- Covered iff end or has a successor link. -/
theorem covered_iff_end_or_succ (h : FlowOK D f) (i : Fin n) :
    covered f i = true ↔ isEnd f i = true ∨ ∃ j, link f i j = true := by
  have hcount := h.bot_count i
  constructor
  · intro hcov
    by_cases he : isEnd f i = true
    · exact Or.inl he
    · right
      have he' : isEnd f i = false := bool_eq_false_of_ne_true he
      simp [hcov, he'] at hcount
      have hpos : 0 < (Finset.univ.filter fun j => link f i j).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j, hj⟩
  · intro hor
    have hc := bool_ind_le_one (covered f i)
    apply bool_eq_true_of_ind_eq_one
    rcases hor with he | ⟨j, hj⟩
    · simp [he] at hcount
      omega
    · have h1 : 1 ≤ (Finset.univ.filter fun k => link f i k).card :=
        Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      omega

theorem covered_of_start (h : FlowOK D f) {i : Fin n}
    (hi : start f i = true) : covered f i = true :=
  (h.covered_iff i).mpr (Or.inl hi)

theorem covered_of_isEnd (h : FlowOK D f) {i : Fin n}
    (hi : isEnd f i = true) : covered f i = true :=
  (h.covered_iff_end_or_succ i).mpr (Or.inl hi)

theorem covered_of_link_left (h : FlowOK D f) {i j : Fin n}
    (hij : link f i j = true) : covered f i = true :=
  (h.covered_iff_end_or_succ i).mpr (Or.inr ⟨j, hij⟩)

theorem covered_of_link_right (h : FlowOK D f) {i j : Fin n}
    (hij : link f i j = true) : covered f j = true :=
  (h.covered_iff j).mpr (Or.inr ⟨i, hij⟩)

theorem isEnd_eq_false_of_link (h : FlowOK D f) {i j : Fin n}
    (hij : link f i j = true) : isEnd f i = false := by
  by_contra hne
  have he : isEnd f i = true := by
    cases h' : isEnd f i with
    | false => exact absurd h' hne
    | true => rfl
  have hcount := h.bot_count i
  have hc := bool_ind_le_one (covered f i)
  have h1 : 1 ≤ (Finset.univ.filter fun k => link f i k).card :=
    Finset.card_pos.mpr ⟨j, by simp [hij]⟩
  simp [he] at hcount
  omega

theorem start_eq_false_of_link (h : FlowOK D f) {i j : Fin n}
    (hij : link f i j = true) : start f j = false := by
  by_contra hne
  have hs : start f j = true := by
    cases h' : start f j with
    | false => exact absurd h' hne
    | true => rfl
  have hcount := h.top_count j
  have hc := bool_ind_le_one (covered f j)
  have h1 : 1 ≤ (Finset.univ.filter fun k => link f k j).card :=
    Finset.card_pos.mpr ⟨i, by simp [hij]⟩
  simp [hs] at hcount
  omega

theorem C_of_link (h : FlowOK D f) {i j : Fin n}
    (hij : link f i j = true) : D.C i j :=
  edge_bot_top_iff.mp (h.edge_of_f hij)

/-- Everything a link implies about its endpoints. -/
theorem link_spec (h : FlowOK D f) {i j : Fin n} (hij : link f i j = true) :
    covered f i = true ∧ covered f j = true ∧ isEnd f i = false ∧
      start f j = false ∧ D.C i j :=
  ⟨h.covered_of_link_left hij, h.covered_of_link_right hij,
    h.isEnd_eq_false_of_link hij, h.start_eq_false_of_link hij,
    h.C_of_link hij⟩

/-- The number of starts equals the number of ends. -/
theorem card_start_eq_card_isEnd (h : FlowOK D f) :
    (Finset.univ.filter fun i => start f i).card =
    (Finset.univ.filter fun i => isEnd f i).card := by
  have htop : (∑ i, if start f i then 1 else 0) +
      (∑ i, (Finset.univ.filter fun j => link f j i).card) =
      ∑ i, if covered f i then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h.top_count i
  have hbot : (∑ i, if covered f i then 1 else 0) =
      (∑ i, if isEnd f i then 1 else 0) +
      (∑ i, (Finset.univ.filter fun j => link f i j).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h.bot_count i
  have hswap : (∑ i, (Finset.univ.filter fun j => link f j i).card) =
      ∑ i, (Finset.univ.filter fun j => link f i j).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.card_filter, Finset.card_filter]
  omega

/-- The value equals the number of ends. -/
theorem value_eq_endCount (h : FlowOK D f) : value f = endCount f :=
  h.card_start_eq_card_isEnd

/-- `linkCount` as a sum over sources of outgoing-link counts. -/
theorem linkCount_eq_sum :
    linkCount f = ∑ i, (Finset.univ.filter fun j => link f i j).card := by
  rw [linkCount, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm

/-- Value plus number of links equals number of covered elements:
each covered element is either an end or has exactly one outgoing
link, and starts count the ends. -/
theorem value_add_linkCount_eq_coveredCount (h : FlowOK D f) :
    value f + linkCount f = coveredCount f := by
  have hbot : (∑ i, if covered f i then 1 else 0) =
      (∑ i, if isEnd f i then 1 else 0) +
      (∑ i, (Finset.univ.filter fun j => link f i j).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h.bot_count i
  have hval : value f = ∑ i, if isEnd f i then 1 else 0 := by
    rw [value_eq_sum]
    have := h.card_start_eq_card_isEnd
    rwa [Finset.card_filter, Finset.card_filter] at this
  rw [hval, linkCount_eq_sum, coveredCount, Finset.card_filter]
  omega

end FlowOK

/-- The value of any flow is at most `n`. -/
theorem value_le (f : Vertex n → Vertex n → Bool) : value f ≤ n := by
  unfold value
  calc (Finset.univ.filter fun i => start f i).card
      ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
  _ = n := by simp

theorem coveredCount_le (f : Vertex n → Vertex n → Bool) :
    coveredCount f ≤ n := by
  unfold coveredCount
  calc (Finset.univ.filter fun i => covered f i).card
      ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
  _ = n := by simp

theorem ltLinkCount_le_linkCount (f : Vertex n → Vertex n → Bool) :
    ltLinkCount D f ≤ linkCount f := by
  unfold ltLinkCount linkCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

/-- Value plus number of `≺`-links is at most `n`.  This is what bounds
`-costF` by `n`. -/
theorem FlowOK.value_add_ltLinkCount_le {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) : value f + ltLinkCount D f ≤ n := by
  have h1 := h.value_add_linkCount_eq_coveredCount
  have h2 := ltLinkCount_le_linkCount (D := D) f
  have h3 := coveredCount_le f
  omega

/-! ## The cost formula -/

/-- Cost of a flow, split by rows: only the `bot` rows contribute.
Holds for every `f`, no flow axioms needed. -/
theorem costF_eq_sum_bot (f : Vertex n → Vertex n → Bool) :
    costF D f = ∑ i, ((∑ j, if link f i j then cost D (.bot i) (.top j) else 0) +
      if isEnd f i then (-1 : ℤ) else 0) := by
  have hrow : ∀ u : Vertex n, (∀ w, cost D u w = 0) →
      (∑ w, if f u w then cost D u w else 0) = 0 := by
    intro u hu
    apply Finset.sum_eq_zero
    intro w _
    simp [hu w]
  have hsrc : ∀ w, cost D .src w = 0 := fun w => by cases w <;> rfl
  have htop : ∀ i w, cost D (.top i) w = 0 := fun i w => by cases w <;> rfl
  have hsnk : ∀ w, cost D .snk w = 0 := fun w => by cases w <;> rfl
  unfold costF
  rw [Vertex.sum_vertex, hrow .src hsrc, hrow .snk hsnk,
    Finset.sum_eq_zero (fun i _ => hrow (.top i) (htop i))]
  simp only [zero_add, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Vertex.sum_vertex]
  have hc1 : cost D (.bot i) .src = 0 := rfl
  have hc2 : ∀ j, cost D (.bot i) (.bot j) = 0 := fun j => rfl
  simp only [hc1, hc2, cost_bot_snk, link, isEnd, ite_self,
    Finset.sum_const_zero, add_zero, zero_add]
  rfl

/-- Casting a filter cardinality to `ℤ` as an indicator sum. -/
private theorem card_filter_cast_eq_sum {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℤ) = ∑ i, if p i then (1 : ℤ) else 0 := by
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem sum_link_cost (f : Vertex n → Vertex n → Bool) :
    (∑ i, ∑ j, if link f i j then cost D (.bot i) (.top j) else 0) =
    -(ltLinkCount D f : ℤ) := by
  have hterm : ∀ i j, (if link f i j then cost D (.bot i) (.top j) else 0) =
      -(if link f i j ∧ D.lt i j then (1 : ℤ) else 0) := by
    intro i j
    by_cases hl : link f i j = true <;> by_cases hlt : D.lt i j <;>
      simp [hl, hlt, cost_bot_top]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => hterm i j)]
  calc (∑ i, ∑ j, -(if link f i j ∧ D.lt i j then (1 : ℤ) else 0))
      = ∑ i, -(∑ j, if link f i j ∧ D.lt i j then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun i _ =>
          Finset.sum_neg_distrib (fun j => if link f i j ∧ D.lt i j then (1 : ℤ) else 0)
    _ = -(∑ i, ∑ j, if link f i j ∧ D.lt i j then (1 : ℤ) else 0) :=
        Finset.sum_neg_distrib
          (fun i => ∑ j, if link f i j ∧ D.lt i j then (1 : ℤ) else 0)
    _ = -(ltLinkCount D f : ℤ) := by
        rw [ltLinkCount, card_filter_cast_eq_sum, Fintype.sum_prod_type]

theorem sum_isEnd_neg (f : Vertex n → Vertex n → Bool) :
    (∑ i, if isEnd f i then (-1 : ℤ) else 0) = -(endCount f : ℤ) := by
  have : ∀ i, (if isEnd f i then (-1 : ℤ) else 0) =
      -(if isEnd f i then (1 : ℤ) else 0) := fun i => by split <;> simp
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_neg_distrib,
    endCount, card_filter_cast_eq_sum]

/-- The cost formula: `costF = -(value + #{≺-links})`. -/
theorem FlowOK.costF_eq {f : Vertex n → Vertex n → Bool} (h : FlowOK D f) :
    costF D f = -((value f : ℤ) + (ltLinkCount D f : ℤ)) := by
  rw [costF_eq_sum_bot, Finset.sum_add_distrib, sum_link_cost, sum_isEnd_neg,
    ← h.value_eq_endCount]
  ring

/-- `-costF ≤ n` for any flow. -/
theorem FlowOK.neg_costF_toNat_le {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) : (-costF D f).toNat ≤ n := by
  rw [h.costF_eq]
  simp only [neg_neg]
  have hle := h.value_add_ltLinkCount_le
  have : ((value f : ℤ) + (ltLinkCount D f : ℤ)) =
      ((value f + ltLinkCount D f : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]
  exact hle

/-- `costF ≥ -n` for any flow. -/
theorem FlowOK.costF_ge {f : Vertex n → Vertex n → Bool} (h : FlowOK D f) :
    -(n : ℤ) ≤ costF D f := by
  rw [h.costF_eq]
  have hle := h.value_add_ltLinkCount_le
  have hcast : ((value f + ltLinkCount D f : ℕ) : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast hle
  push_cast at hcast
  linarith

/-! ## Spelled-out consequences of I1 -/

namespace CS

variable {s : State D}

theorem alpha_le_zero_of_start_false (h : CS s) (hs : potSrc s) {i : Fin n}
    (hi : start s.f i = false) : s.α i ≤ 0 := by
  have := (h .src (.top i) (edge_src_top i)).1 hi
  simp only [cost_src_top] at this
  unfold State.α potSrc at *
  linarith

theorem alpha_nonneg_of_start (h : CS s) (hs : potSrc s) {i : Fin n}
    (hi : start s.f i = true) : 0 ≤ s.α i := by
  have := (h .src (.top i) (edge_src_top i)).2 hi
  simp only [cost_src_top] at this
  unfold State.α potSrc at *
  linarith

theorem beta_le_of_isEnd (h : CS s) {i : Fin n}
    (hi : isEnd s.f i = true) : s.β i ≤ s.σ + 1 := by
  have := (h (.bot i) .snk (edge_bot_snk i)).2 hi
  simp only [cost_bot_snk] at this
  unfold State.β State.σ at *
  linarith

theorem beta_ge_of_isEnd_false (h : CS s) {i : Fin n}
    (hi : isEnd s.f i = false) : s.σ + 1 ≤ s.β i := by
  have := (h (.bot i) .snk (edge_bot_snk i)).1 hi
  simp only [cost_bot_snk] at this
  unfold State.β State.σ at *
  linarith

theorem alpha_sub_beta_le_of_link_false (h : CS s) {i j : Fin n}
    (hC : D.C i j) (hij : link s.f i j = false) :
    s.α j - s.β i ≤ cost D (.bot i) (.top j) := by
  have := (h (.bot i) (.top j) (edge_bot_top_iff.mpr hC)).1 hij
  unfold State.α State.β
  exact this

theorem alpha_sub_beta_ge_of_link (h : CS s) {i j : Fin n}
    (hC : D.C i j) (hij : link s.f i j = true) :
    cost D (.bot i) (.top j) ≤ s.α j - s.β i := by
  have := (h (.bot i) (.top j) (edge_bot_top_iff.mpr hC)).2 hij
  unfold State.α State.β
  exact this

end CS

/-! ## `A'flow`: maximum of `-costF` over flows of value `≤ k` -/

/-- `A'flow D k`: the maximum of `-costF f` over flows `f` satisfying
I0 with `value f ≤ k`, as an `sSup` of the achievable set (attained, by
`A'flow_attained`). -/
noncomputable def A'flow (D : GreeneData n) (k : ℕ) : ℕ :=
  sSup {m | ∃ f, FlowOK D f ∧ value f ≤ k ∧ m = (-costF D f).toNat}

theorem A'flow_bddAbove (k : ℕ) :
    BddAbove {m | ∃ f, FlowOK D f ∧ value f ≤ k ∧ m = (-costF D f).toNat} := by
  refine ⟨n, ?_⟩
  rintro m ⟨f, hf, -, rfl⟩
  exact hf.neg_costF_toNat_le

theorem A'flow_set_nonempty (k : ℕ) :
    {m | ∃ f, FlowOK D f ∧ value f ≤ k ∧ m = (-costF D f).toNat}.Nonempty := by
  refine ⟨0, fun _ _ => false, flowOK_zero, ?_, ?_⟩
  · simp [value, start]
  · simp [costF]

/-- `A'flow` is attained by an actual flow. -/
theorem A'flow_attained (k : ℕ) :
    ∃ f, FlowOK D f ∧ value f ≤ k ∧ A'flow D k = (-costF D f).toNat := by
  have hmem : A'flow D k ∈
      {m | ∃ f, FlowOK D f ∧ value f ≤ k ∧ m = (-costF D f).toNat} :=
    Nat.sSup_mem (A'flow_set_nonempty k) (A'flow_bddAbove k)
  obtain ⟨f, hf, hvk, hEq⟩ := hmem
  exact ⟨f, hf, hvk, hEq⟩

/-- Every flow of value `≤ k` has `-costF ≤ A'flow D k`. -/
theorem le_A'flow {f : Vertex n → Vertex n → Bool} {k : ℕ}
    (hf : FlowOK D f) (hvk : value f ≤ k) :
    (-costF D f).toNat ≤ A'flow D k :=
  le_csSup (A'flow_bddAbove k) ⟨f, hf, hvk, rfl⟩

/-- `A'flow D k ≤ n`. -/
theorem A'flow_le (k : ℕ) : A'flow D k ≤ n :=
  csSup_le (A'flow_set_nonempty k) fun m hm => by
    obtain ⟨f, hf, -, rfl⟩ := hm
    exact hf.neg_costF_toNat_le

end GreeneKleitman
