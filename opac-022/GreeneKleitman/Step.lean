module

public import GreeneKleitman.Residual
public import GreeneKleitman.Optimality
public import GreeneKleitman.Counting
public import GreeneKleitman.Grid

@[expose] public section

/-!
# OPAC-021/022: the step function and invariant preservation

This module defines the state-machine step of the proof design (§4,
§5.5) and proves that it preserves the invariants I0–I3 together with
`potSrc` and `potGe`, bundled as `Inv`:

* `potStep D s`: raise the potential of every vertex not reachable
  from `src` in the residual graph by `1`, flow unchanged.  Used when
  `¬ X s .snk`; then `value` and `costF` are unchanged and `q`
  decreases by `1`.
* `augStep D s`: if `X s .snk`, choose a nodup residual chain from
  `src` to `snk` (`X_exists_simple_path_cons`) and toggle the flow
  along it (`togglePath`); otherwise `s`.  Then `value` increases by
  `1`, `q` is unchanged, and `costF` drops by `q`
  (`costF' = costF + σ = costF - q`, by telescoping the tight
  potential differences along the path).
* `step D s`: fixed once `value s.f = n`; otherwise `augStep` if
  `X s .snk`, else `potStep`.  `moveOf D s` records the corresponding
  grid move (`R` for augment, `D` for potential raise), and
  `measure s = (n - s.value) + s.q.toNat` decreases by exactly `1`
  per step while `s.value < n`.

`potStep` is defined in `Counting.lean` (with the `P_q` drop lemma);
this module proves invariant preservation for it.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {D : GreeneData n}

/-! ## The invariant bundle -/

/-- The invariants preserved by every step: I0 (`FlowOK`), I1 (`CS`),
I2 (`TightLinks`), I3 (`Diagonal`), the pinned source potential, and
potentials at or above their initial values. -/
structure Inv {D : GreeneData n} (s : State D) : Prop where
  flowOK : FlowOK D s.f
  cs : CS s
  tightLinks : TightLinks s
  diagonal : Diagonal s
  potSrc : potSrc s
  potGe : potGe s

/-- The initial state satisfies `Inv`. -/
theorem inv_s0 : Inv (s0 D) :=
  ⟨s0_flowOK, s0_CS, s0_tightLinks, s0_diagonal, s0_potSrc, s0_potGe⟩

/-! ## Adjacent pairs in a list -/

/-- The list of adjacent pairs of `l`: `(l[0], l[1]), (l[1], l[2]), …`. -/
def adjPairs {α : Type*} (l : List α) : List (α × α) := l.zip l.tail

/-- `AdjPair l a b`: `a` is immediately followed by `b` in `l`. -/
def AdjPair {α : Type*} (l : List α) (a b : α) : Prop :=
  (a, b) ∈ adjPairs l

theorem adjPairs_cons_cons {α : Type*} (a b : α) (t : List α) :
    adjPairs (a :: b :: t) = (a, b) :: adjPairs (b :: t) := rfl

theorem adjPair_cons_cons {α : Type*} {a b x y : α} {t : List α} :
    AdjPair (a :: b :: t) x y ↔ (x = a ∧ y = b) ∨ AdjPair (b :: t) x y := by
  unfold AdjPair
  rw [adjPairs_cons_cons, List.mem_cons, Prod.mk.injEq]

theorem adjPair_mem {α : Type*} {l : List α} {a b : α}
    (h : AdjPair l a b) : a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [AdjPair, adjPairs] at h
  | cons x t ih =>
    cases t with
    | nil => simp [AdjPair, adjPairs] at h
    | cons y t' =>
      rw [adjPair_cons_cons] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨by simp, by simp⟩
      · obtain ⟨ha, hb⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

/-- In a nodup list, an adjacent pair cannot also occur in the
reverse direction (this includes `a = b`). -/
theorem adjPair_not_symm {α : Type*} {l : List α} (hnd : l.Nodup)
    {a b : α} (h : AdjPair l a b) : ¬ AdjPair l b a := by
  induction l with
  | nil => simp [AdjPair, adjPairs] at h
  | cons x t ih =>
    cases t with
    | nil => simp [AdjPair, adjPairs] at h
    | cons y t' =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hx, hndt⟩ := hnd
      rw [adjPair_cons_cons] at h ⊢
      intro hrev
      rcases h with ⟨rfl, rfl⟩ | h
      · rcases hrev with ⟨h1, -⟩ | hrev
        · exact hx (by rw [← h1]; exact List.mem_cons_self)
        · exact hx (adjPair_mem hrev).2
      · rcases hrev with ⟨h1, h2⟩ | hrev
        · exact hx (by rw [← h1]; exact (adjPair_mem h).2)
        · exact ih hndt h hrev

/-- An adjacent pair in an `R`-chain satisfies `R`. -/
theorem chain_adjPair {α : Type*} {R : α → α → Prop} {l : List α}
    (hchain : l.IsChain R) {a b : α} (h : AdjPair l a b) : R a b := by
  induction l with
  | nil => simp [AdjPair, adjPairs] at h
  | cons x t ih =>
    cases t with
    | nil => simp [AdjPair, adjPairs] at h
    | cons y t' =>
      rw [List.isChain_cons] at hchain
      obtain ⟨hxy, hchain'⟩ := hchain
      rw [adjPair_cons_cons] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact hxy _ rfl
      · exact ih hchain' h

/-- Incidence count for a nodup list: for each vertex `x`, the number
of adjacent pairs ending at `x` minus the number starting at `x` is
`[x = last] - [x = head]`.  This is the counting engine for both
conservation and the cost telescoping in the augment step. -/
theorem adjPair_pred_sub_succ {α : Type*} [Fintype α] [DecidableEq α]
    {l : List α} {a0 a1 : α} (hnd : l.Nodup)
    (hhead : l.head? = some a0) (hlast : l.getLast? = some a1) (x : α) :
    (∑ u, if AdjPair l u x then (1 : ℤ) else 0) -
      (∑ w, if AdjPair l x w then (1 : ℤ) else 0) =
    (if x = a1 then (1 : ℤ) else 0) - (if x = a0 then (1 : ℤ) else 0) := by
  induction l generalizing a0 a1 with
  | nil => simp at hhead
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      simp [AdjPair, adjPairs]
    | cons b t' =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ha, hndt⟩ := hnd
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hlast' : (b :: t').getLast? = some a1 := by
        rw [← hlast]
        simp [List.getLast?_cons_cons]
      have ih' := ih hndt rfl hlast'
      -- Split off the first adjacent pair `(a, b)` from both sums.
      have hpred : (∑ u, if AdjPair (a :: b :: t') u x then (1 : ℤ) else 0) =
          (if x = b then (1 : ℤ) else 0) +
            ∑ u, if AdjPair (b :: t') u x then (1 : ℤ) else 0 := by
        have hterm : ∀ u : α,
            (if AdjPair (a :: b :: t') u x then (1 : ℤ) else 0) =
              (if u = a ∧ x = b then (1 : ℤ) else 0) +
                (if AdjPair (b :: t') u x then (1 : ℤ) else 0) := by
          intro u
          by_cases h1 : u = a ∧ x = b
          · by_cases h2 : AdjPair (b :: t') u x
            · exact absurd (by rw [← h1.1]; exact (adjPair_mem h2).1) ha
            · have h2' : ¬ AdjPair (b :: t') a b :=
                fun h => ha (adjPair_mem h).1
              simp [adjPair_cons_cons, h1, h2']
          · by_cases h2 : AdjPair (b :: t') u x <;>
              simp [adjPair_cons_cons, h1, h2]
        rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_add_distrib]
        congr 1
        by_cases hx : x = b
        · simp [hx, Finset.sum_ite_eq']
        · simp [hx]
      have hsucc : (∑ w, if AdjPair (a :: b :: t') x w then (1 : ℤ) else 0) =
          (if x = a then (1 : ℤ) else 0) +
            ∑ w, if AdjPair (b :: t') x w then (1 : ℤ) else 0 := by
        have hterm : ∀ w : α,
            (if AdjPair (a :: b :: t') x w then (1 : ℤ) else 0) =
              (if x = a ∧ w = b then (1 : ℤ) else 0) +
                (if AdjPair (b :: t') x w then (1 : ℤ) else 0) := by
          intro w
          by_cases h1 : x = a ∧ w = b
          · by_cases h2 : AdjPair (b :: t') x w
            · exact absurd (by rw [← h1.1]; exact (adjPair_mem h2).1) ha
            · have h2' : ¬ AdjPair (b :: t') a b :=
                fun h => ha (adjPair_mem h).1
              simp [adjPair_cons_cons, h1, h2']
          · by_cases h2 : AdjPair (b :: t') x w <;>
              simp [adjPair_cons_cons, h1, h2]
        rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_add_distrib]
        congr 1
        by_cases hx : x = a
        · simp [hx, Finset.sum_ite_eq']
        · simp [hx]
      rw [hpred, hsucc]
      linarith [ih']

/-! ## The potential step -/

theorem potStep_q_of_X {s : State D} (hX : X s .snk) :
    (potStep D s).q = s.q := by
  simp only [State.q, State.σ, potStep_pot, hX, ite_true, add_zero]

/-- The potential step preserves `Inv`, given `¬ X s .snk`.

CS is the standard Frank argument: on an edge `u → w` the potential
difference changes by `inc w - inc u ∈ {-1, 0, 1}`; the only dangerous
cases are tight edges with exactly one endpoint reachable, and those
would be residual edges extending `X` — excluded using integrality
for the strict cases.  TightLinks uses `rt j ↔ rb i` for links, and
Diagonal uses NoBadReach plus the uncovered `rt ↔ rb`. -/
theorem potStep_inv {s : State D} (hInv : Inv s) (hX : ¬ X s .snk) :
    Inv (potStep D s) := by
  obtain ⟨hF, hCS, hTight, hDiag, hsrc, hGe⟩ := hInv
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_⟩
  · -- CS: Frank argument per edge.
    intro u w hedge
    have hdiff : (potStep D s).pot w - (potStep D s).pot u =
        (s.pot w - s.pot u) +
          ((if X s w then (0 : ℤ) else 1) - (if X s u then (0 : ℤ) else 1)) := by
      rw [potStep_pot, potStep_pot]; ring
    constructor
    · intro hf
      have hle := (hCS u w hedge).1 hf
      rw [hdiff]
      by_cases hu : X s u <;> by_cases hw : X s w <;> simp [hu, hw]
      · omega
      · -- `X u`, `¬ X w`: tightness would make `u → w` residual.
        have hne : s.pot w - s.pot u ≠ cost D u w := by
          intro htight
          exact hw (X_step hu (Or.inl ⟨hedge, hf, htight⟩))
        omega
      · omega
      · omega
    · intro hf
      have hge := (hCS u w hedge).2 hf
      rw [hdiff]
      by_cases hu : X s u <;> by_cases hw : X s w <;> simp [hu, hw]
      · omega
      · omega
      · -- `¬ X u`, `X w`: tightness would make `w → u` residual.
        have hne : s.pot w - s.pot u ≠ cost D u w := by
          intro htight
          exact hu (X_step hw (Or.inr ⟨hedge, hf, htight⟩))
        omega
      · omega
  · -- TightLinks: for a link `i → j`, `rt j ↔ rb i`, so both
    -- endpoints' potentials move by the same amount.
    intro i j hlink
    rw [potStep_f] at hlink
    have hiff : X s (.top j) ↔ X s (.bot i) :=
      link_rt_iff_rb hF hTight hX hlink
    have hold := hTight i j hlink
    unfold State.α State.β at hold ⊢
    rw [potStep_pot, potStep_pot]
    by_cases hj : X s (.top j)
    · simp [hj, hiff.mp hj, hold]
    · have hi : ¬ X s (.bot i) := fun h => hj (hiff.mpr h)
      simp [hj, hi]
      linarith
  · -- Diagonal.
    intro i
    obtain ⟨h01, hunc⟩ := hDiag i
    have hdiff : (potStep D s).β i - (potStep D s).α i =
        (s.β i - s.α i) +
          ((if X s (.bot i) then (0 : ℤ) else 1) -
            (if X s (.top i) then (0 : ℤ) else 1)) := by
      unfold State.α State.β
      rw [potStep_pot, potStep_pot]; ring
    by_cases hrt : X s (.top i) <;> by_cases hrb : X s (.bot i) <;>
      simp only [hrt, hrb, ite_true, ite_false] at hdiff
    · constructor
      · simpa [hdiff] using h01
      · intro hcov
        rw [potStep_f] at hcov
        rw [hdiff]
        simp [hunc hcov]
    · -- `rt i`, `¬ rb i`: `β - α` increases by `1`; NoBadReach forces
      -- the old value to be `0`, and uncovered is impossible since
      -- then `rt i ↔ rb i`.
      have hold : s.β i - s.α i = 0 := by
        rcases h01 with h | h
        · exact h
        · exfalso
          exact hrb (noBadReach hF hCS hTight hDiag hsrc hX (by linarith) hrt)
      constructor
      · right
        rw [hdiff, hold]; norm_num
      · intro hcov
        rw [potStep_f] at hcov
        exfalso
        exact hrb ((not_covered_rb_iff_rt hF hDiag hX hcov).mpr hrt)
    · -- `¬ rt i`, `rb i`: `β - α` decreases by `1`; the old value
      -- cannot be `0`, else `rb i → rt i` (reverse diagonal edge if
      -- covered, predecessor analysis if uncovered).
      have hold : s.β i - s.α i = 1 := by
        rcases h01 with h | h
        · exfalso
          have hβα : s.β i = s.α i := by linarith
          cases hcov : covered s.f i with
          | true =>
            exact hrt (rb_imp_rt_of_beta_eq_alpha hβα hcov hrb)
          | false =>
            exact hrt ((not_covered_rb_iff_rt hF hDiag hX hcov).mp hrb)
        · exact h
      constructor
      · left
        rw [hdiff, hold]; norm_num
      · intro _
        rw [hdiff, hold]; norm_num
    · constructor
      · simpa [hdiff] using h01
      · intro hcov
        rw [potStep_f] at hcov
        rw [hdiff]
        simp [hunc hcov]
  · -- potSrc: `src` is reachable, so its potential does not move.
    show (potStep D s).pot .src = 0
    simp only [potStep_pot, X_src, ite_true, add_zero]
    exact hsrc
  · -- potGe: potentials only increase.
    intro u
    rw [potStep_pot]
    split <;> linarith [hGe u]


/-! ## Toggling along a residual path -/

/-- No edge and its reverse are both edges of the network. -/
theorem not_edge_both {u w : Vertex n} (h : edge D u w) : ¬ edge D w u := by
  rcases edge_cases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, hC⟩
  · simp [edge]
  · simp [edge, not_C_self i]
  · simp [edge]
  · simp only [edge_top_bot_iff]
    intro hji
    subst hji
    exact not_C_self _ hC

theorem not_edge_to_src (u : Vertex n) : ¬ edge D u .src := by
  cases u <;> simp [edge]

theorem not_edge_from_snk (w : Vertex n) : ¬ edge D .snk w := by
  cases w <;> simp [edge]

/-- Toggle the flow along the vertex list `l`: for an edge `u → w`,
the new flow is `true` if `(u, w)` is an adjacent pair of `l`
(forward residual edge), `false` if `(w, u)` is an adjacent pair
(reverse residual edge, removing flow), and unchanged otherwise.
Non-edges stay `false`.  At most one direction of a pair is an edge
(`not_edge_both`), so this is exactly toggling the underlying edge
of each adjacent pair. -/
noncomputable def togglePath (D : GreeneData n)
    (f : Vertex n → Vertex n → Bool) (l : List (Vertex n)) :
    Vertex n → Vertex n → Bool :=
  fun u w =>
    if ¬ edge D u w then false
    else if AdjPair l u w then true
    else if AdjPair l w u then false
    else f u w

theorem togglePath_of_not_edge {f : Vertex n → Vertex n → Bool}
    {l : List (Vertex n)} {u w : Vertex n} (h : ¬ edge D u w) :
    togglePath D f l u w = false := by
  unfold togglePath
  simp [h]

theorem togglePath_of_adj {f : Vertex n → Vertex n → Bool}
    {l : List (Vertex n)} {u w : Vertex n} (hedge : edge D u w)
    (hadj : AdjPair l u w) : togglePath D f l u w = true := by
  unfold togglePath
  simp [hedge, hadj]

theorem togglePath_of_adj_rev {f : Vertex n → Vertex n → Bool}
    {l : List (Vertex n)} (hnd : l.Nodup) {u w : Vertex n}
    (hedge : edge D u w) (hadj : AdjPair l w u) :
    togglePath D f l u w = false := by
  unfold togglePath
  simp [hedge, adjPair_not_symm hnd hadj, hadj]

theorem togglePath_eq_f_of_not_adj {f : Vertex n → Vertex n → Bool}
    (hF : FlowOK D f) {l : List (Vertex n)} {u w : Vertex n}
    (h1 : ¬ AdjPair l u w) (h2 : ¬ AdjPair l w u) :
    togglePath D f l u w = f u w := by
  unfold togglePath
  by_cases hedge : edge D u w
  · simp [hedge, h1, h2]
  · simp [hedge, hF.offEdge u w hedge]

/-- The state obtained by toggling the flow along `l`, potentials
unchanged. -/
noncomputable def augPath {D : GreeneData n} (s : State D) (l : List (Vertex n)) :
    State D :=
  ⟨togglePath D s.f l, s.pot⟩

@[simp] theorem augPath_f (s : State D) (l : List (Vertex n)) :
    (augPath s l).f = togglePath D s.f l := rfl

@[simp] theorem augPath_pot (s : State D) (l : List (Vertex n)) :
    (augPath s l).pot = s.pot := rfl

theorem augPath_q (s : State D) (l : List (Vertex n)) :
    (augPath s l).q = s.q := rfl

/-- The `ℤ`-valued indicator of a flow on a vertex pair. -/
private def ind (f : Vertex n → Vertex n → Bool) (u w : Vertex n) : ℤ :=
  if f u w then 1 else 0

private theorem cast_sum_ind (g : Vertex n → Vertex n → Bool) (x : Vertex n) :
    ((∑ u, if g u x then 1 else 0 : ℕ) : ℤ) = ∑ u, ind g u x := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ => by
    cases h : g u x <;> simp [ind, h]

private theorem cast_sum_ind_out (g : Vertex n → Vertex n → Bool)
    (x : Vertex n) :
    ((∑ w, if g x w then 1 else 0 : ℕ) : ℤ) = ∑ w, ind g x w := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun w _ => by
    cases h : g x w <;> simp [ind, h]

section Augment

variable {s : State D} {l : List (Vertex n)}

/-- The signed incidence identity for toggling: at each ordered pair,
the change in flow indicator minus the change in the reverse
direction is `[adjacent] - [reverse adjacent]`.  Summed over one
endpoint this gives conservation (interior vertices) and the value
increase (at `src`). -/
private theorem delta_sub_delta (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) (u w : Vertex n) :
    (ind (togglePath D s.f l) u w - ind s.f u w) -
        (ind (togglePath D s.f l) w u - ind s.f w u) =
      (if AdjPair l u w then (1 : ℤ) else 0) -
        (if AdjPair l w u then (1 : ℤ) else 0) := by
  have hF := hInv.flowOK
  by_cases h1 : AdjPair l u w
  · have h2 : ¬ AdjPair l w u := adjPair_not_symm hnd h1
    rcases chain_adjPair hchain h1 with ⟨hedge, hf, -⟩ | ⟨hedge, hf, -⟩
    · -- forward residual edge `u → w`
      have ht1 : togglePath D s.f l u w = true := togglePath_of_adj hedge h1
      have ht2 : togglePath D s.f l w u = false :=
        togglePath_of_not_edge (not_edge_both hedge)
      have hf2 : s.f w u = false := hF.offEdge _ _ (not_edge_both hedge)
      simp [ind, ht1, ht2, hf, hf2, h1, h2]
    · -- reverse residual edge: underlying edge `w → u` loses flow
      have ht1 : togglePath D s.f l u w = false :=
        togglePath_of_not_edge (not_edge_both hedge)
      have ht2 : togglePath D s.f l w u = false :=
        togglePath_of_adj_rev hnd hedge h1
      have hf1 : s.f u w = false := hF.offEdge _ _ (not_edge_both hedge)
      simp [ind, ht1, ht2, hf, hf1, h1, h2]
  · by_cases h2 : AdjPair l w u
    · rcases chain_adjPair hchain h2 with ⟨hedge, hf, -⟩ | ⟨hedge, hf, -⟩
      · -- forward residual edge `w → u`
        have ht1 : togglePath D s.f l u w = false :=
          togglePath_of_not_edge (not_edge_both hedge)
        have ht2 : togglePath D s.f l w u = true := togglePath_of_adj hedge h2
        have hf1 : s.f u w = false := hF.offEdge _ _ (not_edge_both hedge)
        simp [ind, ht1, ht2, hf, hf1, h1, h2]
      · -- reverse residual edge: underlying edge `u → w` loses flow
        have ht1 : togglePath D s.f l u w = false :=
          togglePath_of_adj_rev hnd hedge h2
        have ht2 : togglePath D s.f l w u = false :=
          togglePath_of_not_edge (not_edge_both hedge)
        have hf2 : s.f w u = false := hF.offEdge _ _ (not_edge_both hedge)
        simp [ind, ht1, ht2, hf, hf2, h1, h2]
    · have ht1 : togglePath D s.f l u w = s.f u w :=
        togglePath_eq_f_of_not_adj hF h1 h2
      have ht2 : togglePath D s.f l w u = s.f w u :=
        togglePath_eq_f_of_not_adj hF h2 h1
      simp [ind, ht1, ht2, h1, h2]

/-- Net flow change at a vertex `x` under toggling along a
`src`-to-`snk` chain: inflow minus outflow changes by
`[x = snk] - [x = src]`. -/
private theorem augPath_net (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) (hhead : l.head? = some .src) (hlast : l.getLast? = some .snk) (x : Vertex n) :
    ((∑ u, ind (togglePath D s.f l) u x) -
        ∑ w, ind (togglePath D s.f l) x w) -
      ((∑ u, ind s.f u x) - ∑ w, ind s.f x w) =
    (if x = .snk then (1 : ℤ) else 0) -
      (if x = .src then (1 : ℤ) else 0) := by
  have h1 : (∑ u, ((ind (togglePath D s.f l) u x - ind s.f u x) -
        (ind (togglePath D s.f l) x u - ind s.f x u))) =
      (if x = .snk then (1 : ℤ) else 0) -
        (if x = .src then (1 : ℤ) else 0) := by
    rw [Finset.sum_congr rfl fun u _ => delta_sub_delta hInv hnd hchain u x,
      Finset.sum_sub_distrib]
    exact adjPair_pred_sub_succ hnd hhead hlast x
  have h2 : (∑ u, ((ind (togglePath D s.f l) u x - ind s.f u x) -
        (ind (togglePath D s.f l) x u - ind s.f x u))) =
      ((∑ u, ind (togglePath D s.f l) u x) -
          ∑ w, ind (togglePath D s.f l) x w) -
        ((∑ u, ind s.f u x) - ∑ w, ind s.f x w) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [h2] at h1
  exact h1

/-- Toggling along a `src`-to-`snk` residual chain preserves I0:
off-edge pairs stay `false` by definition, and conservation at
`top i` / `bot i` follows from the net-change identity (both are
interior vertices). -/
theorem augPath_flowOK (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) (hhead : l.head? = some .src) (hlast : l.getLast? = some .snk) : FlowOK D (augPath s l).f := by
  have hF := hInv.flowOK
  refine ⟨fun u w h => togglePath_of_not_edge h, ?_, ?_⟩
  · intro i
    have hold : (∑ u, ind s.f u (.top i)) =
        ∑ w, ind s.f (.top i) w := by
      rw [← cast_sum_ind, ← cast_sum_ind_out, hF.consTop i]
    have hnet := augPath_net hInv hnd hchain hhead hlast (.top i)
    simp only [reduceCtorEq, ite_false, sub_self] at hnet
    have hnew : (∑ u, ind (togglePath D s.f l) u (.top i)) =
        ∑ w, ind (togglePath D s.f l) (.top i) w := by linarith
    have hcast : ((∑ u, if togglePath D s.f l u (.top i) then 1 else 0 : ℕ) : ℤ) =
        ((∑ w, if togglePath D s.f l (.top i) w then 1 else 0 : ℕ) : ℤ) := by
      rw [cast_sum_ind, cast_sum_ind_out]
      exact hnew
    exact_mod_cast hcast
  · intro i
    have hold : (∑ u, ind s.f u (.bot i)) =
        ∑ w, ind s.f (.bot i) w := by
      rw [← cast_sum_ind, ← cast_sum_ind_out, hF.consBot i]
    have hnet := augPath_net hInv hnd hchain hhead hlast (.bot i)
    simp only [reduceCtorEq, ite_false, sub_self] at hnet
    have hnew : (∑ u, ind (togglePath D s.f l) u (.bot i)) =
        ∑ w, ind (togglePath D s.f l) (.bot i) w := by linarith
    have hcast : ((∑ u, if togglePath D s.f l u (.bot i) then 1 else 0 : ℕ) : ℤ) =
        ((∑ w, if togglePath D s.f l (.bot i) w then 1 else 0 : ℕ) : ℤ) := by
      rw [cast_sum_ind, cast_sum_ind_out]
      exact hnew
    exact_mod_cast hcast

/-- Toggling preserves I1: toggled edges are tight (residual path
edges), untoggled edges keep the old CS. -/
theorem augPath_cs (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) : CS (augPath s l) := by
  have hF := hInv.flowOK
  intro u w hedge
  by_cases h1 : AdjPair l u w
  · have ht : togglePath D s.f l u w = true := togglePath_of_adj hedge h1
    rcases chain_adjPair hchain h1 with ⟨-, -, htight⟩ | ⟨hedge', -, -⟩
    · constructor
      · intro h; rw [augPath_f, ht] at h; exact Bool.noConfusion h
      · intro _
        show s.pot w - s.pot u ≥ cost D u w
        rw [htight]
    · exact absurd hedge' (not_edge_both hedge)
  · by_cases h2 : AdjPair l w u
    · have ht : togglePath D s.f l u w = false :=
        togglePath_of_adj_rev hnd hedge h2
      rcases chain_adjPair hchain h2 with ⟨hedge', -, -⟩ | ⟨-, -, htight⟩
      · exact absurd hedge' (not_edge_both hedge)
      · constructor
        · intro _
          show s.pot w - s.pot u ≤ cost D u w
          rw [htight]
        · intro h; rw [augPath_f, ht] at h; exact Bool.noConfusion h
    · have ht : togglePath D s.f l u w = s.f u w :=
        togglePath_eq_f_of_not_adj hF h1 h2
      constructor
      · intro h
        rw [augPath_f, ht] at h
        exact (hInv.cs u w hedge).1 h
      · intro h
        rw [augPath_f, ht] at h
        exact (hInv.cs u w hedge).2 h

/-- Toggling preserves I2: a new link is a forward residual edge,
hence tight; an old link keeps its tightness; a removed link is no
longer a link. -/
theorem augPath_tightLinks (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) : TightLinks (augPath s l) := by
  have hF := hInv.flowOK
  intro i j hlink
  have hedge : edge D (.bot i) (.top j) := by
    by_contra hne
    rw [link, augPath_f, togglePath_of_not_edge hne] at hlink
    exact Bool.noConfusion hlink
  show s.α j - s.β i = cost D (.bot i) (.top j)
  by_cases h1 : AdjPair l (.bot i) (.top j)
  · rcases chain_adjPair hchain h1 with ⟨-, -, htight⟩ | ⟨hedge', -, -⟩
    · unfold State.α State.β
      exact htight
    · exact absurd hedge' (not_edge_both hedge)
  · by_cases h2 : AdjPair l (.top j) (.bot i)
    · rw [link, augPath_f, togglePath_of_adj_rev hnd hedge h2] at hlink
      exact Bool.noConfusion hlink
    · have ht : togglePath D s.f l (.bot i) (.top j) = s.f (.bot i) (.top j) :=
        togglePath_eq_f_of_not_adj hF h1 h2
      rw [link, augPath_f, ht] at hlink
      exact hInv.tightLinks i j hlink

/-- Toggling preserves I3: potentials are unchanged, and if `i`
becomes uncovered it was covered and the reverse diagonal edge
`bot i → top i` is on the path, hence tight, so `β i = α i`. -/
theorem augPath_diagonal (hInv : Inv s) (_hnd : l.Nodup) (hchain : l.IsChain (residual D s)) : Diagonal (augPath s l) := by
  have hF := hInv.flowOK
  intro i
  obtain ⟨h01, hunc⟩ := hInv.diagonal i
  refine ⟨h01, ?_⟩
  intro hcov
  rw [covered, augPath_f] at hcov
  by_cases hold : covered s.f i = false
  · exact hunc hold
  · have hcovold : covered s.f i = true := by
      cases h : covered s.f i with
      | false => exact absurd h hold
      | true => rfl
    by_cases h1 : AdjPair l (.top i) (.bot i)
    · rw [togglePath_of_adj (by simp [edge]) h1] at hcov
      exact Bool.noConfusion hcov
    · by_cases h2 : AdjPair l (.bot i) (.top i)
      · rcases chain_adjPair hchain h2 with ⟨hedge, -, -⟩ | ⟨-, -, htight⟩
        · exact absurd hedge (by simp [edge, not_C_self i])
        · show s.β i - s.α i = 0
          unfold State.α State.β
          have hcost : cost D (.top i) (.bot i) = 0 := cost_top_bot i i
          linarith
      · have ht : togglePath D s.f l (.top i) (.bot i) = s.f (.top i) (.bot i) :=
          togglePath_eq_f_of_not_adj hF h1 h2
        rw [ht] at hcov
        have hcovold' : s.f (.top i) (.bot i) = true := hcovold
        rw [hcovold'] at hcov
        exact Bool.noConfusion hcov

/-- Toggling along a `src`-to-`snk` residual chain preserves `Inv`. -/
theorem augPath_inv (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) (hhead : l.head? = some .src) (hlast : l.getLast? = some .snk) : Inv (augPath s l) :=
  ⟨augPath_flowOK hInv hnd hchain hhead hlast,
    augPath_cs hInv hnd hchain,
    augPath_tightLinks hInv hnd hchain,
    augPath_diagonal hInv hnd hchain,
    hInv.potSrc, hInv.potGe⟩

/-- Outflow from `src` is the value, as an indicator sum. -/
private theorem sum_ind_src {g : Vertex n → Vertex n → Bool}
    (hF : FlowOK D g) : (∑ w, ind g .src w) = (value g : ℤ) := by
  rw [Vertex.sum_vertex]
  have h1 : ind g .src .src = 0 := by
    have hf : g .src .src = false := hF.offEdge _ _ (not_edge_to_src .src)
    simp [ind, hf]
  have h2 : ∀ i, ind g .src (.bot i) = 0 := fun i => by
    have hf : g .src (.bot i) = false := hF.offEdge _ _ (by simp [edge])
    simp [ind, hf]
  have h3 : ind g .src .snk = 0 := by
    have hf : g .src .snk = false := hF.offEdge _ _ (by simp [edge])
    simp [ind, hf]
  rw [h1, Finset.sum_eq_zero (fun i _ => h2 i), h3]
  simp only [zero_add, add_zero]
  rw [value_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    cases h : g .src (.top i) <;> simp [ind, start, h]

/-- Toggling along a `src`-to-`snk` chain increases the value by `1`:
net change at `src` is `-1`, inflow to `src` is `0` before and
after, so outflow (the value) increases by `1`. -/
theorem augPath_value (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) (hhead : l.head? = some .src) (hlast : l.getLast? = some .snk) : (augPath s l).value = s.value + 1 := by
  have hF := hInv.flowOK
  have hF' := augPath_flowOK hInv hnd hchain hhead hlast
  have hnet := augPath_net hInv hnd hchain hhead hlast .src
  have hin : (∑ u, ind (togglePath D s.f l) u .src) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      simp [ind, togglePath_of_not_edge (not_edge_to_src u)]
  have hin0 : (∑ u, ind s.f u .src) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      simp [ind, hF.offEdge _ _ (not_edge_to_src u)]
  rw [hin, hin0, ← augPath_f, sum_ind_src hF, sum_ind_src hF'] at hnet
  simp only [reduceCtorEq, ite_false, ite_true] at hnet
  have hcast : (value (augPath s l).f : ℤ) = (value s.f : ℤ) + 1 := by
    linarith
  have hnat : value (augPath s l).f = value s.f + 1 := by
    exact_mod_cast hcast
  exact hnat

/-- Toggling along a `src`-to-`snk` chain changes the cost by `σ`:
each adjacent pair contributes the tight potential difference, and
these telescope to `pot snk - pot src = σ`.  Equivalently the cost
drops by `q`. -/
theorem augPath_costF (hInv : Inv s) (hnd : l.Nodup) (hchain : l.IsChain (residual D s)) (hhead : l.head? = some .src) (hlast : l.getLast? = some .snk) : (augPath s l).costF = s.costF + s.σ := by
  have hF := hInv.flowOK
  -- Pointwise: the pair `(u, w)`, `(w, u)` together contributes the
  -- potential difference along whichever direction is adjacent.
  have hterm : ∀ u w : Vertex n,
      (ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w +
          (ind (togglePath D s.f l) w u - ind s.f w u) * cost D w u =
        (if AdjPair l u w then s.pot w - s.pot u else 0) +
          (if AdjPair l w u then s.pot u - s.pot w else 0) := by
    intro u w
    by_cases h1 : AdjPair l u w
    · have h2 : ¬ AdjPair l w u := adjPair_not_symm hnd h1
      rcases chain_adjPair hchain h1 with ⟨hedge, hf, htight⟩ | ⟨hedge, hf, htight⟩
      · have ht1 : togglePath D s.f l u w = true := togglePath_of_adj hedge h1
        have ht2 : togglePath D s.f l w u = false :=
          togglePath_of_not_edge (not_edge_both hedge)
        have hf2 : s.f w u = false := hF.offEdge _ _ (not_edge_both hedge)
        simp [ind, ht1, ht2, hf, hf2, h1, h2]
        linarith
      · have ht1 : togglePath D s.f l u w = false :=
          togglePath_of_not_edge (not_edge_both hedge)
        have ht2 : togglePath D s.f l w u = false :=
          togglePath_of_adj_rev hnd hedge h1
        have hf1 : s.f u w = false := hF.offEdge _ _ (not_edge_both hedge)
        simp [ind, ht1, ht2, hf, hf1, h1, h2]
        linarith
    · by_cases h2 : AdjPair l w u
      · rcases chain_adjPair hchain h2 with ⟨hedge, hf, htight⟩ | ⟨hedge, hf, htight⟩
        · have ht1 : togglePath D s.f l u w = false :=
            togglePath_of_not_edge (not_edge_both hedge)
          have ht2 : togglePath D s.f l w u = true := togglePath_of_adj hedge h2
          have hf1 : s.f u w = false := hF.offEdge _ _ (not_edge_both hedge)
          simp [ind, ht1, ht2, hf, hf1, h1, h2]
          linarith
        · have ht1 : togglePath D s.f l u w = false :=
            togglePath_of_adj_rev hnd hedge h2
          have ht2 : togglePath D s.f l w u = false :=
            togglePath_of_not_edge (not_edge_both hedge)
          have hf2 : s.f w u = false := hF.offEdge _ _ (not_edge_both hedge)
          simp [ind, ht1, ht2, hf, hf2, h1, h2]
          linarith
      · have ht1 : togglePath D s.f l u w = s.f u w :=
          togglePath_eq_f_of_not_adj hF h1 h2
        have ht2 : togglePath D s.f l w u = s.f w u :=
          togglePath_eq_f_of_not_adj hF h2 h1
        simp [ind, ht1, ht2, h1, h2]
  -- The cost change as a double sum of indicator changes.
  have hS : costF D (togglePath D s.f l) - costF D s.f =
      ∑ u, ∑ w, (ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w := by
    unfold costF
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        cases h1 : togglePath D s.f l u w <;> cases h2 : s.f u w <;>
          simp [ind, h1, h2]
  -- Twice the cost change equals twice the telescoping sum.
  have hT : (∑ u, ∑ w, (ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w) =
      ∑ u, ∑ w, (if AdjPair l u w then s.pot w - s.pot u else 0) := by
    have hswap1 : (∑ u, ∑ w,
          (ind (togglePath D s.f l) w u - ind s.f w u) * cost D w u) =
        ∑ u, ∑ w, (ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w :=
      Finset.sum_comm
    have hswap2 : (∑ u, ∑ w,
          (if AdjPair l w u then s.pot u - s.pot w else 0)) =
        ∑ u, ∑ w, (if AdjPair l u w then s.pot w - s.pot u else 0) :=
      Finset.sum_comm
    have hdouble : 2 * (∑ u, ∑ w,
          (ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w) =
        2 * (∑ u, ∑ w, (if AdjPair l u w then s.pot w - s.pot u else 0)) := by
      calc 2 * (∑ u, ∑ w,
              (ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w)
          = (∑ u, ∑ w, (ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w) +
              ∑ u, ∑ w, (ind (togglePath D s.f l) w u - ind s.f w u) * cost D w u := by
            rw [hswap1]; ring
        _ = ∑ u, ∑ w, ((ind (togglePath D s.f l) u w - ind s.f u w) * cost D u w +
              (ind (togglePath D s.f l) w u - ind s.f w u) * cost D w u) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib.symm
        _ = ∑ u, ∑ w, ((if AdjPair l u w then s.pot w - s.pot u else 0) +
              (if AdjPair l w u then s.pot u - s.pot w else 0)) :=
            Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun w _ => hterm u w
        _ = (∑ u, ∑ w, (if AdjPair l u w then s.pot w - s.pot u else 0)) +
              ∑ u, ∑ w, (if AdjPair l w u then s.pot u - s.pot w else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
        _ = 2 * (∑ u, ∑ w, (if AdjPair l u w then s.pot w - s.pot u else 0)) := by
            rw [hswap2]; ring
    linarith
  -- The telescoping sum is `pot snk - pot src`.
  have htele : (∑ u, ∑ w, (if AdjPair l u w then s.pot w - s.pot u else 0)) =
      s.pot .snk - s.pot .src := by
    have hexp : (∑ u, ∑ w, (if AdjPair l u w then s.pot w - s.pot u else 0)) =
        (∑ u, ∑ w, (if AdjPair l u w then s.pot w else 0)) -
          ∑ u, ∑ w, (if AdjPair l u w then s.pot u else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by
          by_cases h : AdjPair l u w <;> simp [h]
    have hfirst : (∑ u, ∑ w, (if AdjPair l u w then s.pot w else 0)) =
        ∑ x, s.pot x * (∑ u, if AdjPair l u x then (1 : ℤ) else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by
          by_cases h : AdjPair l u x <;> simp [h]
    have hsecond : (∑ u, ∑ w, (if AdjPair l u w then s.pot u else 0)) =
        ∑ x, s.pot x * (∑ w, if AdjPair l x w then (1 : ℤ) else 0) := by
      exact Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by
          by_cases h : AdjPair l x w <;> simp [h]
    have hsum : (∑ x, s.pot x * (∑ u, if AdjPair l u x then (1 : ℤ) else 0)) -
          (∑ x, s.pot x * (∑ w, if AdjPair l x w then (1 : ℤ) else 0)) =
        s.pot .snk - s.pot .src := by
      rw [← Finset.sum_sub_distrib]
      have hterm2 : ∀ x : Vertex n,
          s.pot x * (∑ u, if AdjPair l u x then (1 : ℤ) else 0) -
              s.pot x * (∑ w, if AdjPair l x w then (1 : ℤ) else 0) =
            (if x = .snk then s.pot x else 0) -
              (if x = .src then s.pot x else 0) := by
        intro x
        have hcount := adjPair_pred_sub_succ hnd hhead hlast x
        have : s.pot x * (∑ u, if AdjPair l u x then (1 : ℤ) else 0) -
              s.pot x * (∑ w, if AdjPair l x w then (1 : ℤ) else 0) =
            s.pot x * ((if x = .snk then (1 : ℤ) else 0) -
              (if x = .src then (1 : ℤ) else 0)) := by
          rw [← mul_sub, hcount]
        rw [this]
        by_cases h1 : x = .snk <;> by_cases h2 : x = .src <;> simp [h1, h2]
      rw [Finset.sum_congr rfl fun x _ => hterm2 x, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']
    rw [hexp, hfirst, hsecond, hsum]
  show costF D (togglePath D s.f l) = costF D s.f + s.σ
  have hsrc : s.pot .src = 0 := hInv.potSrc
  unfold State.σ
  linarith [hS, hT, htele]

end Augment


/-! ## The augment step, the full step, and the measure -/

/-- Augment step: if `snk` is reachable in the residual graph, toggle
the flow along a chosen nodup residual chain from `src` to `snk`
(`X_exists_simple_path_cons`); otherwise do nothing. -/
noncomputable def augStep (D : GreeneData n) (s : State D) : State D :=
  if h : X s .snk then
    augPath s (Vertex.src :: Classical.choose (X_exists_simple_path_cons h))
  else s

/-- Specification of the augment step when `snk` is reachable: it is
toggling along some nodup residual `src`-to-`snk` chain. -/
theorem augStep_spec {s : State D} (hX : X s .snk) :
    ∃ l : List (Vertex n), l.Nodup ∧ l.IsChain (residual D s) ∧
      l.head? = some .src ∧ l.getLast? = some .snk ∧
      augStep D s = augPath s l := by
  obtain ⟨hnd, hchain, hlast⟩ :=
    Classical.choose_spec (X_exists_simple_path_cons hX)
  refine ⟨Vertex.src :: Classical.choose (X_exists_simple_path_cons hX),
    hnd, hchain, rfl, ?_, ?_⟩
  · rw [List.getLast?_eq_getLast_of_ne_nil (by simp), hlast]
  · simp only [augStep, hX, dite_true]

theorem augStep_of_not_X {s : State D} (hX : ¬ X s .snk) :
    augStep D s = s := by
  simp only [augStep, hX, dite_false]

theorem augStep_inv {s : State D} (hInv : Inv s) (hX : X s .snk) :
    Inv (augStep D s) := by
  obtain ⟨l, hnd, hchain, hhead, hlast, heq⟩ := augStep_spec hX
  rw [heq]
  exact augPath_inv hInv hnd hchain hhead hlast

theorem augStep_value {s : State D} (hInv : Inv s) (hX : X s .snk) :
    (augStep D s).value = s.value + 1 := by
  obtain ⟨l, hnd, hchain, hhead, hlast, heq⟩ := augStep_spec hX
  rw [heq]
  exact augPath_value hInv hnd hchain hhead hlast

theorem augStep_q (s : State D) : (augStep D s).q = s.q := by
  by_cases hX : X s .snk
  · obtain ⟨l, -, -, -, -, heq⟩ := augStep_spec hX
    rw [heq]
    exact augPath_q s l
  · rw [augStep_of_not_X hX]

/-- The augment step changes the cost by `σ`, i.e. drops it by `q`. -/
theorem augStep_costF {s : State D} (hInv : Inv s) (hX : X s .snk) :
    (augStep D s).costF = s.costF + s.σ := by
  obtain ⟨l, hnd, hchain, hhead, hlast, heq⟩ := augStep_spec hX
  rw [heq]
  exact augPath_costF hInv hnd hchain hhead hlast

theorem augStep_costF_sub_q {s : State D} (hInv : Inv s) (hX : X s .snk) :
    (augStep D s).costF = s.costF - s.q := by
  rw [augStep_costF hInv hX]
  unfold State.q
  ring

/-- The full step: fixed once the value reaches `n`; otherwise
augment if `snk` is residual-reachable, else raise potentials. -/
noncomputable def step (D : GreeneData n) (s : State D) : State D :=
  if value s.f = n then s
  else if X s .snk then augStep D s
  else potStep D s

/-- The grid move recorded by a step at `s` (meaningful while
`s.value < n`): `R` for augment, `D` for potential raise. -/
noncomputable def moveOf (D : GreeneData n) (s : State D) : Grid.Move :=
  if X s .snk then .R else .D

/-- Termination measure `(n - value) + q.toNat`; initially `2n + 1`,
decreasing by exactly `1` per step while `value < n`. -/
def measure {D : GreeneData n} (s : State D) : ℕ :=
  (n - s.value) + s.q.toNat

theorem value_le_state (s : State D) : s.value ≤ n := value_le s.f

theorem measure_s0 : measure (s0 D) = 2 * n + 1 := by
  unfold measure
  rw [s0_value, s0_q,
    show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]
  omega

theorem value_eq_of_measure_eq_zero {s : State D} (h : measure s = 0) :
    s.value = n := by
  unfold measure at h
  have hv := value_le_state s
  omega

theorem step_eq_self_of_value_eq {s : State D} (h : s.value = n) :
    step D s = s := by
  simp only [step, show value s.f = n from h, ite_true]

theorem step_of_X {s : State D} (hv : s.value ≠ n) (hX : X s .snk) :
    step D s = augStep D s := by
  simp only [step, show ¬ value s.f = n from hv, ite_false, hX, ite_true]

theorem step_of_not_X {s : State D} (hv : s.value ≠ n) (hX : ¬ X s .snk) :
    step D s = potStep D s := by
  simp only [step, show ¬ value s.f = n from hv, ite_false, hX, ite_false]

theorem moveOf_of_X {s : State D} (hX : X s .snk) :
    moveOf D s = .R := by
  simp only [moveOf, hX, ite_true]

theorem moveOf_of_not_X {s : State D} (hX : ¬ X s .snk) :
    moveOf D s = .D := by
  simp only [moveOf, hX, ite_false]

/-- `0 ≤ q` at an invariant state with `value < n` (I5). -/
theorem q_nonneg_of_inv {s : State D} (hInv : Inv s) (hv : s.value < n) :
    0 ≤ s.q :=
  q_nonneg_of_value_lt hInv.flowOK hInv.cs hInv.potSrc hInv.tightLinks
    hInv.diagonal hv

/-- `q ≤ n + 1` at an invariant state. -/
theorem q_le_of_inv {s : State D} (hInv : Inv s) : s.q ≤ (n : ℤ) + 1 :=
  q_le_of_potGe hInv.potGe

/-- The step preserves `Inv`. -/
theorem step_inv {s : State D} (hInv : Inv s) : Inv (step D s) := by
  by_cases hv : s.value = n
  · rw [step_eq_self_of_value_eq hv]
    exact hInv
  · by_cases hX : X s .snk
    · rw [step_of_X hv hX]
      exact augStep_inv hInv hX
    · rw [step_of_not_X hv hX]
      exact potStep_inv hInv hX

/-- Augment case of the step: value `+1`, `q` unchanged, cost drops
by `q`, move `R`. -/
theorem step_value_of_X {s : State D} (hInv : Inv s) (hv : s.value < n)
    (hX : X s .snk) : (step D s).value = s.value + 1 := by
  rw [step_of_X (ne_of_lt hv) hX]
  exact augStep_value hInv hX

theorem step_q_of_X {s : State D} (hv : s.value < n) (hX : X s .snk) :
    (step D s).q = s.q := by
  rw [step_of_X (ne_of_lt hv) hX]
  exact augStep_q s

theorem step_costF_of_X {s : State D} (hInv : Inv s) (hv : s.value < n)
    (hX : X s .snk) : (step D s).costF = s.costF - s.q := by
  rw [step_of_X (ne_of_lt hv) hX]
  exact augStep_costF_sub_q hInv hX

/-- Potential case of the step: value unchanged, `q` decreases by
`1`, cost unchanged, move `D`.  Moreover `q ≥ 1` in this case: the
next state still satisfies `Inv` with value `< n`, so its
`q - 1 ≥ 0` by I5. -/
theorem step_value_of_not_X {s : State D} (hv : s.value < n)
    (hX : ¬ X s .snk) : (step D s).value = s.value := by
  rw [step_of_not_X (ne_of_lt hv) hX]
  exact potStep_value

theorem step_q_of_not_X {s : State D} (hv : s.value < n)
    (hX : ¬ X s .snk) : (step D s).q = s.q - 1 := by
  rw [step_of_not_X (ne_of_lt hv) hX]
  exact potStep_q hX

theorem step_costF_of_not_X {s : State D} (hv : s.value < n)
    (hX : ¬ X s .snk) : (step D s).costF = s.costF := by
  rw [step_of_not_X (ne_of_lt hv) hX]
  exact potStep_costF

theorem q_pos_of_not_X {s : State D} (hInv : Inv s) (hv : s.value < n)
    (hX : ¬ X s .snk) : 1 ≤ s.q := by
  have hInv' := potStep_inv hInv hX
  have hq' : 0 ≤ (potStep D s).q :=
    q_nonneg_of_inv hInv' (by rw [potStep_value]; exact hv)
  rw [potStep_q hX] at hq'
  linarith

/-- The measure decreases by exactly `1` per step while `value < n`. -/
theorem step_measure {s : State D} (hInv : Inv s) (hv : s.value < n) :
    measure (step D s) + 1 = measure s := by
  by_cases hX : X s .snk
  · unfold measure
    rw [step_value_of_X hInv hv hX, step_q_of_X hv hX]
    omega
  · have hq1 : 1 ≤ s.q := q_pos_of_not_X hInv hv hX
    have htoNat : (s.q - 1).toNat + 1 = s.q.toNat := by
      have h1 : ((s.q - 1).toNat : ℤ) = s.q - 1 :=
        Int.toNat_of_nonneg (by linarith)
      have h2 : (s.q.toNat : ℤ) = s.q :=
        Int.toNat_of_nonneg (by linarith)
      omega
    unfold measure
    rw [step_value_of_not_X hv hX, step_q_of_not_X hv hX]
    omega

end GreeneKleitman
