module

public import GreeneKleitman.Flow

@[expose] public section

/-!
# OPAC-021/022: optimality from complementary slackness

This module proves the consequences of I1 (`CS`) needed downstream
(proof design §5.3 and the derived bound I5 of §5.7):

* `costF_sub_costF_ge_of_CS`: the CS comparison
  `costF D f' - costF D s.f ≥ s.σ * (value f' - value s.f)` for any
  competing flow `f'` satisfying I0.  The proof is termwise over all
  vertex pairs (off-edge pairs carry no flow in either flow, so the
  termwise inequality is vacuous there), and the potential part
  telescopes using conservation at every `top i` / `bot i`, the pinned
  source potential, and `#ends = #starts = value`.
* `A'flow_le_of_CS`: if moreover `0 ≤ s.q`, then
  `(A'flow D k : ℤ) ≤ -costF D s.f + s.q * (k - value s.f)` for every
  `k`; in particular (`neg_costF_toNat_eq_A'flow_value`) at
  `k = value s.f` the state's flow is optimal:
  `(-costF D s.f).toNat = A'flow D (value s.f)`.
* `sigma_le_zero_of_value_lt` (I5): at a state satisfying I0–I3 with
  `value s.f < n`, one has `s.σ ≤ 0`, i.e. `0 ≤ s.q`.
* `q_le_of_potGe`: potentials above their initial values give
  `s.q ≤ n + 1`.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {D : GreeneData n}

/-! ## Flow indicators and boundary counts -/

/-- The `ℤ`-valued indicator of a flow on a vertex pair. -/
private def ind (f : Vertex n → Vertex n → Bool) (u w : Vertex n) : ℤ :=
  if f u w then 1 else 0

private theorem ind_eq_zero_of_f_eq_false {f : Vertex n → Vertex n → Bool}
    {u w : Vertex n} (h : f u w = false) : ind f u w = 0 := by
  simp [ind, h]

private theorem sum_ind_in (f : Vertex n → Vertex n → Bool) (x : Vertex n) :
    (∑ u, ind f u x) =
      ((∑ u, if f u x then (1 : ℕ) else 0 : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : f u x = true <;> simp [ind, h]

private theorem sum_ind_out (f : Vertex n → Vertex n → Bool) (x : Vertex n) :
    (∑ w, ind f x w) =
      ((∑ w, if f x w then (1 : ℕ) else 0 : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : f x w = true <;> simp [ind, h]

/-- Conservation at `top i`, with `ℤ`-valued indicators. -/
private theorem FlowOK.sum_ind_in_top {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) (i : Fin n) :
    (∑ u, ind f u (.top i)) = ∑ w, ind f (.top i) w := by
  rw [sum_ind_in, sum_ind_out, h.consTop i]

/-- Conservation at `bot i`, with `ℤ`-valued indicators. -/
private theorem FlowOK.sum_ind_in_bot {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) (i : Fin n) :
    (∑ u, ind f u (.bot i)) = ∑ w, ind f (.bot i) w := by
  rw [sum_ind_in, sum_ind_out, h.consBot i]

private theorem not_edge_to_src (u : Vertex n) : ¬ edge D u .src := by
  cases u <;> simp [edge]

private theorem not_edge_from_snk (w : Vertex n) : ¬ edge D .snk w := by
  cases w <;> simp [edge]

/-- No flow enters the source. -/
private theorem FlowOK.sum_ind_in_src {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) : (∑ u, ind f u .src) = 0 :=
  Finset.sum_eq_zero fun u _ =>
    ind_eq_zero_of_f_eq_false (h.offEdge u .src (not_edge_to_src u))

/-- No flow leaves the sink. -/
private theorem FlowOK.sum_ind_out_snk {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) : (∑ w, ind f .snk w) = 0 :=
  Finset.sum_eq_zero fun w _ =>
    ind_eq_zero_of_f_eq_false (h.offEdge .snk w (not_edge_from_snk w))

/-- The outflow from the source is the value of the flow. -/
private theorem FlowOK.sum_ind_out_src {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) : (∑ w, ind f .src w) = (value f : ℤ) := by
  rw [Vertex.sum_vertex]
  have h1 : ind f .src .src = 0 :=
    ind_eq_zero_of_f_eq_false (h.offEdge _ _ (not_edge_to_src .src))
  have h2 : ∀ i, ind f .src (.bot i) = 0 := fun i =>
    ind_eq_zero_of_f_eq_false (h.offEdge _ _ (by simp [edge]))
  have h3 : ind f .src .snk = 0 :=
    ind_eq_zero_of_f_eq_false (h.offEdge _ _ (by simp [edge]))
  rw [h1, Finset.sum_eq_zero (fun i _ => h2 i), h3]
  simp only [zero_add, add_zero]
  rw [value_eq_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f .src (.top i) = true <;> simp [ind, start, hi]

/-- The inflow to the sink is the value of the flow (ends = starts). -/
private theorem FlowOK.sum_ind_in_snk {f : Vertex n → Vertex n → Bool}
    (h : FlowOK D f) : (∑ u, ind f u .snk) = (value f : ℤ) := by
  rw [Vertex.sum_vertex]
  have h1 : ind f .src .snk = 0 :=
    ind_eq_zero_of_f_eq_false (h.offEdge _ _ (by simp [edge]))
  have h2 : ∀ i, ind f (.top i) .snk = 0 := fun i =>
    ind_eq_zero_of_f_eq_false (h.offEdge _ _ (by simp [edge]))
  have h3 : ind f .snk .snk = 0 :=
    ind_eq_zero_of_f_eq_false (h.offEdge _ _ (not_edge_from_snk .snk))
  rw [h1, Finset.sum_eq_zero (fun i _ => h2 i), h3]
  simp only [zero_add, add_zero]
  have hval : value f = ∑ i, if isEnd f i then (1 : ℕ) else 0 := by
    rw [h.value_eq_endCount, endCount, Finset.card_filter]
  rw [hval, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f (.bot i) .snk = true <;> simp [ind, isEnd, hi]

/-! ## The CS comparison (§5.3) -/

/-- Termwise CS inequality: on every vertex pair, the cost difference
between a competing flow `f'` and the state's flow dominates the
potential difference times the indicator difference.  Off-edge pairs
carry no flow in either flow, so both sides vanish there; on edges
this is exactly complementary slackness, case-split on which of the
two flows uses the edge. -/
private theorem termwise_le {s : State D} (hf : FlowOK D s.f) (hCS : CS s)
    {f' : Vertex n → Vertex n → Bool} (hf' : FlowOK D f') (u w : Vertex n) :
    (s.pot w - s.pot u) * (ind f' u w - ind s.f u w) ≤
      (if f' u w then cost D u w else 0) -
        (if s.f u w then cost D u w else 0) := by
  cases h' : f' u w with
  | false =>
    cases hs : s.f u w with
    | false => simp [ind, h', hs]
    | true =>
      have hedge : edge D u w := hf.edge_of_f hs
      have hge := (hCS u w hedge).2 hs
      simp only [ind, h', hs, Bool.false_eq_true, ite_false, ite_true]
      linarith
  | true =>
    cases hs : s.f u w with
    | false =>
      have hedge : edge D u w := hf'.edge_of_f h'
      have hle := (hCS u w hedge).1 hs
      simp only [ind, h', hs, Bool.false_eq_true, ite_false, ite_true]
      linarith
    | true => simp [ind, h', hs]

/-- The potential part telescopes: summed over all vertex pairs, the
potential difference times the indicator difference equals
`σ * (value f' - value s.f)`.  Conservation kills the `top i` and
`bot i` contributions, the source potential is pinned at `0`, and the
sink contributes `σ` times the change in value. -/
private theorem potential_sum_eq {s : State D} (hf : FlowOK D s.f)
    (hsrc : potSrc s) {f' : Vertex n → Vertex n → Bool} (hf' : FlowOK D f') :
    (∑ u, ∑ w, (s.pot w - s.pot u) * (ind f' u w - ind s.f u w)) =
      s.σ * ((value f' : ℤ) - (value s.f : ℤ)) := by
  -- Rewrite as a sum over vertices of `pot x * (inflow diff - outflow diff)`.
  have hnet : (∑ u, ∑ w, (s.pot w - s.pot u) * (ind f' u w - ind s.f u w)) =
      ∑ x, s.pot x * ((∑ u, (ind f' u x - ind s.f u x)) -
        ∑ w, (ind f' x w - ind s.f x w)) := by
    have hexp : ∀ u w : Vertex n,
        (s.pot w - s.pot u) * (ind f' u w - ind s.f u w) =
          s.pot w * (ind f' u w - ind s.f u w) -
            s.pot u * (ind f' u w - ind s.f u w) := fun u w => by ring
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl fun w _ => hexp u w)]
    rw [Finset.sum_congr rfl (fun u _ =>
      Finset.sum_sub_distrib (fun w => s.pot w * (ind f' u w - ind s.f u w))
        (fun w => s.pot u * (ind f' u w - ind s.f u w)))]
    rw [Finset.sum_sub_distrib]
    have hRHS : (∑ x, s.pot x * ((∑ u, (ind f' u x - ind s.f u x)) -
          ∑ w, (ind f' x w - ind s.f x w))) =
        (∑ x, s.pot x * ∑ u, (ind f' u x - ind s.f u x)) -
          ∑ x, s.pot x * ∑ w, (ind f' x w - ind s.f x w) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_sub]
    rw [hRHS]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
  rw [hnet, Vertex.sum_vertex]
  -- The net indicator difference at each vertex type.
  have htop : ∀ i : Fin n,
      (∑ u, (ind f' u (.top i) - ind s.f u (.top i))) -
          ∑ w, (ind f' (.top i) w - ind s.f (.top i) w) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hf'.sum_ind_in_top i, hf.sum_ind_in_top i]
    ring
  have hbot : ∀ i : Fin n,
      (∑ u, (ind f' u (.bot i) - ind s.f u (.bot i))) -
          ∑ w, (ind f' (.bot i) w - ind s.f (.bot i) w) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hf'.sum_ind_in_bot i, hf.sum_ind_in_bot i]
    ring
  have hsrcnet :
      (∑ u, (ind f' u .src - ind s.f u .src)) -
          ∑ w, (ind f' .src w - ind s.f .src w) =
        -((value f' : ℤ) - (value s.f : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hf'.sum_ind_in_src, hf.sum_ind_in_src,
      hf'.sum_ind_out_src, hf.sum_ind_out_src]
    ring
  have hsnknet :
      (∑ u, (ind f' u .snk - ind s.f u .snk)) -
          ∑ w, (ind f' .snk w - ind s.f .snk w) =
        (value f' : ℤ) - (value s.f : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hf'.sum_ind_in_snk, hf.sum_ind_in_snk,
      hf'.sum_ind_out_snk, hf.sum_ind_out_snk]
    ring
  rw [hsrcnet, hsnknet,
    Finset.sum_eq_zero (fun i _ => by rw [htop i]; ring),
    Finset.sum_eq_zero (fun i _ => by rw [hbot i]; ring)]
  have hpot_src : s.pot .src = 0 := hsrc
  rw [hpot_src]
  simp only [zero_mul, add_zero, zero_add]
  rfl

/-- **CS comparison** (proof design §5.3).  If the state `s` satisfies
I0, I1 and `pot src = 0`, then every competing flow `f'` satisfying I0
has `costF D f' - costF D s.f ≥ s.σ * (value f' - value s.f)`. -/
theorem costF_sub_costF_ge_of_CS {s : State D} (hf : FlowOK D s.f)
    (hCS : CS s) (hsrc : potSrc s)
    {f' : Vertex n → Vertex n → Bool} (hf' : FlowOK D f') :
    costF D f' - costF D s.f ≥
      s.σ * ((value f' : ℤ) - (value s.f : ℤ)) := by
  have hterm : (∑ u, ∑ w, (s.pot w - s.pot u) * (ind f' u w - ind s.f u w)) ≤
      ∑ u, ∑ w, ((if f' u w then cost D u w else 0) -
        (if s.f u w then cost D u w else 0)) :=
    Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun w _ => termwise_le hf hCS hf' u w
  have hcost : costF D f' - costF D s.f =
      ∑ u, ∑ w, ((if f' u w then cost D u w else 0) -
        (if s.f u w then cost D u w else 0)) := by
    unfold costF
    simp only [← Finset.sum_sub_distrib]
  rw [hcost, ← potential_sum_eq hf hsrc hf']
  exact hterm

/-! ## Optimality of the state's flow -/

/-- For a flow satisfying I0, `-costF` is nonnegative, so its `toNat`
casts back to itself. -/
theorem neg_costF_toNat_cast_of_flowOK {f : Vertex n → Vertex n → Bool}
    (hf : FlowOK D f) : ((-costF D f).toNat : ℤ) = -costF D f := by
  rw [hf.costF_eq]
  simp only [neg_neg]
  exact Int.toNat_of_nonneg (by positivity)

/-- **Upper bound on `A'flow` from CS.**  If `s` satisfies I0, I1,
`pot src = 0` and `0 ≤ s.q` (i.e. `s.σ ≤ 0`), then for every `k`,
`(A'flow D k : ℤ) ≤ -costF D s.f + s.q * (k - value s.f)`.  Indeed an
optimal competing flow `f'` of value `v' ≤ k` satisfies
`-costF f' ≤ -costF s.f + s.q * (v' - value s.f)` by the CS comparison,
and `s.q * (v' - value s.f) ≤ s.q * (k - value s.f)` since `s.q ≥ 0`. -/
theorem A'flow_le_of_CS {s : State D} (hf : FlowOK D s.f) (hCS : CS s)
    (hsrc : potSrc s) (hq : 0 ≤ s.q) (k : ℕ) :
    (A'flow D k : ℤ) ≤
      -costF D s.f + s.q * ((k : ℤ) - (value s.f : ℤ)) := by
  obtain ⟨f', hf', hvk, hEq⟩ := A'flow_attained (D := D) k
  have hcomp := costF_sub_costF_ge_of_CS hf hCS hsrc hf'
  have hσ : s.σ * ((value f' : ℤ) - (value s.f : ℤ)) =
      -(s.q * ((value f' : ℤ) - (value s.f : ℤ))) := by
    simp only [State.q]
    ring
  rw [hσ] at hcomp
  have hvk' : (value f' : ℤ) ≤ (k : ℤ) := by exact_mod_cast hvk
  have hmul : s.q * ((value f' : ℤ) - (value s.f : ℤ)) ≤
      s.q * ((k : ℤ) - (value s.f : ℤ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  have hcast : (A'flow D k : ℤ) = -costF D f' := by
    rw [hEq, neg_costF_toNat_cast_of_flowOK hf']
  rw [hcast]
  linarith

/-- **Optimality at the state's own value** (proof design §5.3): if `s`
satisfies I0, I1, `pot src = 0` and `0 ≤ s.q`, then the state's flow
attains `A'flow` at its own value:
`(-costF D s.f).toNat = A'flow D (value s.f)`. -/
theorem neg_costF_toNat_eq_A'flow_value {s : State D} (hf : FlowOK D s.f)
    (hCS : CS s) (hsrc : potSrc s) (hq : 0 ≤ s.q) :
    (-costF D s.f).toNat = A'flow D (value s.f) := by
  apply le_antisymm
  · exact le_A'flow hf le_rfl
  · have h := A'flow_le_of_CS hf hCS hsrc hq (value s.f)
    simp only [sub_self, mul_zero, add_zero] at h
    rw [← neg_costF_toNat_cast_of_flowOK hf] at h
    exact_mod_cast h

/-- The same optimality statement with the two sides exchanged:
`A'flow D (value s.f) = (-costF D s.f).toNat`. -/
theorem A'flow_value_eq_neg_costF_toNat {s : State D} (hf : FlowOK D s.f)
    (hCS : CS s) (hsrc : potSrc s) (hq : 0 ≤ s.q) :
    A'flow D (value s.f) = (-costF D s.f).toNat :=
  (neg_costF_toNat_eq_A'flow_value hf hCS hsrc hq).symm

/-- Optimality at any `k` equal to the state's value:
`k = value s.f → A'flow D k = (-costF D s.f).toNat`. -/
theorem A'flow_eq_neg_costF_toNat_of_eq_value {s : State D}
    (hf : FlowOK D s.f) (hCS : CS s) (hsrc : potSrc s) (hq : 0 ≤ s.q)
    {k : ℕ} (hk : k = value s.f) :
    A'flow D k = (-costF D s.f).toNat := by
  rw [hk]
  exact A'flow_value_eq_neg_costF_toNat hf hCS hsrc hq

/-! ## I5: `σ ≤ 0` while `value < n`, and the bound `q ≤ n + 1` -/

/-- **I5** (proof design §5.7): at a state satisfying I0–I3 and
`pot src = 0` with `value s.f < n`, one has `s.σ ≤ 0`.

Proof: some `i` is a non-end (else `#ends = n > value`).  Non-end gives
`β i ≥ σ + 1` by I1, while `β i ≤ 1`: if `i` is uncovered then
`β i = α i ≤ 0` by I3 and I1 (uncovered implies non-start); if `i` is
covered and a non-end it has a successor link `i → j`, and I2 gives
`α j = β i + cost (bot i) (top j)` with `α j ≤ 0` (`j` is a non-start)
and `cost ≥ -1`, so `β i ≤ 1`.  Hence `σ + 1 ≤ 1`. -/
theorem sigma_le_zero_of_value_lt {s : State D} (hf : FlowOK D s.f)
    (hCS : CS s) (hsrc : potSrc s) (hTight : TightLinks s)
    (hDiag : Diagonal s) (hval : value s.f < n) : s.σ ≤ 0 := by
  -- Some `i` is a non-end.
  obtain ⟨i, hi⟩ : ∃ i, isEnd s.f i = false := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ i, isEnd s.f i = true := fun i => by
      cases h : isEnd s.f i with
      | false => exact absurd h (hcon i)
      | true => rfl
    have hend : endCount s.f = n := by
      unfold endCount
      rw [Finset.filter_true_of_mem (fun i _ => hall i)]
      simp
    rw [hf.value_eq_endCount, hend] at hval
    exact lt_irrefl n hval
  have hβge : s.σ + 1 ≤ s.β i := hCS.beta_ge_of_isEnd_false hi
  have hβle : s.β i ≤ 1 := by
    cases hcov : covered s.f i with
    | false =>
      -- Uncovered: `β i = α i` by I3, and `α i ≤ 0` since `i` is a
      -- non-start (a start would be covered).
      have hstart : start s.f i = false := by
        cases hs : start s.f i with
        | false => rfl
        | true =>
          rw [hf.covered_of_start hs] at hcov
          exact Bool.noConfusion hcov
      have hα : s.α i ≤ 0 := hCS.alpha_le_zero_of_start_false hsrc hstart
      have hdiag : s.β i - s.α i = 0 := (hDiag i).2 hcov
      linarith
    | true =>
      -- Covered non-end: a successor link `i → j` exists.
      obtain ⟨j, hj⟩ : ∃ j, link s.f i j = true := by
        rcases (hf.covered_iff_end_or_succ i).mp hcov with he | hsucc
        · rw [hi] at he
          exact Bool.noConfusion he
        · exact hsucc
      have htight : s.α j - s.β i = cost D (.bot i) (.top j) := hTight i j hj
      have hα : s.α j ≤ 0 :=
        hCS.alpha_le_zero_of_start_false hsrc (hf.start_eq_false_of_link hj)
      have hcost : (-1 : ℤ) ≤ cost D (.bot i) (.top j) :=
        neg_one_le_cost _ _
      linarith
  linarith

/-- I5 restated for `q = -σ`: while `value s.f < n`, `0 ≤ s.q`. -/
theorem q_nonneg_of_value_lt {s : State D} (hf : FlowOK D s.f)
    (hCS : CS s) (hsrc : potSrc s) (hTight : TightLinks s)
    (hDiag : Diagonal s) (hval : value s.f < n) : 0 ≤ s.q := by
  have h := sigma_le_zero_of_value_lt hf hCS hsrc hTight hDiag hval
  simp only [State.q]
  linarith

/-- Potentials at or above their initial values bound the sink
potential below: `-(n + 1) ≤ s.σ`. -/
theorem sigma_ge_of_potGe {s : State D} (h : potGe s) :
    -((n : ℤ) + 1) ≤ s.σ := by
  have hsnk := h .snk
  rw [initialPot_snk] at hsnk
  exact hsnk

/-- Potentials at or above their initial values give `s.q ≤ n + 1`. -/
theorem q_le_of_potGe {s : State D} (h : potGe s) :
    s.q ≤ (n : ℤ) + 1 := by
  have hσ := sigma_ge_of_potGe h
  simp only [State.q]
  linarith

end GreeneKleitman
