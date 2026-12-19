module

public import GreeneKleitman.Residual
public import GreeneKleitman.Prelim

@[expose] public section

/-!
# OPAC-021/022: level counting `P_q` and the drop lemma

This module (proof design §5.6) defines

* `PqAt s q = #{i | β i = α i ∧ -q + 1 ≤ α i ≤ 0}` for an arbitrary
  integer `q`, and `Pq D s = PqAt s s.q` (Lu's `P_p`, renamed);
* `potStep D s`, the potential-raising step: flow unchanged,
  `pot' w = pot w + (if X s w then 0 else 1)`.  `Step.lean` imports
  this definition.

It proves:

* `Pq_le_D'`: at a state satisfying the invariants with `0 ≤ s.q`,
  `Pq D s ≤ D.D' s.q.toNat`, by taking the level fibres
  `{i | α i = β i = -t}` for `t = 0, …, q - 1`, sorted by index, as
  the `D'` family (each fibre has `desc = card`, the fibres are
  disjoint and pairwise non-semi-overlapping);
* `Pq_le_potStep_add_value` (the drop lemma): if `¬ X s .snk` then
  `Pq D s ≤ Pq D (potStep D s) + s.value`, i.e. `P_q` drops by at
  most the value `v` under a potential step (which sends `q ↦ q - 1`).
  The proof is the global `Δ`-counting argument of design §5.6:
  a per-index lower bound on the indicator change, summed, using
  `∑ i, ([rb i] - [rt i]) = -∑_{starts} [rt i]`.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {D : GreeneData n} {s : State D}

/-! ## The counting function `P_q` -/

/-- `PqAt s q = #{i | β i = α i ∧ -q + 1 ≤ α i ∧ α i ≤ 0}`:
the number of diagonal indices at levels `0, -1, …, -q + 1`.
Stated for a general integer `q` so that the drop lemma can speak of
`P` at the new value `q - 1` with the new potentials. -/
def PqAt {D : GreeneData n} (s : State D) (q : ℤ) : ℕ :=
  (Finset.univ.filter fun i =>
    s.β i = s.α i ∧ -q + 1 ≤ s.α i ∧ s.α i ≤ 0).card

/-- `Pq D s = P_{s.q}` at the state's own `q = -σ`. -/
def Pq (D : GreeneData n) (s : State D) : ℕ :=
  PqAt s s.q

theorem Pq_eq_PqAt : Pq D s = PqAt s s.q := rfl

/-! ## Integer indicators

The drop lemma is a sum of per-index indicator changes, so we work
with `ℤ`-valued indicators throughout. -/

/-- The `ℤ`-valued indicator of a proposition. -/
def indZ (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

theorem indZ_of_true {p : Prop} [Decidable p] (h : p) : indZ p = 1 := by
  simp [indZ, h]

theorem indZ_of_false {p : Prop} [Decidable p] (h : ¬ p) : indZ p = 0 := by
  simp [indZ, h]

theorem indZ_nonneg (p : Prop) [Decidable p] : 0 ≤ indZ p := by
  by_cases h : p <;> simp [indZ, h]

theorem indZ_le_one (p : Prop) [Decidable p] : indZ p ≤ 1 := by
  by_cases h : p <;> simp [indZ, h]

/-- `PqAt` as a sum of indicators. -/
theorem PqAt_eq_sum (s : State D) (q : ℤ) :
    (PqAt s q : ℤ) =
      ∑ i, indZ (s.β i = s.α i ∧ -q + 1 ≤ s.α i ∧ s.α i ≤ 0) := by
  rw [PqAt, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : s.β i = s.α i ∧ -q + 1 ≤ s.α i ∧ s.α i ≤ 0 <;> simp [indZ, h]

/-- The value as a sum of start indicators. -/
theorem value_eq_sum_indZ (s : State D) :
    (s.value : ℤ) = ∑ i, indZ (start s.f i = true) := by
  rw [State.value, value_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : start s.f i = true
  · simp [indZ, h]
  · have h' : start s.f i = false := by cases h'' : start s.f i <;> simp_all
    simp [indZ, h']

/-! ## The potential step -/

/-- The potential-raising step (design §4): the flow is unchanged and
every unreachable vertex's potential increases by `1`. -/
noncomputable def potStep (D : GreeneData n) (s : State D) : State D where
  f := s.f
  pot w := s.pot w + (if X s w then 0 else 1)

@[simp] theorem potStep_f : (potStep D s).f = s.f := rfl

theorem potStep_pot (w : Vertex n) :
    (potStep D s).pot w = s.pot w + (if X s w then 0 else 1) := rfl

theorem potStep_value : (potStep D s).value = s.value := rfl

theorem potStep_costF : (potStep D s).costF = s.costF := rfl

theorem potStep_flowOK (hF : FlowOK D s.f) : FlowOK D (potStep D s).f := hF

/-- `α' i = α i + (if rt i then 0 else 1)`. -/
theorem potStep_alpha (i : Fin n) :
    (potStep D s).α i = s.α i + (if rt s i then 0 else 1) := rfl

/-- `β' i = β i + (if rb i then 0 else 1)`. -/
theorem potStep_beta (i : Fin n) :
    (potStep D s).β i = s.β i + (if rb s i then 0 else 1) := rfl

/-- If `snk` is unreachable, `σ` increases by `1`. -/
theorem potStep_sigma (hX : ¬ X s .snk) :
    (potStep D s).σ = s.σ + 1 := by
  simp [State.σ, potStep_pot, hX]

/-- If `snk` is unreachable, `q` decreases by `1`. -/
theorem potStep_q (hX : ¬ X s .snk) :
    (potStep D s).q = s.q - 1 := by
  unfold State.q
  rw [potStep_sigma hX]
  ring

/-- `potSrc` is preserved: `src` is reachable, so its potential does
not move. -/
theorem potStep_potSrc (hsrc : potSrc s) : potSrc (potStep D s) := by
  have h0 : s.pot .src = 0 := hsrc
  simp [potSrc, potStep_pot, X_src, h0]

/-- Potentials only increase under a potential step. -/
theorem potStep_pot_ge (w : Vertex n) : s.pot w ≤ (potStep D s).pot w := by
  rw [potStep_pot]
  split <;> omega

/-- `potGe` is preserved. -/
theorem potStep_potGe (h : potGe s) : potGe (potStep D s) :=
  fun w => le_trans (h w) (potStep_pot_ge w)

/-! ## Level fibres and `P_q ≤ D'_q` (design §5.6, first half) -/

/-- For a `C`-edge `i → j`, complementary slackness plus linked-edge
tightness give `α j - β i ≤ cost (bot i) (top j)`, whether or not
the edge carries flow. -/
theorem alpha_sub_beta_le_cost_of_C (hCS : CS s) (hTight : TightLinks s)
    {i j : Fin n} (hC : D.C i j) :
    s.α j - s.β i ≤ cost D (.bot i) (.top j) := by
  by_cases hlink : link s.f i j = true
  · exact le_of_eq (hTight i j hlink)
  · have hfalse : link s.f i j = false := by
      cases h : link s.f i j with
      | false => rfl
      | true => exact absurd h hlink
    exact hCS.alpha_sub_beta_le_of_link_false hC hfalse

/-- The level-`t` fibre: indices with `α i = β i = -t`. -/
private def levelSet (s : State D) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => s.α i = -(t : ℤ) ∧ s.β i = -(t : ℤ)

/-- The level-`t` fibre sorted by index. -/
private def levelSeq (s : State D) (t : ℕ) : List (Fin n) :=
  (levelSet s t).sort (· ≤ ·)

private theorem mem_levelSeq {s : State D} {t : ℕ} {i : Fin n} :
    i ∈ levelSeq s t ↔ s.α i = -(t : ℤ) ∧ s.β i = -(t : ℤ) := by
  simp [levelSeq, levelSet]

private theorem levelSeq_nodup (s : State D) (t : ℕ) :
    (levelSeq s t).Nodup :=
  Finset.sort_nodup _ _

private theorem levelSeq_length (s : State D) (t : ℕ) :
    (levelSeq s t).length = (levelSet s t).card :=
  Finset.length_sort _

/-- A sorted fibre is `h`-ordered: pairwise `≤` plus nodup gives
pairwise `<`. -/
private theorem levelSeq_hOrdered (s : State D) (t : ℕ) :
    D.HOrdered (levelSeq s t) := by
  rw [GreeneData.HOrdered, List.isChain_iff_pairwise]
  have hle : (levelSeq s t).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hne : (levelSeq s t).Pairwise (· ≠ ·) :=
    levelSeq_nodup s t
  exact List.Pairwise.imp (fun h => lt_of_le_of_ne h.1 h.2) (hle.and hne)

/-- A level fibre is descending: if `a` precedes `b` in the sorted
fibre and `a ≺ b`, then `a < b`, so `C a b`, and CS/tightness give
`0 = α b - β a ≤ cost = -1`, a contradiction. -/
private theorem levelSeq_isDesc (hCS : CS s) (hTight : TightLinks s)
    (t : ℕ) : D.IsDesc (levelSeq s t) := by
  rw [GreeneData.IsDesc]
  have hle : (levelSeq s t).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab hlt => ?_) hle
  rw [mem_levelSeq] at ha hb
  have hC : D.C a b := by
    rcases eq_or_lt_of_le hab with rfl | hlt'
    · exact absurd hlt (D.lt_irrefl a)
    · exact D.lt_C hlt' hlt
  have hle' := alpha_sub_beta_le_cost_of_C hCS hTight hC
  rw [cost_bot_top_of_lt hlt, hb.1, ha.2] at hle'
  simp at hle'

/-- Hence `desc` of a level fibre is its cardinality. -/
private theorem levelSeq_desc (hCS : CS s) (hTight : TightLinks s)
    (t : ℕ) : D.desc (levelSeq s t) = (levelSet s t).card := by
  rw [(D.desc_eq_length_iff).mpr (levelSeq_isDesc hCS hTight t),
    levelSeq_length]

/-- Distinct level fibres are disjoint. -/
private theorem levelSeq_disjoint {t u : ℕ} (htu : t ≠ u) {x : Fin n}
    (hx : x ∈ levelSeq s t) : x ∉ levelSeq s u := by
  rw [mem_levelSeq] at hx
  intro hx'
  rw [mem_levelSeq] at hx'
  apply htu
  have h : (t : ℤ) = (u : ℤ) := by linarith [hx.1, hx'.1]
  exact_mod_cast h

/-- Distinct level fibres do not semi-overlap: a `C`-edge from level
`u` to level `t` forces `u ≤ t` (since `α target - β source =
u - t ≤ cost ≤ 0`), and semi-overlap needs `C`-edges both ways. -/
private theorem levelSeq_not_semiOverlapping (hCS : CS s)
    (hTight : TightLinks s) {t u : ℕ} (htu : t ≠ u) :
    ¬ D.SemiOverlapping (levelSeq s t) (levelSeq s u) := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hCba, hCcd⟩
  rw [mem_levelSeq] at ha hb hc hd
  have h1 := alpha_sub_beta_le_cost_of_C hCS hTight hCba
  have h2 := alpha_sub_beta_le_cost_of_C hCS hTight hCcd
  have hc1 := cost_nonpos (D := D) (.bot b) (.top a)
  have hc2 := cost_nonpos (D := D) (.bot c) (.top d)
  rw [ha.1, hb.2] at h1
  rw [hd.1, hc.2] at h2
  apply htu
  have h : (t : ℤ) = (u : ℤ) := by linarith
  exact_mod_cast h

/-- The level fibres for `t = 0, …, q - 1` partition the indices
counted by `PqAt s q`. -/
private theorem sum_levelSet_card (s : State D) {q : ℤ} (hq : 0 ≤ q) :
    ∑ t : Fin q.toNat, (levelSet s t.val).card = PqAt s q := by
  have hQ : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
  -- Count the fibre of `i ↦ (-α i).toNat` over `range q.toNat`.
  have hmaps : Set.MapsTo (fun i => (-s.α i).toNat)
      ↑(Finset.univ.filter fun i =>
        s.β i = s.α i ∧ -q + 1 ≤ s.α i ∧ s.α i ≤ 0)
      ↑(Finset.range q.toNat) := by
    intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_range, Set.mem_Iio] at hi ⊢
    omega
  have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
  rw [PqAt, hfiber, Fin.sum_univ_eq_sum_range
    (fun t => (levelSet s t).card) q.toNat]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, levelSet]
  constructor
  · rintro ⟨hα, hβ⟩
    refine ⟨⟨by rw [hβ, hα], ?_, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨⟨hβα, h1, h2⟩, htoNat⟩
    have hα : s.α i = -(t : ℤ) := by omega
    exact ⟨hα, by rw [hβα, hα]⟩

/-- `PqAt s q ≤ D.D' q.toNat` for `0 ≤ q`: the sorted level fibres
form a valid `D'` family whose `desc`-sum is `PqAt s q`.  Only `CS`
and `TightLinks` are needed. -/
theorem PqAt_le_D' (hCS : CS s) (hTight : TightLinks s)
    {q : ℤ} (hq : 0 ≤ q) : PqAt s q ≤ D.D' q.toNat := by
  have hsum : ∑ t : Fin q.toNat, D.desc (levelSeq s t.val) = PqAt s q := by
    rw [← sum_levelSet_card s hq]
    exact Finset.sum_congr rfl fun t _ => levelSeq_desc hCS hTight t.val
  rw [← hsum]
  refine D.le_D' (S := fun t : Fin q.toNat => levelSeq s t.val) ?_ ?_ ?_
  · intro t
    exact ⟨levelSeq_hOrdered s t.val, levelSeq_nodup s t.val⟩
  · intro t u htu x hx
    exact levelSeq_disjoint (fun h => htu (Fin.ext h)) hx
  · intro t u htu
    exact levelSeq_not_semiOverlapping hCS hTight
      (fun h => htu (Fin.ext h))

/-- `Pq D s ≤ D.D' s.q.toNat` at a state satisfying the invariants
with `0 ≤ s.q`. -/
theorem Pq_le_D' (hF : FlowOK D s.f) (hCS : CS s) (hTight : TightLinks s)
    (hDiag : Diagonal s) (hsrc : potSrc s) (hq : 0 ≤ s.q) :
    Pq D s ≤ D.D' s.q.toNat := by
  have _ := hF
  have _ := hDiag
  have _ := hsrc
  exact PqAt_le_D' hCS hTight hq

/-! ## The drop lemma (design §5.6, second half)

Under a potential step with `¬ X s .snk`, `q` drops by `1` and we
show `P_q` drops by at most the value `v`.  The proof sums a
per-index lower bound on the indicator change; the reachability
indicators telescope via `∑ i, ([rb i] - [rt i]) = -∑_{starts} [rt i]`,
proved by decomposing both sides over links. -/

private theorem bool_false_of_ne_true {b : Bool} (h : b ≠ true) :
    b = false := by
  cases b <;> simp_all

theorem indZ_congr {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : indZ p = indZ q := by
  by_cases hp : p
  · rw [indZ_of_true hp, indZ_of_true (h.mp hp)]
  · rw [indZ_of_false hp, indZ_of_false (fun hq => hp (h.mpr hq))]

/-- If `i` has no outgoing link, the link sum out of `i` vanishes. -/
private theorem sum_indZ_link_out_eq_zero {i : Fin n}
    (h : ∀ j, link s.f i j ≠ true) :
    ∑ j, indZ (link s.f i j = true ∧ rt s j) = 0 :=
  Finset.sum_eq_zero fun j _ =>
    indZ_of_false fun hj => h j hj.1

/-- If `link i j`, the link sum out of `i` is `[rt j]`, by uniqueness
of the outgoing link. -/
private theorem sum_indZ_link_out_eq (hF : FlowOK D s.f) {i j : Fin n}
    (hlink : link s.f i j = true) :
    ∑ k, indZ (link s.f i k = true ∧ rt s k) = indZ (rt s j) := by
  rw [Finset.sum_eq_single j
    (fun k _ hk => indZ_of_false fun hk' =>
      hk (hF.link_out_unique hk'.1 hlink))
    (fun hj => absurd (Finset.mem_univ j) hj)]
  by_cases hrt : rt s j <;> simp [indZ, hlink, hrt]

/-- If `j` has no incoming link, the link sum into `j` vanishes. -/
private theorem sum_indZ_link_in_eq_zero {j : Fin n}
    (h : ∀ i, link s.f i j ≠ true) :
    ∑ i, indZ (link s.f i j = true ∧ rt s j) = 0 :=
  Finset.sum_eq_zero fun i _ =>
    indZ_of_false fun hi => h i hi.1

/-- If `link i j`, the link sum into `j` is `[rt j]`, by uniqueness
of the incoming link. -/
private theorem sum_indZ_link_in_eq (hF : FlowOK D s.f) {i j : Fin n}
    (hlink : link s.f i j = true) :
    ∑ k, indZ (link s.f k j = true ∧ rt s j) = indZ (rt s j) := by
  rw [Finset.sum_eq_single i
    (fun k _ hk => indZ_of_false fun hk' =>
      hk (hF.link_in_unique hk'.1 hlink))
    (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hrt : rt s j <;> simp [indZ, hlink, hrt]

/-- Decomposition of `[rb i]`: uncovered indices contribute `[rt i]`,
covered non-ends contribute `[rt (succ i)]` via the link sum, and
covered ends contribute `0`. -/
private theorem indZ_rb_eq (hF : FlowOK D s.f) (hTight : TightLinks s)
    (hDiag : Diagonal s) (hX : ¬ X s .snk) (i : Fin n) :
    indZ (rb s i) = indZ (covered s.f i = false ∧ rt s i) +
      ∑ j, indZ (link s.f i j = true ∧ rt s j) := by
  by_cases hcov : covered s.f i = true
  · have hfirst : indZ (covered s.f i = false ∧ rt s i) = 0 :=
      indZ_of_false fun h => by rw [hcov] at h; simp at h
    rw [hfirst, zero_add]
    rcases (hF.covered_iff_end_or_succ i).mp hcov with hend | ⟨j, hlink⟩
    · rw [sum_indZ_link_out_eq_zero
        (fun j hj => by
          rw [hF.isEnd_eq_false_of_link hj] at hend; simp at hend)]
      exact indZ_of_false (covered_isEnd_not_rb hF hX hcov hend)
    · rw [sum_indZ_link_out_eq hF hlink]
      exact indZ_congr (link_rt_iff_rb hF hTight hX hlink).symm
  · have hcov' : covered s.f i = false := bool_false_of_ne_true hcov
    rw [sum_indZ_link_out_eq_zero
      (fun j hj => by
        rw [hF.covered_of_link_left hj] at hcov'; simp at hcov'),
      add_zero]
    refine indZ_congr ?_
    constructor
    · intro hrb
      exact ⟨hcov', (not_covered_rb_iff_rt hF hDiag hX hcov').mp hrb⟩
    · intro h
      exact (not_covered_rb_iff_rt hF hDiag hX hcov').mpr h.2

/-- Decomposition of `[rt j]`: starts and uncovered indices
contribute directly, covered non-starts via the incoming link sum. -/
private theorem indZ_rt_eq (hF : FlowOK D s.f) (j : Fin n) :
    indZ (rt s j) = indZ (start s.f j = true ∧ rt s j) +
      indZ (covered s.f j = false ∧ rt s j) +
      ∑ i, indZ (link s.f i j = true ∧ rt s j) := by
  by_cases hstart : start s.f j = true
  · have hcov : covered s.f j = true := hF.covered_of_start hstart
    have h1 : indZ (start s.f j = true ∧ rt s j) = indZ (rt s j) := by
      by_cases hrt : rt s j <;> simp [indZ, hstart, hrt]
    have h2 : indZ (covered s.f j = false ∧ rt s j) = 0 :=
      indZ_of_false fun h => by rw [hcov] at h; simp at h
    have h3 : ∑ i, indZ (link s.f i j = true ∧ rt s j) = 0 :=
      sum_indZ_link_in_eq_zero fun i hi => by
        rw [hF.start_eq_false_of_link hi] at hstart; simp at hstart
    rw [h1, h2, h3, add_zero, add_zero]
  · have hstart' : start s.f j = false := bool_false_of_ne_true hstart
    have h1 : indZ (start s.f j = true ∧ rt s j) = 0 :=
      indZ_of_false fun h => hstart h.1
    by_cases hcov : covered s.f j = true
    · have h2 : indZ (covered s.f j = false ∧ rt s j) = 0 :=
        indZ_of_false fun h => by rw [hcov] at h; simp at h
      obtain ⟨i, hlink⟩ : ∃ i, link s.f i j = true := by
        rcases (hF.covered_iff j).mp hcov with h | h
        · exact absurd h hstart
        · exact h
      rw [h1, h2, sum_indZ_link_in_eq hF hlink, zero_add, zero_add]
    · have hcov' : covered s.f j = false := bool_false_of_ne_true hcov
      have h2 : indZ (covered s.f j = false ∧ rt s j) = indZ (rt s j) := by
        by_cases hrt : rt s j <;> simp [indZ, hcov', hrt]
      have h3 : ∑ i, indZ (link s.f i j = true ∧ rt s j) = 0 :=
        sum_indZ_link_in_eq_zero fun i hi => by
          rw [hF.covered_of_link_right hi] at hcov'; simp at hcov'
      rw [h1, h2, h3, zero_add, add_zero]

/-- The telescoping identity for reachability indicators:
`∑ i, [rb i] = ∑ i, [rt i] - ∑ i, [start i ∧ rt i]`, because the
link sums in the two decompositions agree after swapping summation
order (the successor map is a bijection from covered non-ends to
covered non-starts). -/
theorem sum_indZ_rb (hF : FlowOK D s.f) (hTight : TightLinks s)
    (hDiag : Diagonal s) (hX : ¬ X s .snk) :
    ∑ i, indZ (rb s i) =
      ∑ i, indZ (rt s i) - ∑ i, indZ (start s.f i = true ∧ rt s i) := by
  have h1 : ∑ i, indZ (rb s i) =
      (∑ i, indZ (covered s.f i = false ∧ rt s i)) +
        ∑ i, ∑ j, indZ (link s.f i j = true ∧ rt s j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      indZ_rb_eq hF hTight hDiag hX i
  have h2 : ∑ j, indZ (rt s j) =
      (∑ j, indZ (start s.f j = true ∧ rt s j)) +
        (∑ j, indZ (covered s.f j = false ∧ rt s j)) +
        ∑ j, ∑ i, indZ (link s.f i j = true ∧ rt s j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => indZ_rt_eq hF j
  have hswap : (∑ i, ∑ j, indZ (link s.f i j = true ∧ rt s j)) =
      ∑ j, ∑ i, indZ (link s.f i j = true ∧ rt s j) :=
    Finset.sum_comm
  linarith

/-- Per-index lower bound on the indicator change under a potential
step (design §5.6): writing `Δ i` for the change in `i`'s `P`
indicator,
`Δ i ≥ [¬rt i ∧ rb i] - [rt i ∧ ¬rb i] - [start i ∧ ¬rt i]`.
Case analysis on `(rt i, rb i, start i)`, using: `rb i → β i ≥ -q + 2`
(else `snk` is reachable or `i` is a covered end); `β i = α i` and
`rb i` force `rt i`; non-start `α i ≤ 0` and `α i = 0` forces
`rt i`; and `β i - α i ∈ {0, 1}`. -/
private theorem indZ_potStep_sub_ge (hF : FlowOK D s.f) (hCS : CS s)
    (hTight : TightLinks s) (hDiag : Diagonal s) (hsrc : potSrc s)
    (hX : ¬ X s .snk) (i : Fin n) :
    indZ ((potStep D s).β i = (potStep D s).α i ∧
        -(s.q - 1) + 1 ≤ (potStep D s).α i ∧ (potStep D s).α i ≤ 0) -
      indZ (s.β i = s.α i ∧ -s.q + 1 ≤ s.α i ∧ s.α i ≤ 0) ≥
    indZ (¬ rt s i ∧ rb s i) - indZ (rt s i ∧ ¬ rb s i) -
      indZ (start s.f i = true ∧ ¬ rt s i) := by
  have hdiag : s.β i - s.α i = 0 ∨ s.β i - s.α i = 1 := (hDiag i).1
  have hrbβ : rb s i → -s.q + 2 ≤ s.β i := by
    intro hrb
    have hend : isEnd s.f i = false := by
      by_cases h : isEnd s.f i = true
      · exact absurd hrb
          (covered_isEnd_not_rb hF hX (hF.covered_of_isEnd h) h)
      · exact bool_false_of_ne_true h
    have h := rb_beta_ge_of_not_isEnd hCS hX hrb hend
    have hq : s.q = -s.σ := rfl
    omega
  have hne : ¬ rt s i → rb s i → s.β i ≠ s.α i := by
    intro hrt hrb hβα
    apply hrt
    by_cases hcov : covered s.f i = true
    · exact rb_imp_rt_of_beta_eq_alpha hβα hcov hrb
    · exact (not_covered_rb_iff_rt hF hDiag hX
        (bool_false_of_ne_true hcov)).mp hrb
  have hαle : start s.f i = false → s.α i ≤ 0 :=
    fun h => hCS.alpha_le_zero_of_start_false hsrc h
  have hα0 : start s.f i = false → ¬ rt s i → s.α i ≠ 0 :=
    fun h hrt hα => hrt (rt_of_alpha_eq_zero_of_not_start hsrc hα h)
  have _ := hTight
  by_cases hrt : rt s i <;> by_cases hrb : rb s i <;>
    by_cases hstart : start s.f i = true <;>
    · try have h1 := hrbβ hrb
      try have h2 := hne hrt hrb
      try have h3 := hαle (bool_false_of_ne_true hstart)
      try have h4 := hα0 (bool_false_of_ne_true hstart) hrt
      by_cases hold : s.β i = s.α i ∧ -s.q + 1 ≤ s.α i ∧ s.α i ≤ 0 <;>
        by_cases hnew : (potStep D s).β i = (potStep D s).α i ∧
            -(s.q - 1) + 1 ≤ (potStep D s).α i ∧
            (potStep D s).α i ≤ 0 <;>
        simp only [potStep_alpha, potStep_beta, hrt, hrb, hstart,
          ite_true, ite_false, not_true_eq_false, not_false_eq_true,
          and_true, and_false] at hnew ⊢ <;>
        simp [indZ, hold, hnew] <;> omega

/-- **Drop lemma** (design §5.6): under a potential step with
`¬ X s .snk`, `P_q` drops by at most the value:
`Pq D s ≤ Pq D (potStep D s) + s.value`. -/
theorem Pq_le_potStep_add_value (hF : FlowOK D s.f) (hCS : CS s)
    (hTight : TightLinks s) (hDiag : Diagonal s) (hsrc : potSrc s)
    (hX : ¬ X s .snk) :
    Pq D s ≤ Pq D (potStep D s) + s.value := by
  -- Rewrite both sides as indicator sums.
  have hnew : (Pq D (potStep D s) : ℤ) =
      ∑ i, indZ ((potStep D s).β i = (potStep D s).α i ∧
        -(s.q - 1) + 1 ≤ (potStep D s).α i ∧ (potStep D s).α i ≤ 0) := by
    rw [Pq_eq_PqAt, potStep_q hX]
    exact PqAt_eq_sum _ _
  have hold : (Pq D s : ℤ) =
      ∑ i, indZ (s.β i = s.α i ∧ -s.q + 1 ≤ s.α i ∧ s.α i ≤ 0) :=
    PqAt_eq_sum _ _
  -- Sum the per-index bound.
  have hper : ∑ i, (indZ (¬ rt s i ∧ rb s i) -
        indZ (rt s i ∧ ¬ rb s i) -
        indZ (start s.f i = true ∧ ¬ rt s i)) ≤
      (∑ i, indZ ((potStep D s).β i = (potStep D s).α i ∧
          -(s.q - 1) + 1 ≤ (potStep D s).α i ∧
          (potStep D s).α i ≤ 0)) -
        ∑ i, indZ (s.β i = s.α i ∧ -s.q + 1 ≤ s.α i ∧ s.α i ≤ 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ =>
      indZ_potStep_sub_ge hF hCS hTight hDiag hsrc hX i
  -- The left side telescopes to `-value`.
  have htele : ∑ i, (indZ (¬ rt s i ∧ rb s i) -
        indZ (rt s i ∧ ¬ rb s i) -
        indZ (start s.f i = true ∧ ¬ rt s i)) = -(s.value : ℤ) := by
    have hpoint : ∀ i : Fin n, indZ (¬ rt s i ∧ rb s i) -
          indZ (rt s i ∧ ¬ rb s i) -
          indZ (start s.f i = true ∧ ¬ rt s i) =
        (indZ (rb s i) - indZ (rt s i)) -
          (indZ (start s.f i = true) -
            indZ (start s.f i = true ∧ rt s i)) := by
      intro i
      by_cases hrt : rt s i <;> by_cases hrb : rb s i <;>
        by_cases hstart : start s.f i = true <;>
        simp [indZ, hrt, hrb, hstart]
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, sum_indZ_rb hF hTight hDiag hX,
      value_eq_sum_indZ]
    ring
  -- Conclude in `ℤ`, then cast back.
  have hZ : (Pq D s : ℤ) ≤ (Pq D (potStep D s) : ℤ) + (s.value : ℤ) := by
    rw [hold, hnew]
    linarith
  exact_mod_cast hZ

/-- Alias for the drop lemma, in the form `P_{q-1}' ≥ P_q - v`
stated with `ℕ` subtraction avoided. -/
theorem potStep_Pq_drop (hF : FlowOK D s.f) (hCS : CS s)
    (hTight : TightLinks s) (hDiag : Diagonal s) (hsrc : potSrc s)
    (hX : ¬ X s .snk) :
    Pq D s ≤ Pq D (potStep D s) + s.value :=
  Pq_le_potStep_add_value hF hCS hTight hDiag hsrc hX

end GreeneKleitman
