module

public import GreeneKleitman.Flow

@[expose] public section

/-!
# OPAC-021/022: the residual graph and reachability

This module defines the residual relation of a state (forward tight
unsaturated edges and reverse tight used edges, proof design §4), the
reachable set `X` from `src`, and `rt i = X (top i)`, `rb i = X (bot i)`.
It proves:

* characterisations of residual edges for every ordered pair of vertex
  types (§4);
* predecessor lemmas for `rt`/`rb` under `¬ X s .snk` (§5.4), including
  `link i j → (rt j ↔ rb i)` and covered-end `¬ rb i`;
* `NoBadReach` (§5.4, Lu Lemma 4.2 repaired): if `¬ X s .snk` and
  `β i = α i + 1` then `rt i → rb i`;
* simple-path extraction: reachability gives a nodup residual chain
  from `src` (§5.5).

Hypotheses (`FlowOK`, `CS`, `TightLinks`, `Diagonal`, `potSrc`) are
stated per lemma; the edge characterisations need at most `potSrc`
(for the two `src`/`top` directions, to write `α i = 0`).

Note: `start i ∧ α i = 0 → rt i` is *false* in general (the source edge
is saturated; e.g. `n = 1`, `i` start/covered/end, `α i = 0`,
`β i = 1`, `σ = 0` has `X = {src}`).  What holds is
`α i = 0 → rt i ∨ start s.f i = true` (`rt_or_start_of_alpha_eq_zero`),
i.e. the non-start case gives `rt i` via the source edge, and the start
case gives the residual edge `top i → src`
(`residual_top_src_iff`).
-/

namespace GreeneKleitman

variable {n : ℕ} {D : GreeneData n} {s : State D}

/-! ## Definitions -/

/-- Residual edge `u → w`: a forward tight unsaturated edge, or the
reverse of a tight used edge (design §4). -/
def residual (D : GreeneData n) (s : State D) (u w : Vertex n) : Prop :=
  (edge D u w ∧ s.f u w = false ∧ s.pot w - s.pot u = cost D u w) ∨
  (edge D w u ∧ s.f w u = true ∧ s.pot u - s.pot w = cost D w u)

/-- `X s w`: `w` is reachable from `src` by residual edges. -/
def X {D : GreeneData n} (s : State D) (w : Vertex n) : Prop :=
  Relation.ReflTransGen (residual D s) .src w

/-- `rt s i`: `top i` is reachable. -/
def rt {D : GreeneData n} (s : State D) (i : Fin n) : Prop := X s (.top i)

/-- `rb s i`: `bot i` is reachable. -/
def rb {D : GreeneData n} (s : State D) (i : Fin n) : Prop := X s (.bot i)

theorem X_src : X s .src := Relation.ReflTransGen.refl

theorem X_step {u w : Vertex n} (hu : X s u) (huw : residual D s u w) :
    X s w :=
  hu.tail huw

/-- `C i i` is impossible, since `C i j → i < j`. -/
theorem not_C_self (i : Fin n) : ¬ D.C i i :=
  fun h => lt_irrefl i (D.C_lt_index h)

/-! ## Residual edge characterisations

One lemma per ordered pair of vertex types.  `¬start` etc. are written
as `start s.f i = false`. -/

theorem residual_src_src : ¬ residual D s .src .src := by
  simp [residual, edge]

theorem residual_src_top_iff (hsrc : potSrc s) (i : Fin n) :
    residual D s .src (.top i) ↔ s.α i = 0 ∧ start s.f i = false := by
  simp only [residual, edge, cost, State.α, start, potSrc] at *
  constructor
  · rintro (⟨-, hf, hpot⟩ | ⟨h, -, -⟩)
    · exact ⟨by rw [hsrc] at hpot; linarith, hf⟩
    · exact h.elim
  · rintro ⟨hα, hf⟩
    exact Or.inl ⟨trivial, hf, by rw [hsrc, hα]; norm_num⟩

theorem residual_src_bot (i : Fin n) : ¬ residual D s .src (.bot i) := by
  simp [residual, edge]

theorem residual_src_snk : ¬ residual D s .src .snk := by
  simp [residual, edge]

theorem residual_top_src_iff (hsrc : potSrc s) (i : Fin n) :
    residual D s (.top i) .src ↔ s.α i = 0 ∧ start s.f i = true := by
  simp only [residual, edge, cost, State.α, start, potSrc] at *
  constructor
  · rintro (⟨h, -, -⟩ | ⟨-, hf, hpot⟩)
    · exact h.elim
    · exact ⟨by rw [hsrc] at hpot; linarith, hf⟩
  · rintro ⟨hα, hf⟩
    exact Or.inr ⟨trivial, hf, by rw [hsrc, hα]; norm_num⟩

theorem residual_top_top (i j : Fin n) :
    ¬ residual D s (.top i) (.top j) := by
  simp [residual, edge]

/-- General `top i → bot j`: either the forward diagonal edge
(`i = j`, uncovered, `β i = α i`) or the reverse of a link `j → i`. -/
theorem residual_top_bot_iff (i j : Fin n) :
    residual D s (.top i) (.bot j) ↔
      (i = j ∧ covered s.f i = false ∧ s.β i = s.α i) ∨
      (D.C j i ∧ link s.f j i = true ∧
        s.α i - s.β j = cost D (.bot j) (.top i)) := by
  constructor
  · rintro (⟨hedge, hf, hpot⟩ | ⟨hedge, hf, hpot⟩)
    · have hij : i = j := hedge
      subst hij
      exact Or.inl ⟨rfl, hf, by
        simp only [cost_top_bot] at hpot
        unfold State.α State.β
        linarith⟩
    · exact Or.inr ⟨hedge, hf, hpot⟩
  · rintro (⟨rfl, hf, hβα⟩ | ⟨hC, hf, hpot⟩)
    · exact Or.inl ⟨rfl, hf, by
        simp only [cost_top_bot]
        unfold State.α State.β at hβα
        linarith⟩
    · exact Or.inr ⟨hC, hf, hpot⟩

theorem residual_top_bot_self_iff (i : Fin n) :
    residual D s (.top i) (.bot i) ↔
      s.β i = s.α i ∧ covered s.f i = false := by
  rw [residual_top_bot_iff]
  constructor
  · rintro (⟨-, hf, hβα⟩ | ⟨hC, -, -⟩)
    · exact ⟨hβα, hf⟩
    · exact absurd hC (not_C_self i)
  · rintro ⟨hβα, hf⟩
    exact Or.inl ⟨rfl, hf, hβα⟩

/-- Reverse link edge: given `C i j`, `top j → bot i` is residual iff
the link `i → j` is present and tight. -/
theorem residual_top_bot_link_iff {i j : Fin n} (hC : D.C i j) :
    residual D s (.top j) (.bot i) ↔
      link s.f i j = true ∧ s.α j - s.β i = cost D (.bot i) (.top j) := by
  rw [residual_top_bot_iff]
  have hji : j ≠ i := by rintro rfl; exact not_C_self _ hC
  constructor
  · rintro (⟨h, -, -⟩ | ⟨-, hf, hpot⟩)
    · exact absurd h hji
    · exact ⟨hf, hpot⟩
  · rintro ⟨hf, hpot⟩
    exact Or.inr ⟨hC, hf, hpot⟩

theorem residual_top_snk (i : Fin n) : ¬ residual D s (.top i) .snk := by
  simp [residual, edge]

theorem residual_bot_src (i : Fin n) : ¬ residual D s (.bot i) .src := by
  simp [residual, edge]

/-- General `bot i → top j`: either a forward tight non-link
(`C i j`), or the reverse diagonal edge (`i = j`, covered,
`β i = α i`). -/
theorem residual_bot_top_iff (i j : Fin n) :
    residual D s (.bot i) (.top j) ↔
      (D.C i j ∧ link s.f i j = false ∧
        s.α j - s.β i = cost D (.bot i) (.top j)) ∨
      (i = j ∧ covered s.f i = true ∧ s.β i = s.α i) := by
  constructor
  · rintro (⟨hedge, hf, hpot⟩ | ⟨hedge, hf, hpot⟩)
    · exact Or.inl ⟨hedge, hf, hpot⟩
    · have hji : j = i := hedge
      subst hji
      refine Or.inr ⟨rfl, hf, ?_⟩
      simp only [cost_top_bot] at hpot
      unfold State.α State.β
      linarith
  · rintro (⟨hC, hf, hpot⟩ | ⟨rfl, hf, hβα⟩)
    · exact Or.inl ⟨hC, hf, hpot⟩
    · exact Or.inr ⟨rfl, hf, by
        simp only [cost_top_bot]
        unfold State.α State.β at hβα
        linarith⟩

theorem residual_bot_top_self_iff (i : Fin n) :
    residual D s (.bot i) (.top i) ↔
      s.β i = s.α i ∧ covered s.f i = true := by
  rw [residual_bot_top_iff]
  constructor
  · rintro (⟨hC, -, -⟩ | ⟨-, hf, hβα⟩)
    · exact absurd hC (not_C_self i)
    · exact ⟨hβα, hf⟩
  · rintro ⟨hβα, hf⟩
    exact Or.inr ⟨rfl, hf, hβα⟩

/-- Forward link-candidate edge: given `C i j`, `bot i → top j` is
residual iff there is no link `i → j` and the edge is tight. -/
theorem residual_bot_top_of_C_iff {i j : Fin n} (hC : D.C i j) :
    residual D s (.bot i) (.top j) ↔
      link s.f i j = false ∧ s.α j - s.β i = cost D (.bot i) (.top j) := by
  rw [residual_bot_top_iff]
  have hij : i ≠ j := by rintro rfl; exact not_C_self _ hC
  constructor
  · rintro (⟨-, hf, hpot⟩ | ⟨h, -, -⟩)
    · exact ⟨hf, hpot⟩
    · exact absurd h hij
  · rintro ⟨hf, hpot⟩
    exact Or.inl ⟨hC, hf, hpot⟩

theorem residual_bot_bot (i j : Fin n) :
    ¬ residual D s (.bot i) (.bot j) := by
  simp [residual, edge]

theorem residual_bot_snk_iff (i : Fin n) :
    residual D s (.bot i) .snk ↔
      s.σ - s.β i = -1 ∧ isEnd s.f i = false := by
  constructor
  · rintro (⟨-, hf, hpot⟩ | ⟨hedge, -, -⟩)
    · exact ⟨by
        simp only [cost_bot_snk] at hpot
        unfold State.β State.σ
        linarith, hf⟩
    · exact hedge.elim
  · rintro ⟨hσβ, hf⟩
    refine Or.inl ⟨trivial, hf, ?_⟩
    simp only [cost_bot_snk]
    unfold State.β State.σ at hσβ
    linarith

theorem residual_snk_src : ¬ residual D s .snk .src := by
  simp [residual, edge]

theorem residual_snk_top (i : Fin n) : ¬ residual D s .snk (.top i) := by
  simp [residual, edge]

/-- Reverse end edge: `snk → bot i` is residual iff `i` is an end and
`σ - β i = -1` (the same tightness equation as `bot i → snk`). -/
theorem residual_snk_bot_iff (i : Fin n) :
    residual D s .snk (.bot i) ↔
      s.σ - s.β i = -1 ∧ isEnd s.f i = true := by
  constructor
  · rintro (⟨hedge, -, -⟩ | ⟨-, hf, hpot⟩)
    · exact hedge.elim
    · exact ⟨by
        simp only [cost_bot_snk] at hpot
        unfold State.β State.σ
        linarith, hf⟩
  · rintro ⟨hσβ, hf⟩
    refine Or.inr ⟨trivial, hf, ?_⟩
    simp only [cost_bot_snk]
    unfold State.β State.σ at hσβ
    linarith

theorem residual_snk_snk : ¬ residual D s .snk .snk := by
  simp [residual, edge]


/-! ## Predecessor lemmas (design §5.4)

Incoming residual edges to `bot i` come from `top i` (forward diagonal,
only if uncovered), from `top j` (reverse of a link `i → j`), or from
`snk` (reverse end edge).  Under `¬ X s .snk` the last is excluded. -/

private theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) :
    b = false := by
  cases b <;> simp_all

/-- Strong predecessor analysis for `rb i` given `¬ X s .snk`:
either `i` is uncovered and `rt i`, or some link `i → j` has `rt j`.
No invariants needed. -/
theorem rb_cases (hX : ¬ X s .snk) {i : Fin n} (h : rb s i) :
    (covered s.f i = false ∧ rt s i) ∨
    ∃ j, link s.f i j = true ∧ rt s j := by
  rcases Relation.ReflTransGen.cases_tail h with hEq | ⟨u, hu, hres⟩
  · cases hEq
  · cases u with
    | src => exact absurd hres (residual_src_bot i)
    | top j =>
      rw [residual_top_bot_iff] at hres
      rcases hres with ⟨rfl, hf, -⟩ | ⟨-, hf, -⟩
      · exact Or.inl ⟨hf, hu⟩
      · exact Or.inr ⟨j, hf, hu⟩
    | bot j => exact absurd hres (residual_bot_bot j i)
    | snk => exact absurd hu hX

/-- Predecessor lemma as stated in the design:
`rb i → rt i ∨ ∃ j, link i j ∧ rt j` given `¬ X s .snk`. -/
theorem rb_imp_rt_or_link (hX : ¬ X s .snk) {i : Fin n} (h : rb s i) :
    rt s i ∨ ∃ j, link s.f i j = true ∧ rt s j := by
  rcases rb_cases hX h with ⟨-, hrt⟩ | hlink
  · exact Or.inl hrt
  · exact Or.inr hlink

/-- A covered end is not reachable at `bot i` (given `¬ X s .snk`):
the diagonal edge is saturated and there is no outgoing link. -/
theorem covered_isEnd_not_rb (hF : FlowOK D s.f) (hX : ¬ X s .snk)
    {i : Fin n} (hcov : covered s.f i = true)
    (hend : isEnd s.f i = true) : ¬ rb s i := by
  intro h
  rcases rb_cases hX h with ⟨hf, -⟩ | ⟨j, hlink, -⟩
  · rw [hcov] at hf; simp at hf
  · rw [hF.isEnd_eq_false_of_link hlink] at hend
    simp at hend

/-- `rt i → rb i` along the forward diagonal edge when `β i = α i`
and `i` is uncovered. -/
theorem rt_imp_rb_of_beta_eq_alpha {i : Fin n} (hβα : s.β i = s.α i)
    (hcov : covered s.f i = false) (h : rt s i) : rb s i :=
  X_step h ((residual_top_bot_self_iff i).mpr ⟨hβα, hcov⟩)

/-- `rb i → rt i` along the reverse diagonal edge when `β i = α i`
and `i` is covered. -/
theorem rb_imp_rt_of_beta_eq_alpha {i : Fin n} (hβα : s.β i = s.α i)
    (hcov : covered s.f i = true) (h : rb s i) : rt s i :=
  X_step h ((residual_bot_top_self_iff i).mpr ⟨hβα, hcov⟩)

/-- Uncovered `i`: `rb i ↔ rt i` (using `Diagonal` for `β i = α i`
and `¬ X s .snk` for the forward direction). -/
theorem not_covered_rb_iff_rt (hF : FlowOK D s.f) (hDiag : Diagonal s)
    (hX : ¬ X s .snk) {i : Fin n} (hcov : covered s.f i = false) :
    rb s i ↔ rt s i := by
  constructor
  · intro h
    rcases rb_cases hX h with ⟨-, hrt⟩ | ⟨j, hlink, -⟩
    · exact hrt
    · rw [hF.covered_of_link_left hlink] at hcov
      simp at hcov
  · intro h
    have hβα : s.β i = s.α i := by
      have := (hDiag i).2 hcov
      linarith
    exact rt_imp_rb_of_beta_eq_alpha hβα hcov h

/-- For a link `i → j`: `rt j ↔ rb i` (given `¬ X s .snk`).
Forward is the reverse link edge (tight by `TightLinks`); backward is
predecessor analysis plus uniqueness of the outgoing link.  This is
what preserves `TightLinks` under potential steps. -/
theorem link_rt_iff_rb (hF : FlowOK D s.f) (hTight : TightLinks s)
    (hX : ¬ X s .snk) {i j : Fin n} (hlink : link s.f i j = true) :
    rt s j ↔ rb s i := by
  constructor
  · intro h
    exact X_step h ((residual_top_bot_link_iff (hF.C_of_link hlink)).mpr
      ⟨hlink, hTight i j hlink⟩)
  · intro h
    rcases rb_cases hX h with ⟨hf, -⟩ | ⟨k, hlinkik, hrtk⟩
    · rw [hF.covered_of_link_left hlink] at hf
      simp at hf
    · have hjk : j = k := hF.link_out_unique hlink hlinkik
      subst hjk
      exact hrtk

/-- Non-start `i` with `α i = 0` is reachable via the source edge. -/
theorem rt_of_alpha_eq_zero_of_not_start (hsrc : potSrc s) {i : Fin n}
    (hα : s.α i = 0) (hstart : start s.f i = false) : rt s i :=
  X_step X_src ((residual_src_top_iff hsrc i).mpr ⟨hα, hstart⟩)

/-- `α i = 0` implies `rt i` or `i` is a start.  (The start case does
not imply `rt i`; see the module docstring.) -/
theorem rt_or_start_of_alpha_eq_zero (hsrc : potSrc s) {i : Fin n}
    (hα : s.α i = 0) : rt s i ∨ start s.f i = true := by
  by_cases h : start s.f i = true
  · exact Or.inr h
  · exact Or.inl (rt_of_alpha_eq_zero_of_not_start hsrc hα
      (bool_eq_false_of_ne_true h))

/-- Predecessor analysis for `rt i`: the last residual edge into
`top i` is the source edge, a forward tight non-link `bot j → top i`,
or the reverse diagonal edge. -/
theorem rt_cases (hsrc : potSrc s) {i : Fin n} (h : rt s i) :
    (start s.f i = false ∧ s.α i = 0) ∨
    (∃ j, D.C j i ∧ link s.f j i = false ∧
      s.α i - s.β j = cost D (.bot j) (.top i) ∧ rb s j) ∨
    (covered s.f i = true ∧ s.β i = s.α i ∧ rb s i) := by
  rcases Relation.ReflTransGen.cases_tail h with hEq | ⟨u, hu, hres⟩
  · cases hEq
  · cases u with
    | src =>
      rw [residual_src_top_iff hsrc] at hres
      exact Or.inl ⟨hres.2, hres.1⟩
    | top j => exact absurd hres (residual_top_top j i)
    | bot j =>
      rw [residual_bot_top_iff] at hres
      rcases hres with ⟨hC, hf, hpot⟩ | ⟨rfl, hf, hβα⟩
      · exact Or.inr (Or.inl ⟨j, hC, hf, hpot, hu⟩)
      · exact Or.inr (Or.inr ⟨hf, hβα, hu⟩)
    | snk => exact absurd hres (residual_snk_top i)

/-- If `snk` is reachable, the last edge is `bot i → snk` for some
non-end `i` with `σ - β i = -1` and `rb i`. -/
theorem X_snk_cases (h : X s .snk) :
    ∃ i, isEnd s.f i = false ∧ s.σ - s.β i = -1 ∧ rb s i := by
  rcases Relation.ReflTransGen.cases_tail h with hEq | ⟨u, hu, hres⟩
  · cases hEq
  · cases u with
    | src => exact absurd hres residual_src_snk
    | top j => exact absurd hres (residual_top_snk j)
    | bot i =>
      rw [residual_bot_snk_iff] at hres
      exact ⟨i, hres.2, hres.1, hu⟩
    | snk => exact absurd hres residual_snk_snk

/-- If `rb i`, `i` is not an end, and `snk` is unreachable, then
`β i ≥ σ + 2`: CS gives `β i ≥ σ + 1`, and equality would make
`bot i → snk` residual. -/
theorem rb_beta_ge_of_not_isEnd (hCS : CS s) (hX : ¬ X s .snk)
    {i : Fin n} (hrb : rb s i) (hend : isEnd s.f i = false) :
    s.σ + 2 ≤ s.β i := by
  have hge : s.σ + 1 ≤ s.β i := hCS.beta_ge_of_isEnd_false hend
  have hne : s.β i ≠ s.σ + 1 := by
    intro heq
    apply hX
    exact X_step hrb ((residual_bot_snk_iff i).mpr ⟨by linarith, hend⟩)
  omega


/-! ## NoBadReach (design §5.4, Lu Lemma 4.2 repaired)

If `β i = α i + 1` and `top i` is reachable while `snk` is not, then
`bot i` is reachable.  This is exactly what keeps `β i - α i ≤ 1`
under a potential step.  Four cases on predecessor/successor
existence for the (necessarily covered) `i`. -/

theorem noBadReach (hF : FlowOK D s.f) (hCS : CS s)
    (hTight : TightLinks s) (hDiag : Diagonal s) (hsrc : potSrc s)
    (hX : ¬ X s .snk) {i : Fin n} (hβ : s.β i = s.α i + 1)
    (hrt : rt s i) : rb s i := by
  by_contra hrb
  -- `i` is covered: uncovered would give `β i = α i` by `Diagonal`.
  have hcov : covered s.f i = true := by
    by_cases h : covered s.f i = true
    · exact h
    · have hf := bool_eq_false_of_ne_true h
      have h0 := (hDiag i).2 hf
      linarith
  rcases (hF.covered_iff i).mp hcov with hstart | ⟨m, hlinkmi⟩ <;>
    rcases (hF.covered_iff_end_or_succ i).mp hcov with hend | ⟨j, hlinkij⟩
  · -- Case start + end: `rt i` must come via a tight non-link
    -- `bot k → top i` with `rb k`, but then `β k ≤ σ + 1` while
    -- `rb k` forces `β k ≥ σ + 2` (or `k` a covered end).
    rcases rt_cases hsrc hrt with ⟨hf, -⟩ |
      ⟨k, -, -, hpot, hrbk⟩ | ⟨-, hβα, -⟩
    · rw [hstart] at hf; simp at hf
    · have hβi : s.β i ≤ s.σ + 1 := hCS.beta_le_of_isEnd hend
      have hcost := neg_one_le_cost (D := D) (.bot k) (.top i)
      by_cases hendk : isEnd s.f k = true
      · exact covered_isEnd_not_rb hF hX (hF.covered_of_isEnd hendk)
          hendk hrbk
      · have hβk := rb_beta_ge_of_not_isEnd hCS hX hrbk
          (bool_eq_false_of_ne_true hendk)
        linarith
    · linarith
  · -- Case start + succ `j`: tightness forces `α j = 0`, so `rt j`
    -- via the source edge, hence `rb i` via the link.
    have hαi : 0 ≤ s.α i := hCS.alpha_nonneg_of_start hsrc hstart
    have hstartj : start s.f j = false :=
      hF.start_eq_false_of_link hlinkij
    have hαj : s.α j ≤ 0 :=
      hCS.alpha_le_zero_of_start_false hsrc hstartj
    have htightij := hTight i j hlinkij
    have hcost := neg_one_le_cost (D := D) (.bot i) (.top j)
    have hαj0 : s.α j = 0 := by linarith
    have hrtj : rt s j :=
      rt_of_alpha_eq_zero_of_not_start hsrc hαj0 hstartj
    exact hrb ((link_rt_iff_rb hF hTight hX hlinkij).mp hrtj)
  · -- Case pred `m` + end: `rb m` and `m` non-end give
    -- `β m ≥ σ + 2`, but tightness of `m → i` gives `β m ≤ σ + 1`.
    have hrbm : rb s m :=
      (link_rt_iff_rb hF hTight hX hlinkmi).mp hrt
    have hβm := rb_beta_ge_of_not_isEnd hCS hX hrbm
      (hF.isEnd_eq_false_of_link hlinkmi)
    have htightmi := hTight m i hlinkmi
    have hcost := neg_one_le_cost (D := D) (.bot m) (.top i)
    have hβi : s.β i ≤ s.σ + 1 := hCS.beta_le_of_isEnd hend
    linarith
  · -- Case pred `m` + succ `j`: the shortcut edge `bot m → top j`
    -- is tight (CS plus the cost estimate, using transitivity of
    -- `D.lt`), so `rt j`, hence `rb i` via the link.
    have hrbm : rb s m :=
      (link_rt_iff_rb hF hTight hX hlinkmi).mp hrt
    have hCmi : D.C m i := hF.C_of_link hlinkmi
    have hCij : D.C i j := hF.C_of_link hlinkij
    have hCmj : D.C m j := D.C_trans hCmi hCij
    have hlinkmj : link s.f m j = false := by
      apply bool_eq_false_of_ne_true
      intro htrue
      have hmi : m = i := hF.link_in_unique htrue hlinkij
      subst hmi
      exact not_C_self _ hCmi
    have htightmi := hTight m i hlinkmi
    have htightij := hTight i j hlinkij
    have hCSmj : s.α j - s.β m ≤ cost D (.bot m) (.top j) :=
      hCS.alpha_sub_beta_le_of_link_false hCmj hlinkmj
    have hcostge : cost D (.bot m) (.top j) ≤
        1 + cost D (.bot m) (.top i) + cost D (.bot i) (.top j) := by
      by_cases hltmj : D.lt m j
      · rw [cost_bot_top_of_lt hltmj]
        have h1 := neg_one_le_cost (D := D) (.bot m) (.top i)
        have h2 := neg_one_le_cost (D := D) (.bot i) (.top j)
        linarith
      · rw [cost_bot_top_of_not_lt hltmj]
        by_cases hltmi : D.lt m i
        · by_cases hltij : D.lt i j
          · exact absurd (D.lt_trans hltmi hltij) hltmj
          · rw [cost_bot_top_of_lt hltmi, cost_bot_top_of_not_lt hltij]
            norm_num
        · rw [cost_bot_top_of_not_lt hltmi]
          have h2 := neg_one_le_cost (D := D) (.bot i) (.top j)
          linarith
    have heq : s.α j - s.β m = cost D (.bot m) (.top j) := by
      linarith
    have hrtj : rt s j :=
      X_step hrbm ((residual_bot_top_of_C_iff hCmj).mpr ⟨hlinkmj, heq⟩)
    exact hrb ((link_rt_iff_rb hF hTight hX hlinkij).mp hrtj)


/-! ## Simple-path extraction (design §5.5)

Mathlib has `List.exists_isChain_cons_of_relationReflTransGen` but no
nodup version, so we prove the generic statement by tail induction:
extending a nodup chain by one edge either appends the new endpoint
(if unseen) or splices out the cycle back to its first occurrence. -/

private theorem exists_nodup_isChain_of_reflTransGen
    {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, l.Nodup ∧ l.IsChain r ∧ l.head? = some a ∧
      l.getLast? = some b := by
  induction h with
  | refl => exact ⟨[a], by simp, List.IsChain.singleton a, rfl, rfl⟩
  | tail hab hbc ih =>
    rename_i b c
    obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := ih
    by_cases hc : c ∈ l
    · -- Splice out the cycle: truncate just after the (first, by
      -- `append_of_mem` applied to the nodup chain) occurrence of `c`.
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      refine ⟨l₁ ++ [c], ?_, (List.isChain_split.mp hchain).1, ?_, by simp⟩
      · apply List.Nodup.sublist _ hnodup
        rw [show l₁ ++ c :: l₂ = (l₁ ++ [c]) ++ l₂ by
          simp [List.append_assoc]]
        exact List.sublist_append_left _ _
      · cases l₁ with
        | nil => simpa using hhead
        | cons x t => simpa using hhead
    · refine ⟨l ++ [c], ?_, ?_, ?_, by simp⟩
      · simpa [List.concat_eq_append] using
          (List.nodup_concat l c).mpr ⟨hc, hnodup⟩
      · refine hchain.append (List.IsChain.singleton c) ?_
        intro x hx y hy
        rw [hlast] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        simp only [Option.mem_some_iff] at hx
        rw [← hx, ← hy]
        exact hbc
      · cases l with
        | nil => simp at hhead
        | cons x t => simpa using hhead

/-- Reachability gives a nodup residual chain from `src` to `w`. -/
theorem X_exists_simple_path {w : Vertex n} (h : X s w) :
    ∃ l : List (Vertex n), l.Nodup ∧ l.IsChain (residual D s) ∧
      l.head? = some .src ∧ l.getLast? = some w :=
  exists_nodup_isChain_of_reflTransGen h

/-- Cons form of simple-path extraction, convenient for toggling
along the path in the augment step. -/
theorem X_exists_simple_path_cons {w : Vertex n} (h : X s w) :
    ∃ l : List (Vertex n), (Vertex.src :: l).Nodup ∧
      (Vertex.src :: l).IsChain (residual D s) ∧
      (Vertex.src :: l).getLast (by simp) = w := by
  obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := X_exists_simple_path h
  cases l with
  | nil => simp at hhead
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨t, hnodup, hchain, ?_⟩
    rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at hlast
    exact Option.some.inj hlast

end GreeneKleitman
