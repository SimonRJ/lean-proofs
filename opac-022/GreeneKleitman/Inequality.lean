module

public import GreeneKleitman.Prelim

@[expose] public section

/-!
# OPAC-021/022: the §6 inequality `A' v + D' p ≤ n + v * p`

Design §5.1.  Take an optimal adjacentable family `a : Fin v → List (Fin n)`
and, inside an optimal `D'` family, optimal descending sublists
`d : Fin p → List (Fin n)` (pairwise `¬lt`, pairwise non-semi-overlapping
inherited from the ambient sequences, since semi-overlap of sublists
implies semi-overlap of the ambient lists).

The key step is per `a i`:
`∑ j, |(a i) ∩ d j| + asc (a i) ≤ p + (a i).length`,
proved by an injection from `Σ j, {x // x ∈ a i ∧ x ∈ d j}` to
`Fin p ⊕ {non-ascent adjacent positions of a i}`: the last element of
`a i ∩ d j` (in `a i` order) maps to `j`, and every other element `x`
maps to a non-ascent adjacent position at or after `x` and before the
next element of the same `d j` (such a position exists, else transitivity
of `lt` along the intervening ascents gives `x ≺ x'`, contradicting
`d j` descending).  Injectivity uses non-semi-overlap: if `x₁` before
`x₂` map to the same position, then `x₂` lies strictly between `x₁` and
its successor in its `d j`, giving either a contradiction to
successor minimality (same `d j`) or a semi-overlap `C x₁ x₂ ∧ C x₂ x₁'`
(different `d j`, via adjacentability of `a i`).

Summing over `i` and using `|⋃ d j| ≤ (n - |⋃ a i|) + ∑ i j, |a i ∩ d j|`
(Finset card arithmetic for the two disjoint families) gives the result.
Edge cases `v = 0`, `p = 0` and empty lists are included throughout.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

open scoped List

namespace GreeneData

variable {n : ℕ} (D : GreeneData n)

/-- If every adjacent pair from position `a` to position `a + d - 1` is an
ascent, then `L[a] ≺ L[a + d]` by transitivity of `lt`. -/
private theorem lt_getElem_of_forall_adjacent {L : List (Fin n)} :
    ∀ (d a : ℕ), 0 < d → a + d < L.length →
      (∀ t, a ≤ t → t < a + d → ∀ ht : t + 1 < L.length,
        D.lt (L[t]'(Nat.lt_of_succ_lt ht)) (L[t + 1]'ht)) →
      ∃ ha : a < L.length, ∃ hb : a + d < L.length, D.lt (L[a]'ha) (L[a + d]'hb) := by
  intro d
  induction d with
  | zero => intro a hd; omega
  | succ d ih =>
    intro a _ hlen h
    cases d with
    | zero =>
      exact ⟨by omega, hlen, h a le_rfl (by omega) hlen⟩
    | succ d =>
      obtain ⟨ha, hb, hlt⟩ := ih a (by omega) (by omega)
        (fun t ht1 ht2 ht => h t ht1 (by omega) ht)
      exact ⟨ha, hlen, D.lt_trans hlt (h (a + (d + 1)) (by omega) (by omega) (by omega))⟩

/-- The number of non-ascent adjacent positions of `L`, as a filtered
`Finset.range`. -/
private noncomputable def nonAscCount (L : List (Fin n)) : ℕ :=
  ((Finset.range (L.length - 1)).filter
    (fun k => ∃ hk : k + 1 < L.length,
      ¬ D.lt (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk))).card

/-- `asc L` plus the number of non-ascent adjacent positions is
`L.length` (also for `L = []` and singletons, where both sides agree). -/
private theorem asc_add_nonAscCount : ∀ L : List (Fin n),
    D.asc L + D.nonAscCount L = L.length := by
  intro L
  induction L with
  | nil => simp [nonAscCount]
  | cons x l ih =>
    cases l with
    | nil => simp [nonAscCount]
    | cons y rest =>
      have hF : D.nonAscCount (x :: y :: rest)
          = (if D.lt x y then 0 else 1) + D.nonAscCount (y :: rest) := by
        unfold nonAscCount
        rw [Finset.card_filter, Finset.card_filter,
          show (x :: y :: rest).length - 1 = rest.length + 1 from rfl,
          show (y :: rest).length - 1 = rest.length from rfl,
          Finset.sum_range_succ']
        have hsum : (∑ k ∈ Finset.range rest.length,
              if (∃ hk : k + 1 + 1 < (x :: y :: rest).length,
                  ¬ D.lt ((x :: y :: rest)[k + 1]'(Nat.lt_of_succ_lt hk))
                    ((x :: y :: rest)[k + 1 + 1]'hk)) then 1 else 0)
            = ∑ k ∈ Finset.range rest.length,
              if (∃ hk : k + 1 < (y :: rest).length,
                  ¬ D.lt ((y :: rest)[k]'(Nat.lt_of_succ_lt hk))
                    ((y :: rest)[k + 1]'hk)) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases h : ∃ hk : k + 1 < (y :: rest).length,
              ¬ D.lt ((y :: rest)[k]'(Nat.lt_of_succ_lt hk)) ((y :: rest)[k + 1]'hk)
          · rw [ite_eq_left h, ite_eq_left]
            obtain ⟨hk, hnon⟩ := h
            exact ⟨by
              have e1 : (x :: y :: rest).length = rest.length + 2 := rfl
              have e2 : (y :: rest).length = rest.length + 1 := rfl
              omega, hnon⟩
          · rw [ite_eq_right h, ite_eq_right]
            rintro ⟨hk, hnon⟩
            exact h ⟨by
              have e1 : (x :: y :: rest).length = rest.length + 2 := rfl
              have e2 : (y :: rest).length = rest.length + 1 := rfl
              omega, hnon⟩
        rw [hsum]
        by_cases hxy : D.lt x y
        · rw [ite_eq_left hxy, ite_eq_right]
          · omega
          · rintro ⟨hk, hnon⟩
            exact hnon hxy
        · rw [ite_eq_right hxy, ite_eq_left]
          · omega
          · exact ⟨by
              have e1 : (x :: y :: rest).length = rest.length + 2 := rfl
              omega, hxy⟩
      have hasc : D.asc (x :: y :: rest)
          = (if D.lt x y then 1 else 0) + D.asc (y :: rest) := rfl
      have hlen1 : (x :: y :: rest).length = rest.length + 2 := rfl
      have hlen2 : (y :: rest).length = rest.length + 1 := rfl
      rw [hasc, hF]
      split_ifs <;> omega

/-- `asc L` plus the cardinality of the type of non-ascent adjacent
positions of `L` is `L.length`. -/
private theorem asc_add_card_nonasc (L : List (Fin n)) :
    D.asc L + Fintype.card {k : Fin (L.length - 1) //
      ¬ D.lt (L[k.val]'(by omega)) (L[k.val + 1]'(by omega))} = L.length := by
  have hcard : Fintype.card {k : Fin (L.length - 1) //
        ¬ D.lt (L[k.val]'(by omega)) (L[k.val + 1]'(by omega))}
      = D.nonAscCount L := by
    unfold nonAscCount
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun k _ => k.val)
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_range.mpr k.isLt, ⟨by have := k.isLt; omega, hk.2⟩⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkrange, hk1, hnon⟩ := hk
      exact ⟨⟨k, Finset.mem_range.mp hkrange⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnon⟩, rfl⟩
  rw [hcard]
  exact D.asc_add_nonAscCount L

/-- The per-sequence injection bound: for adjacentable `L` and a pairwise
disjoint, pairwise non-semi-overlapping family `d` of descending
`h`-ordered lists,
`∑ j, |L ∩ d j| + asc L ≤ p + L.length`. -/
private theorem sum_inter_card_add_asc_le {p : ℕ} {L : List (Fin n)}
    (hL : D.Adjacentable L) (d : Fin p → List (Fin n))
    (hdesc : ∀ j, D.IsDesc (d j)) (hord : ∀ j, D.HOrdered (d j))
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ x, x ∈ d j₁ → x ∉ d j₂)
    (hsemi : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ D.SemiOverlapping (d j₁) (d j₂)) :
    (∑ j, (L.toFinset ∩ (d j).toFinset).card) + D.asc L ≤ p + L.length := by
  have hpos_lt : ∀ x ∈ L, L.idxOf x < L.length :=
    fun x hx => List.idxOf_lt_length_of_mem hx
  have hC : ∀ {x y : Fin n}, x ∈ L → y ∈ L → L.idxOf x < L.idxOf y → D.C x y := by
    intro x y hx hy hpos
    have h := Adjacentable.C_of_getElem_lt D hL (hpos_lt x hx) (hpos_lt y hy) hpos
    rwa [List.getElem_idxOf, List.getElem_idxOf] at h
  have hnotlt : ∀ {j : Fin p} {x y : Fin n}, x ∈ L → y ∈ L →
      L.idxOf x < L.idxOf y → x ∈ d j → y ∈ d j → ¬ D.lt x y := by
    intro j x y hxL hyL hpos hxd hyd
    obtain ⟨ix, hix, hixeq⟩ := List.getElem_of_mem hxd
    obtain ⟨iy, hiy, hiyeq⟩ := List.getElem_of_mem hyd
    rcases lt_trichotomy ix iy with h | h | h
    · have h' := List.pairwise_iff_getElem.mp (hdesc j) ix iy hix hiy h
      rwa [hixeq, hiyeq] at h'
    · subst h
      have hxy : x = y := hixeq.symm.trans hiyeq
      subst hxy
      omega
    · have hltFin : y < x := by
        have h' := List.pairwise_iff_getElem.mp (HOrdered.pairwise D (hord j)) iy ix hiy hix h
        rwa [hiyeq, hixeq] at h'
      have hxy : x < y := D.C_lt_index (hC hxL hyL hpos)
      omega
  -- If `x₂` lies strictly between `x₁` and its successor `y₁` in `d j₁`,
  -- we get a contradiction: successor minimality if `x₂ ∈ d j₁`, else a
  -- semi-overlap of `d j₁` and `d j₂`.
  have key : ∀ {j₁ j₂ : Fin p} {x₁ x₂ y₁ : Fin n} {k : ℕ},
      x₁ ∈ L → x₁ ∈ d j₁ → x₂ ∈ L → x₂ ∈ d j₂ → y₁ ∈ L → y₁ ∈ d j₁ →
      L.idxOf x₁ < L.idxOf x₂ → L.idxOf x₂ ≤ k → k < L.idxOf y₁ →
      (∀ z, z ∈ L → z ∈ d j₁ → L.idxOf x₁ < L.idxOf z → L.idxOf y₁ ≤ L.idxOf z) →
      False := by
    intro j₁ j₂ x₁ x₂ y₁ k hx₁L hx₁d hx₂L hx₂d hy₁L hy₁d h12 h2k hky hmin
    have h2y : L.idxOf x₂ < L.idxOf y₁ := lt_of_le_of_lt h2k hky
    by_cases hjj : j₁ = j₂
    · subst hjj
      have h := hmin x₂ hx₂L hx₂d h12
      omega
    · exact hsemi j₁ j₂ hjj ⟨y₁, hy₁d, x₂, hx₂d, x₁, hx₁d, x₂, hx₂d,
        hC hx₂L hy₁L h2y, hC hx₁L hx₂L h12⟩
  -- Every element of `Σ j, L ∩ d j` maps to `j` (if last in `L ∩ d j`) or
  -- to a non-ascent position between it and its successor in `d j`.
  have hex : ∀ ξ : Σ j : Fin p, {x : Fin n // x ∈ L ∧ x ∈ d j},
      ∃ η : Fin p ⊕ {k : Fin (L.length - 1) //
          ¬ D.lt (L[k.val]'(by omega)) (L[k.val + 1]'(by omega))},
        ((∀ y, y ∈ L → y ∈ d ξ.1 → L.idxOf y ≤ L.idxOf ξ.2.1) ∧ η = Sum.inl ξ.1) ∨
        (∃ k, L.idxOf ξ.2.1 ≤ k ∧ ∃ y, y ∈ L ∧ y ∈ d ξ.1 ∧ k < L.idxOf y ∧
          (∀ z, z ∈ L → z ∈ d ξ.1 → L.idxOf ξ.2.1 < L.idxOf z →
            L.idxOf y ≤ L.idxOf z) ∧
          ∃ hk : k + 1 < L.length,
            ∃ hnon : ¬ D.lt (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk),
              η = Sum.inr ⟨⟨k, by omega⟩, hnon⟩) := by
    intro ξ
    obtain ⟨j, x, hxL, hxd⟩ := ξ
    by_cases hlast : ∀ y, y ∈ L → y ∈ d j → L.idxOf y ≤ L.idxOf x
    · exact ⟨Sum.inl j, Or.inl ⟨hlast, rfl⟩⟩
    · push Not at hlast
      obtain ⟨y₀, hy₀L, hy₀d, hpos₀⟩ := hlast
      obtain ⟨y, hyL, hyd, hposy, hymin⟩ : ∃ y, y ∈ L ∧ y ∈ d j ∧
          L.idxOf x < L.idxOf y ∧
          ∀ z, z ∈ L → z ∈ d j → L.idxOf x < L.idxOf z → L.idxOf y ≤ L.idxOf z := by
        have hexm : ∃ m, ∃ y, y ∈ L ∧ y ∈ d j ∧ L.idxOf x < L.idxOf y ∧
            L.idxOf y = m :=
          ⟨L.idxOf y₀, y₀, hy₀L, hy₀d, hpos₀, rfl⟩
        obtain ⟨y, hyL, hyd, hposy, hym⟩ := Nat.find_spec hexm
        refine ⟨y, hyL, hyd, hposy, fun z hzL hzd hposz => ?_⟩
        by_contra hlt
        push Not at hlt
        have hle := Nat.find_min' hexm ⟨z, hzL, hzd, hposz, rfl⟩
        omega
      obtain ⟨k, hkge, hklt, hk, hnon⟩ : ∃ k, L.idxOf x ≤ k ∧ k < L.idxOf y ∧
          ∃ hk : k + 1 < L.length,
            ¬ D.lt (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk) := by
        by_contra hcon
        push Not at hcon
        have hchain : ∀ t, L.idxOf x ≤ t →
            t < L.idxOf x + (L.idxOf y - L.idxOf x) →
            ∀ ht : t + 1 < L.length,
              D.lt (L[t]'(Nat.lt_of_succ_lt ht)) (L[t + 1]'ht) := by
          intro t ht1 ht2 ht
          exact hcon t ht1 (by omega) ht
        obtain ⟨ha, hb, hlt⟩ := D.lt_getElem_of_forall_adjacent
          (L.idxOf y - L.idxOf x) (L.idxOf x) (by omega)
          (by have := hpos_lt y hyL; omega) hchain
        have hltxy : D.lt x y := by
          convert hlt using 1 <;>
            simp [Nat.add_sub_cancel' hposy.le]
        exact hnotlt hxL hyL hposy hxd hyd hltxy
      exact ⟨Sum.inr ⟨⟨k, by have := hpos_lt y hyL; omega⟩, hnon⟩,
        Or.inr ⟨k, hkge, y, hyL, hyd, hklt, hymin, hk, hnon, rfl⟩⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro ξ₁ ξ₂ hfeq
    obtain ⟨j₁, x₁, hx₁L, hx₁d⟩ := ξ₁
    obtain ⟨j₂, x₂, hx₂L, hx₂d⟩ := ξ₂
    rcases hf ⟨j₁, ⟨x₁, hx₁L, hx₁d⟩⟩ with ⟨hlast₁, hf₁⟩ |
      ⟨k₁, hk₁ge, y₁, hy₁L, hy₁d, hk₁lt, hmin₁, hk₁, hnon₁, hf₁⟩
    · rcases hf ⟨j₂, ⟨x₂, hx₂L, hx₂d⟩⟩ with ⟨hlast₂, hf₂⟩ |
        ⟨k₂, hk₂ge, y₂, hy₂L, hy₂d, hk₂lt, hmin₂, hk₂, hnon₂, hf₂⟩
      · rw [hf₁, hf₂] at hfeq
        have hjj : j₁ = j₂ := Sum.inl.inj hfeq
        subst hjj
        have hpos : L.idxOf x₁ = L.idxOf x₂ :=
          le_antisymm (hlast₂ x₁ hx₁L hx₁d) (hlast₁ x₂ hx₂L hx₂d)
        have hxx : x₁ = x₂ := (List.idxOf_inj hx₁L).mp hpos
        subst hxx
        rfl
      · rw [hf₁, hf₂] at hfeq
        simp at hfeq
    · rcases hf ⟨j₂, ⟨x₂, hx₂L, hx₂d⟩⟩ with ⟨hlast₂, hf₂⟩ |
        ⟨k₂, hk₂ge, y₂, hy₂L, hy₂d, hk₂lt, hmin₂, hk₂, hnon₂, hf₂⟩
      · rw [hf₁, hf₂] at hfeq
        simp at hfeq
      · rw [hf₁, hf₂] at hfeq
        have hkk : k₁ = k₂ :=
          congrArg (fun s => s.1.val) (Sum.inr.inj hfeq)
        subst hkk
        rcases lt_trichotomy (L.idxOf x₁) (L.idxOf x₂) with h | h | h
        · exact (key hx₁L hx₁d hx₂L hx₂d hy₁L hy₁d h hk₂ge hk₁lt hmin₁).elim
        · have hxx : x₁ = x₂ := (List.idxOf_inj hx₁L).mp h
          subst hxx
          have hjj : j₁ = j₂ := by
            by_contra hjj
            exact hdisj j₁ j₂ hjj x₁ hx₁d hx₂d
          subst hjj
          rfl
        · exact (key hx₂L hx₂d hx₁L hx₁d hy₂L hy₂d h hk₁ge hk₂lt hmin₂).elim
  have hcardX : Fintype.card (Σ j : Fin p, {x : Fin n // x ∈ L ∧ x ∈ d j})
      = ∑ j, (L.toFinset ∩ (d j).toFinset).card := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  have hcardY : Fintype.card (Fin p ⊕ {k : Fin (L.length - 1) //
        ¬ D.lt (L[k.val]'(by omega)) (L[k.val + 1]'(by omega))})
      = p + Fintype.card {k : Fin (L.length - 1) //
        ¬ D.lt (L[k.val]'(by omega)) (L[k.val + 1]'(by omega))} := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hle := Fintype.card_le_of_injective f hinj
  have hN := D.asc_add_card_nonasc L
  omega

/-- The §6 inequality (Lu, proof of Theorem 2.1): for all `v p`,
`A' v + D' p ≤ n + v * p`. -/
theorem A'_add_D'_le (v p : ℕ) : D.A' v + D.D' p ≤ n + v * p := by
  obtain ⟨a, ha, hadisj, hasum⟩ := D.exists_optimal_A' v
  obtain ⟨S, hS, hSdisj, hSsemi, hSsum⟩ := D.exists_optimal_D' p
  -- Optimal descending sublists of the optimal `D'` family; they inherit
  -- disjointness and pairwise non-semi-overlap from the ambient lists.
  have hdchoice : ∀ j, ∃ T, T <+ S j ∧ D.IsDesc T ∧ T.length = D.desc (S j) :=
    fun j => D.exists_optimal_desc_sublist (S j)
  choose d hdsub hddesc hdlen using hdchoice
  have hdord : ∀ j, D.HOrdered (d j) :=
    fun j => List.IsChain.sublist (hS j).1 (hdsub j)
  have hdmem : ∀ j x, x ∈ d j → x ∈ S j :=
    fun j x hx => (hdsub j).subset hx
  have hddisj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ x, x ∈ d j₁ → x ∉ d j₂ :=
    fun j₁ j₂ hjj x hx1 hx2 =>
      hSdisj j₁ j₂ hjj x (hdmem j₁ x hx1) (hdmem j₂ x hx2)
  have hdsemi : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ D.SemiOverlapping (d j₁) (d j₂) := by
    intro j₁ j₂ hjj h
    obtain ⟨x, hx, y, hy, z, hz, w, hw, h1, h2⟩ := h
    exact hSsemi j₁ j₂ hjj ⟨x, hdmem j₁ x hx, y, hdmem j₂ y hy,
      z, hdmem j₁ z hz, w, hdmem j₂ w hw, h1, h2⟩
  have hdnd : ∀ j, (d j).Nodup := fun j => (hdsub j).nodup (hS j).2
  have hdsum : ∑ j, (d j).length = D.D' p := by
    rw [← hSsum]
    exact Finset.sum_congr rfl fun j _ => hdlen j
  -- Sum the per-sequence bound over the optimal `A'` family.
  have hper : ∀ i, (∑ j, ((a i).toFinset ∩ (d j).toFinset).card) + D.asc (a i)
      ≤ p + (a i).length :=
    fun i => D.sum_inter_card_add_asc_le (ha i).1 d hddesc hdord hddisj hdsemi
  have hsumper : (∑ i, ∑ j, ((a i).toFinset ∩ (d j).toFinset).card) + D.A' v
      ≤ v * p + ∑ i, (a i).length := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hper i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hasum] at h
    have hconst : ∑ _i : Fin v, p = v * p := by
      simp [Finset.sum_const, Finset.card_univ]
    rw [hconst] at h
    exact h
  -- Card arithmetic for the two disjoint families.
  set A : Finset (Fin n) := Finset.univ.biUnion (fun i => (a i).toFinset) with hA
  set Dm : Finset (Fin n) := Finset.univ.biUnion (fun j => (d j).toFinset) with hDm
  have hAcard : A.card = ∑ i, (a i).length := by
    rw [hA, Finset.card_biUnion]
    · exact Finset.sum_congr rfl
        fun i _ => List.toFinset_card_of_nodup (ha i).2
    · intro i _ i' _ hii'
      simp only [Function.onFun, Finset.disjoint_left, List.mem_toFinset]
      exact fun x hx hx' => hadisj i i' hii' x hx hx'
  have hDmcard : Dm.card = ∑ j, (d j).length := by
    rw [hDm, Finset.card_biUnion]
    · exact Finset.sum_congr rfl
        fun j _ => List.toFinset_card_of_nodup (hdnd j)
    · intro j _ j' _ hjj'
      simp only [Function.onFun, Finset.disjoint_left, List.mem_toFinset]
      exact fun x hx hx' => hddisj j j' hjj' x hx hx'
  have hinter : (A ∩ Dm).card
      = ∑ i, ∑ j, ((a i).toFinset ∩ (d j).toFinset).card := by
    have heq : A ∩ Dm = Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion (fun j => (a i).toFinset ∩ (d j).toFinset)) := by
      ext x
      simp only [hA, hDm, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
        true_and, List.mem_toFinset]
      constructor
      · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        exact ⟨i, j, hi, hj⟩
      · rintro ⟨i, j, hi, hj⟩
        exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_biUnion]
      · intro j _ j' _ hjj'
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_inter,
          List.mem_toFinset]
        exact fun x hx hx' => hddisj j j' hjj' x hx.2 hx'.2
    · intro i _ i' _ hii'
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_inter, List.mem_toFinset]
      rintro x ⟨j, hj, -⟩ ⟨j', hj', -⟩
      exact hadisj i i' hii' x hj hj'
  have hDmle : Dm.card ≤ (n - A.card) + (A ∩ Dm).card := by
    have h1 : Dm.card = (Dm \ A).card + (Dm ∩ A).card := by
      rw [← Finset.card_union_of_disjoint, Finset.sdiff_union_inter]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx hx'
      exact hx.2 hx'.2
    have h2 : (Dm ∩ A).card = (A ∩ Dm).card := by rw [Finset.inter_comm]
    have h3 : (Dm \ A).card ≤ n - A.card := by
      have hle : (Dm \ A).card ≤ (Finset.univ \ A).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff
          (Finset.subset_univ Dm) (Finset.Subset.refl A))
      have hcard : (Finset.univ \ A).card = n - A.card := by
        rw [Finset.card_sdiff]
        simp
      omega
    omega
  have hAle : A.card ≤ n := by
    calc A.card ≤ Finset.univ.card :=
          Finset.card_le_card (Finset.subset_univ A)
    _ = n := by simp
  omega

end GreeneData

end GreeneKleitman
