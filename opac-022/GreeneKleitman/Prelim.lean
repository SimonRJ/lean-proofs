module

public import GreeneKleitman.Basic

@[expose] public section

/-!
# OPAC-021/022: preliminaries

Basic facts about `asc`, `desc`, `A'` and `D'` from `GreeneKleitman.Basic`
(design §5.0): attainment of the `sSup` definitions, bounds, monotonicity,
and the values at `0` and at `k ≥ n`.  Everything here is in the
`GreeneData` namespace, so lemmas are used as e.g. `D.asc_le_length`,
`D.le_A'`, `D.exists_optimal_D'`, except for the generic
`sSup_mem_of_nonempty_bddAbove`.
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

open scoped List

/-- A nonempty bounded subset of `ℕ` attains its supremum. -/
theorem sSup_mem_of_nonempty_bddAbove {s : Set ℕ} (hne : s.Nonempty)
    (hb : BddAbove s) : sSup s ∈ s :=
  Nat.sSup_mem hne hb

namespace GreeneData

variable {n : ℕ} (D : GreeneData n)

/-! ## Chains: pairwise form and nodup -/

/-- An adjacentable list is pairwise `C`-related, earlier to later. -/
theorem Adjacentable.pairwise {l : List (Fin n)} (h : D.Adjacentable l) :
    l.Pairwise D.C := by
  have : IsTrans (Fin n) D.C := ⟨fun _ _ _ h₁ h₂ => D.C_trans h₁ h₂⟩
  exact List.isChain_iff_pairwise.mp h

/-- An `h`-ordered list is pairwise strictly increasing, earlier to later. -/
theorem HOrdered.pairwise {l : List (Fin n)} (h : D.HOrdered l) :
    l.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp h

/-- Earlier/later elements of an adjacentable list are `C`-related. -/
theorem Adjacentable.C_of_getElem_lt {l : List (Fin n)} (h : D.Adjacentable l)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    D.C (l[i]'hi) (l[j]'hj) :=
  List.pairwise_iff_getElem.mp (Adjacentable.pairwise D h) i j hi hj hij

/-- Earlier/later elements of an `h`-ordered list are strictly increasing. -/
theorem HOrdered.lt_of_getElem_lt {l : List (Fin n)} (h : D.HOrdered l)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i]'hi < l[j]'hj :=
  List.pairwise_iff_getElem.mp (HOrdered.pairwise D h) i j hi hj hij

/-- Adjacentable lists have distinct elements (since `C x y → x < y`). -/
theorem Adjacentable.nodup {l : List (Fin n)} (h : D.Adjacentable l) :
    l.Nodup :=
  (HOrdered.pairwise D h.hOrdered).nodup

/-- `h`-ordered lists have distinct elements. -/
theorem HOrdered.nodup {l : List (Fin n)} (h : D.HOrdered l) : l.Nodup :=
  (HOrdered.pairwise D h).nodup

/-! ## `asc` -/

/-- `asc` of a nonempty list is one plus the number of ascent adjacent
pairs. -/
theorem asc_eq_one_add_countP {l : List (Fin n)} (hl : l ≠ []) :
    D.asc l = 1 + (l.zip l.tail).countP (fun p => D.lt p.1 p.2) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y rest =>
      have ih' := ih (by simp)
      have hzip : ((x :: y :: rest).zip (x :: y :: rest).tail)
          = (x, y) :: ((y :: rest).zip (y :: rest).tail) := rfl
      rw [hzip, List.countP_cons]
      show D.asc (x :: y :: rest) = _
      rw [asc, ih']
      by_cases hxy : D.lt x y <;> simp [hxy]
      omega

/-- `asc l` plus the number of non-ascent adjacent pairs is `l.length`,
for nonempty `l`. -/
theorem asc_eq {l : List (Fin n)} (hl : l ≠ []) :
    D.asc l + (l.zip l.tail).countP (fun p => ¬ D.lt p.1 p.2) = l.length := by
  have hcount : (l.zip l.tail).countP (fun p => D.lt p.1 p.2)
        + (l.zip l.tail).countP (fun p => ¬ D.lt p.1 p.2)
      = (l.zip l.tail).length := by
    simpa using ((l.zip l.tail).length_eq_countP_add_countP
      (fun p => D.lt p.1 p.2)).symm
  have hzip : (l.zip l.tail).length = l.length - 1 := by
    rw [List.length_zip, List.length_tail]
    omega
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hl
  rw [D.asc_eq_one_add_countP hl]
  omega

theorem asc_le_length (l : List (Fin n)) : D.asc l ≤ l.length := by
  cases l with
  | nil => simp
  | cons x l =>
    have h := D.asc_eq (l := x :: l) (by simp)
    omega

theorem asc_pos {l : List (Fin n)} (hl : l ≠ []) : 0 < D.asc l := by
  rw [D.asc_eq_one_add_countP hl]
  omega

/-- Alias with the name used in the design document. -/
theorem asc_pos_of_ne {l : List (Fin n)} (hl : l ≠ []) : 0 < D.asc l :=
  D.asc_pos hl

/-! ## `desc` -/

/-- Any descending sublist bounds `desc` from below. -/
theorem le_desc {S T : List (Fin n)} (hT : T <+ S) (hdesc : D.IsDesc T) :
    T.length ≤ D.desc S := by
  apply Finset.le_sup
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
  exact ⟨hT, hdesc⟩

/-- `desc S` is attained by an actual descending sublist. -/
theorem exists_optimal_desc_sublist (S : List (Fin n)) :
    ∃ T : List (Fin n), T <+ S ∧ D.IsDesc T ∧ T.length = D.desc S := by
  have hne : (S.sublists.toFinset.filter D.IsDesc).Nonempty := by
    refine ⟨[], ?_⟩
    simp [IsDesc]
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ List.length hne
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_sublists] at hT
  refine ⟨T, hT.1, hT.2, ?_⟩
  apply le_antisymm
  · exact D.le_desc hT.1 hT.2
  · unfold desc
    apply Finset.sup_le
    intro U hU
    exact hmax U hU

theorem desc_le_length (S : List (Fin n)) : D.desc S ≤ S.length := by
  obtain ⟨T, hT, -, hlen⟩ := D.exists_optimal_desc_sublist S
  rw [← hlen]
  exact hT.length_le

/-- `desc` is monotone under taking sublists. -/
theorem desc_mono_sublist {l₁ l₂ : List (Fin n)} (h : l₁ <+ l₂) :
    D.desc l₁ ≤ D.desc l₂ := by
  obtain ⟨T, hT, hdesc, hlen⟩ := D.exists_optimal_desc_sublist l₁
  rw [← hlen]
  exact D.le_desc (hT.trans h) hdesc

/-- Alias for `desc_mono_sublist`. -/
theorem desc_le_desc_of_sublist {l₁ l₂ : List (Fin n)} (h : l₁ <+ l₂) :
    D.desc l₁ ≤ D.desc l₂ :=
  D.desc_mono_sublist h

theorem desc_eq_length_iff {S : List (Fin n)} :
    D.desc S = S.length ↔ D.IsDesc S := by
  constructor
  · intro h
    obtain ⟨T, hT, hdesc, hlen⟩ := D.exists_optimal_desc_sublist S
    have hTS : T = S := hT.eq_of_length (by omega)
    rwa [hTS] at hdesc
  · intro h
    exact le_antisymm (D.desc_le_length S) (D.le_desc (List.Sublist.refl S) h)

theorem isDesc_singleton (x : Fin n) : D.IsDesc [x] := by
  simp [IsDesc]

theorem desc_singleton (x : Fin n) : D.desc [x] = 1 :=
  le_antisymm (by simpa using D.desc_le_length [x])
    (D.le_desc (List.Sublist.refl [x]) (D.isDesc_singleton x))

theorem desc_pos_of_ne {S : List (Fin n)} (hS : S ≠ []) : 0 < D.desc S := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hS
  have h : 1 ≤ D.desc S := D.le_desc (S := S) (T := [x])
    (List.singleton_sublist.mpr hx) (D.isDesc_singleton x)
  omega

/-- Alias for `desc_pos_of_ne`. -/
theorem desc_pos {S : List (Fin n)} (hS : S ≠ []) : 0 < D.desc S :=
  D.desc_pos_of_ne hS

/-! ## Semi-overlap of empty and singleton lists -/

theorem not_semiOverlapping_nil_left (T : List (Fin n)) :
    ¬ D.SemiOverlapping [] T := by
  rintro ⟨a, ha, -⟩
  simp at ha

theorem not_semiOverlapping_nil_right (S : List (Fin n)) :
    ¬ D.SemiOverlapping S [] := by
  rintro ⟨-, -, b, hb, -⟩
  simp at hb

/-- Two singletons are never semi-overlapping: it would give `C` in both
directions, contradicting `C i j → i < j`. -/
theorem not_semiOverlapping_singleton_singleton (i j : Fin n) :
    ¬ D.SemiOverlapping [i] [j] := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, h₁, h₂⟩
  simp only [List.mem_singleton] at ha hb hc hd
  subst ha; subst hb; subst hc; subst hd
  have hji := D.C_lt_index h₁
  have hij := D.C_lt_index h₂
  exact not_lt.mpr hij.le hji

/-! ## Bounding families of disjoint lists -/

/-- The total length of a pairwise disjoint family of nodup lists of
elements of `Fin n` is at most `n`. -/
theorem sum_length_le_of_disjoint {k : ℕ} {S : Fin k → List (Fin n)}
    (hnodup : ∀ i, (S i).Nodup)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) :
    ∑ i, (S i).length ≤ n := by
  have hcard : ∑ i, (S i).length
      = (Finset.univ.biUnion fun i => (S i).toFinset).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (hnodup i)).symm
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hxj
      simp only [List.mem_toFinset] at hx hxj
      exact hdisj i j hij x hx hxj
  rw [hcard]
  calc (Finset.univ.biUnion fun i => (S i).toFinset).card
      ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-! ## `A'`: attainment, bounds, monotonicity -/

private theorem A'_set_le {k m : ℕ}
    (hm : m ∈ {m | ∃ S : Fin k → List (Fin n),
      (∀ i, D.Adjacentable (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      m = ∑ i, D.asc (S i)}) : m ≤ n := by
  obtain ⟨S, hS, hdisj, rfl⟩ := hm
  exact le_trans (Finset.sum_le_sum fun i _ => D.asc_le_length (S i))
    (sum_length_le_of_disjoint (fun i => (hS i).2) hdisj)

private theorem A'_set_bddAbove (k : ℕ) :
    BddAbove {m | ∃ S : Fin k → List (Fin n),
      (∀ i, D.Adjacentable (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      m = ∑ i, D.asc (S i)} :=
  ⟨n, fun _ hm => D.A'_set_le hm⟩

/-- Any valid family for `A' k` has `asc`-sum at most `A' k`. -/
theorem le_A' {k : ℕ} {S : Fin k → List (Fin n)}
    (hS : ∀ i, D.Adjacentable (S i) ∧ (S i).Nodup)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) :
    ∑ i, D.asc (S i) ≤ D.A' k :=
  le_csSup (D.A'_set_bddAbove k) ⟨S, hS, hdisj, rfl⟩

/-- `A' k` is attained by an actual family. -/
theorem exists_optimal_A' (k : ℕ) :
    ∃ S : Fin k → List (Fin n),
      (∀ i, D.Adjacentable (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      ∑ i, D.asc (S i) = D.A' k := by
  have hne : {m | ∃ S : Fin k → List (Fin n),
      (∀ i, D.Adjacentable (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      m = ∑ i, D.asc (S i)}.Nonempty :=
    ⟨0, fun _ => [], fun _ => ⟨List.isChain_nil, List.nodup_nil⟩,
      fun _ _ _ _ hx => by simp at hx, by simp⟩
  have hmem := sSup_mem_of_nonempty_bddAbove hne (D.A'_set_bddAbove k)
  obtain ⟨S, hS, hdisj, hsum⟩ := hmem
  exact ⟨S, hS, hdisj, hsum.symm⟩

theorem A'_zero : D.A' 0 = 0 := by
  obtain ⟨S, -, -, hsum⟩ := D.exists_optimal_A' 0
  simpa using hsum.symm

theorem A'_le (k : ℕ) : D.A' k ≤ n := by
  obtain ⟨S, hS, hdisj, hsum⟩ := D.exists_optimal_A' k
  rw [← hsum]
  exact D.A'_set_le ⟨S, hS, hdisj, rfl⟩

/-- Cases for the family obtained by appending an empty list. -/
theorem snoc_nil_cases {k : ℕ} (S : Fin k → List (Fin n))
    (i : Fin (k + 1)) :
    (i = Fin.last k ∧ Fin.snoc (α := fun _ : Fin (k + 1) => List (Fin n)) S [] i = [])
      ∨ ∃ i' : Fin k, i = Fin.castSucc i' ∧ Fin.snoc (α := fun _ : Fin (k + 1) => List (Fin n)) S [] i = S i' := by
  induction i using Fin.lastCases with
  | last => exact Or.inl ⟨rfl, Fin.snoc_last _ _⟩
  | cast i' => exact Or.inr ⟨i', rfl, Fin.snoc_castSucc _ _ _⟩

theorem A'_le_succ (k : ℕ) : D.A' k ≤ D.A' (k + 1) := by
  obtain ⟨S, hS, hdisj, hsum⟩ := D.exists_optimal_A' k
  rw [← hsum]
  have h := D.le_A' (S := Fin.snoc S [])
    (fun i => by
      rcases snoc_nil_cases S i with ⟨-, hi⟩ | ⟨i', -, hi⟩ <;> rw [hi]
      · exact ⟨List.isChain_nil, List.nodup_nil⟩
      · exact hS i')
    (fun i j hij x hx hxj => by
      rcases snoc_nil_cases S i with ⟨-, hi⟩ | ⟨i', rfl, hi⟩
      · rw [hi] at hx; simp at hx
      · rcases snoc_nil_cases S j with ⟨-, hj⟩ | ⟨j', rfl, hj⟩
        · rw [hj] at hxj; simp at hxj
        · rw [hi] at hx; rw [hj] at hxj
          by_cases hij' : i' = j'
          · exact hij (by rw [hij'])
          · exact hdisj i' j' hij' x hx hxj)
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.snoc_castSucc, Fin.snoc_last, asc_nil, add_zero] at h
  exact h

theorem A'_mono : Monotone D.A' :=
  monotone_nat_of_le_succ D.A'_le_succ

theorem A'_eq_n : D.A' n = n := by
  apply le_antisymm (D.A'_le n)
  have h := D.le_A' (S := fun i : Fin n => [i])
    (fun i => ⟨List.isChain_singleton i, by simp⟩)
    (fun i j hij x hx hxj => by
      simp only [List.mem_singleton] at hx hxj
      exact hij (hx.symm.trans hxj))
  simpa using h

theorem A'_eq_n_of_le {k : ℕ} (hk : n ≤ k) : D.A' k = n := by
  have h := D.A'_mono hk
  rw [D.A'_eq_n] at h
  exact le_antisymm (D.A'_le k) h

/-! ## `D'`: attainment, bounds, monotonicity -/

private theorem D'_set_le {k m : ℕ}
    (hm : m ∈ {m | ∃ S : Fin k → List (Fin n),
      (∀ i, D.HOrdered (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      (∀ i j, i ≠ j → ¬ D.SemiOverlapping (S i) (S j)) ∧
      m = ∑ i, D.desc (S i)}) : m ≤ n := by
  obtain ⟨S, hS, hdisj, -, rfl⟩ := hm
  exact le_trans (Finset.sum_le_sum fun i _ => D.desc_le_length (S i))
    (sum_length_le_of_disjoint (fun i => (hS i).2) hdisj)

private theorem D'_set_bddAbove (k : ℕ) :
    BddAbove {m | ∃ S : Fin k → List (Fin n),
      (∀ i, D.HOrdered (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      (∀ i j, i ≠ j → ¬ D.SemiOverlapping (S i) (S j)) ∧
      m = ∑ i, D.desc (S i)} :=
  ⟨n, fun _ hm => D.D'_set_le hm⟩

/-- Any valid family for `D' k` has `desc`-sum at most `D' k`. -/
theorem le_D' {k : ℕ} {S : Fin k → List (Fin n)}
    (hS : ∀ i, D.HOrdered (S i) ∧ (S i).Nodup)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j)
    (hsemi : ∀ i j, i ≠ j → ¬ D.SemiOverlapping (S i) (S j)) :
    ∑ i, D.desc (S i) ≤ D.D' k :=
  le_csSup (D.D'_set_bddAbove k) ⟨S, hS, hdisj, hsemi, rfl⟩

/-- `D' k` is attained by an actual family. -/
theorem exists_optimal_D' (k : ℕ) :
    ∃ S : Fin k → List (Fin n),
      (∀ i, D.HOrdered (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      (∀ i j, i ≠ j → ¬ D.SemiOverlapping (S i) (S j)) ∧
      ∑ i, D.desc (S i) = D.D' k := by
  have hne : {m | ∃ S : Fin k → List (Fin n),
      (∀ i, D.HOrdered (S i) ∧ (S i).Nodup) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) ∧
      (∀ i j, i ≠ j → ¬ D.SemiOverlapping (S i) (S j)) ∧
      m = ∑ i, D.desc (S i)}.Nonempty :=
    ⟨0, fun _ => [], fun _ => ⟨List.isChain_nil, List.nodup_nil⟩,
      fun _ _ _ _ hx => by simp at hx,
      fun _ _ _ => D.not_semiOverlapping_nil_left [], by simp⟩
  have hmem := sSup_mem_of_nonempty_bddAbove hne (D.D'_set_bddAbove k)
  obtain ⟨S, hS, hdisj, hsemi, hsum⟩ := hmem
  exact ⟨S, hS, hdisj, hsemi, hsum.symm⟩

theorem D'_zero : D.D' 0 = 0 := by
  obtain ⟨S, -, -, -, hsum⟩ := D.exists_optimal_D' 0
  simpa using hsum.symm

theorem D'_le (k : ℕ) : D.D' k ≤ n := by
  obtain ⟨S, hS, hdisj, hsemi, hsum⟩ := D.exists_optimal_D' k
  rw [← hsum]
  exact D.D'_set_le ⟨S, hS, hdisj, hsemi, rfl⟩

theorem D'_le_succ (k : ℕ) : D.D' k ≤ D.D' (k + 1) := by
  obtain ⟨S, hS, hdisj, hsemi, hsum⟩ := D.exists_optimal_D' k
  rw [← hsum]
  have h := D.le_D' (S := Fin.snoc S [])
    (fun i => by
      rcases snoc_nil_cases S i with ⟨-, hi⟩ | ⟨i', -, hi⟩ <;> rw [hi]
      · exact ⟨List.isChain_nil, List.nodup_nil⟩
      · exact hS i')
    (fun i j hij x hx hxj => by
      rcases snoc_nil_cases S i with ⟨-, hi⟩ | ⟨i', rfl, hi⟩
      · rw [hi] at hx; simp at hx
      · rcases snoc_nil_cases S j with ⟨-, hj⟩ | ⟨j', rfl, hj⟩
        · rw [hj] at hxj; simp at hxj
        · rw [hi] at hx; rw [hj] at hxj
          by_cases hij' : i' = j'
          · exact hij (by rw [hij'])
          · exact hdisj i' j' hij' x hx hxj)
    (fun i j hij hsemi' => by
      rcases snoc_nil_cases S i with ⟨-, hi⟩ | ⟨i', rfl, hi⟩
      · rw [hi] at hsemi'; exact D.not_semiOverlapping_nil_left _ hsemi'
      · rcases snoc_nil_cases S j with ⟨-, hj⟩ | ⟨j', rfl, hj⟩
        · rw [hj] at hsemi'; exact D.not_semiOverlapping_nil_right _ hsemi'
        · rw [hi, hj] at hsemi'
          by_cases hij' : i' = j'
          · exact hij (by rw [hij'])
          · exact hsemi i' j' hij' hsemi')
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.snoc_castSucc, Fin.snoc_last, desc_nil, add_zero] at h
  exact h

theorem D'_mono : Monotone D.D' :=
  monotone_nat_of_le_succ D.D'_le_succ

theorem D'_eq_n : D.D' n = n := by
  apply le_antisymm (D.D'_le n)
  have h := D.le_D' (S := fun i : Fin n => [i])
    (fun i => ⟨List.isChain_singleton i, by simp⟩)
    (fun i j hij x hx hxj => by
      simp only [List.mem_singleton] at hx hxj
      exact hij (hx.symm.trans hxj))
    (fun i j _ => D.not_semiOverlapping_singleton_singleton i j)
  simpa [D.desc_singleton] using h

theorem D'_eq_n_of_le {k : ℕ} (hk : n ≤ k) : D.D' k = n := by
  have h := D.D'_mono hk
  rw [D.D'_eq_n] at h
  exact le_antisymm (D.D'_le k) h

/-! ## Parts beyond `n` (immediate corollaries) -/

theorem lam_eq_zero_of_le {k : ℕ} (hk : n ≤ k) : D.lam k = 0 := by
  unfold lam
  rw [D.A'_eq_n_of_le (le_trans hk (Nat.le_succ k)), D.A'_eq_n_of_le hk,
    Nat.sub_self]

theorem mu_eq_zero_of_le {k : ℕ} (hk : n ≤ k) : D.mu k = 0 := by
  unfold mu
  rw [D.D'_eq_n_of_le (le_trans hk (Nat.le_succ k)), D.D'_eq_n_of_le hk,
    Nat.sub_self]

end GreeneData

end GreeneKleitman
