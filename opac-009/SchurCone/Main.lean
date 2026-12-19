module

public import SchurCone.Endpoints
public import SchurCone.Dominance

@[expose] public section

/-!
# OPAC-009: proof of the main theorem (§5 of the Anderson manuscript)

`nested_whiteExtreme`: a nested multiset `A` of total degree `N ≥ 1`
spans an extreme ray, assuming the reduction hypothesis `hreduction`
(Lemma 2.2 of the manuscript: any positive decomposition of `s_A` into
products `s_B`, `B ≠ A`, of the same total degree can be replaced by one
in which every `B` is nested).

The proof follows §5 of the manuscript, with the interval `I = [1, N]`
in place of `[w, u]` (every pair of a competitor of total degree `N`
automatically lies inside `[1, N]`, so no min/max part is needed):

* dominance (`topSum_parts_le_of_decomp`) bounds the number of parts of
  each competitor, forcing exactly `m` pairs (as for `A`) and at most
  one singleton, none if `A` has none;
* interval degeneration on `[1, N]` gives the endpoint polynomial
  identity `K_A P_D = ∑_B α_B P_{M_B}` with `α_B > 0`, and on every
  subinterval the count inequalities feeding the endpoint inequalities
  (Lemma 4.1);
* no singleton: the coefficient of `δ^{β(D)}` (Lemma 4.2(1)) singles
  out a competitor with the same bottoms, weight equality and the top
  inequalities give the same tops, and reconstruction (Lemma 4.3)
  gives `B = A`;
* singleton `(c)`: nestedness splits the pairs into blocks below, at,
  and above `c`; interval counts force the same block sizes for each
  competitor and the middle block to agree; cancelling `P_{D₀}`, the
  mixed monomial `θ = δ^{τ(D₋)+1} δ^{β(D₊)}` (extremal-weight form of
  Lemma 4.2) singles out a competitor with `τ(M₋) = τ(D₋)` and
  `β(M₊) = β(D₊)`; dominance comparisons on the `2m₊` largest and the
  `2m₀ + 2m₊ + 1` largest parts then force the remaining endpoint sums
  and the singleton to agree, and reconstruction per block gives
  `B = A`.
-/

namespace SchurCone

open MvPolynomial

/-! ## Auxiliary lemmas about `topSum` -/

private lemma sum_le_sum_of_le {Q P : Multiset ℕ} (h : Q ≤ P) :
    Q.sum ≤ P.sum := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp [Multiset.sum_add]

private lemma sum_map_le_sum_map {α : Type*} {s : Multiset α}
    {f g : α → ℕ} (h : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private lemma sort_sum (P : Multiset ℕ) : (P.sort (· ≥ ·)).sum = P.sum := by
  rw [← Multiset.sum_coe, Multiset.sort_eq]

lemma topSum_card (P : Multiset ℕ) : topSum P.card P = P.sum := by
  unfold topSum
  rw [List.take_of_length_le (by rw [Multiset.length_sort]), sort_sum]

lemma topSum_le_sum (k : ℕ) (P : Multiset ℕ) : topSum k P ≤ P.sum := by
  have h := congrArg List.sum (List.take_append_drop k (P.sort (· ≥ ·)))
  rw [List.sum_append, sort_sum] at h
  unfold topSum
  omega

lemma topSum_lt_sum {k : ℕ} {P : Multiset ℕ} (hk : k < P.card)
    (hpos : ∀ p ∈ P, 0 < p) : topSum k P < P.sum := by
  have h := congrArg List.sum (List.take_append_drop k (P.sort (· ≥ ·)))
  rw [List.sum_append, sort_sum] at h
  have hdrop : 0 < ((P.sort (· ≥ ·)).drop k).sum := by
    have hlen : 0 < ((P.sort (· ≥ ·)).drop k).length := by
      rw [List.length_drop, Multiset.length_sort]
      omega
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, (P.sort (· ≥ ·)).drop k = x :: xs := by
      cases hd : (P.sort (· ≥ ·)).drop k with
      | nil => simp [hd] at hlen
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hxmem : x ∈ P := by
      have : x ∈ P.sort (· ≥ ·) :=
        List.mem_of_mem_drop (by rw [hxs]; exact List.mem_cons_self)
      have h2 : x ∈ (↑(P.sort (· ≥ ·)) : Multiset ℕ) := Multiset.mem_coe.mpr this
      rwa [Multiset.sort_eq] at h2
    rw [hxs]
    simp only [List.sum_cons]
    have := hpos x hxmem
    omega
  unfold topSum
  omega

/-- The sum of any `k`-element submultiset is at most `topSum k`. -/
lemma sum_le_topSum_of_le {Q P : Multiset ℕ} (h : Q ≤ P) {k : ℕ}
    (hk : Q.card = k) : Q.sum ≤ topSum k P := by
  cases k with
  | zero =>
    have : Q = 0 := Multiset.card_eq_zero.mp hk
    simp [this, topSum]
  | succ k =>
    obtain ⟨t, ht⟩ := exists_threshold_eq_topSum P (k := k + 1) (by omega)
    have h1 : Q.sum ≤ (k + 1) * t + ((Q.map fun q => q - t).sum) := by
      have hle : (Q.map fun q => q).sum
          ≤ (Q.map fun q => t + (q - t)).sum :=
        sum_map_le_sum_map fun q _ => by omega
      rw [Multiset.sum_map_add] at hle
      simp only [Multiset.map_id'] at hle
      have hconst : (Q.map fun _ => t).sum = (k + 1) * t := by
        rw [Multiset.map_const', Multiset.sum_replicate, hk, smul_eq_mul]
      omega
    have h2 : ((Q.map fun q => q - t).sum) ≤ ((P.map fun q => q - t).sum) :=
      sum_le_sum_of_le (Multiset.map_le_map h)
    omega

/-- If `Q` and `R` are separated by a threshold `t`, the
`Q.card` largest elements of `Q + R` are exactly those of `Q`. -/
lemma topSum_eq_sum_of_split {Q R : Multiset ℕ} (t : ℕ)
    (hQ : ∀ q ∈ Q, t ≤ q) (hR : ∀ r ∈ R, r ≤ t) :
    topSum Q.card (Q + R) = Q.sum := by
  apply le_antisymm _ (sum_le_topSum_of_le le_self_add rfl)
  have h := topSum_le_threshold (Q + R) Q.card t
  rw [Multiset.map_add, Multiset.sum_add] at h
  have hR0 : ((R.map fun r => r - t).sum) = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    calc ((R.map fun r => r - t).sum)
        ≤ ((R.map fun _ => 0).sum) :=
          sum_map_le_sum_map fun r hr => by
            have := hR r hr; omega
      _ = 0 := by simp
  have hQsum : ((Q.map fun q => q - t).sum) + Q.card * t = Q.sum := by
    have : (Q.map fun q => (q - t) + t).sum = Q.sum := by
      rw [Multiset.map_congr rfl (g := fun q => q)
        (fun q hq => Nat.sub_add_cancel (hQ q hq))]
      simp
    rw [Multiset.sum_map_add] at this
    have hconst : (Q.map fun _ => t).sum = Q.card * t := by simp
    omega
  omega

/-- One more than the separated block: `topSum (Q.card + 1)` exceeds
`Q.sum` by at most the threshold. -/
lemma topSum_succ_le_of_split {Q R : Multiset ℕ} (t : ℕ)
    (hQ : ∀ q ∈ Q, t ≤ q) (hR : ∀ r ∈ R, r ≤ t) :
    topSum (Q.card + 1) (Q + R) ≤ Q.sum + t := by
  have h := topSum_le_threshold (Q + R) (Q.card + 1) t
  rw [Multiset.map_add, Multiset.sum_add] at h
  have hR0 : ((R.map fun r => r - t).sum) = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    calc ((R.map fun r => r - t).sum)
        ≤ ((R.map fun _ => 0).sum) :=
          sum_map_le_sum_map fun r hr => by
            have := hR r hr; omega
      _ = 0 := by simp
  have hQsum : ((Q.map fun q => q - t).sum) + Q.card * t = Q.sum := by
    have : (Q.map fun q => (q - t) + t).sum = Q.sum := by
      rw [Multiset.map_congr rfl (g := fun q => q)
        (fun q hq => Nat.sub_add_cancel (hQ q hq))]
      simp
    rw [Multiset.sum_map_add] at this
    have hconst : (Q.map fun _ => t).sum = Q.card * t := by simp
    omega
  have hexp : (Q.card + 1) * t = Q.card * t + t := by ring
  omega

/-- If `Q` has `k + 1` elements all `> t` and `R`'s elements are `≤ t`,
the `k` largest elements of `Q + R` sum to at most `Q.sum - (t + 1)`. -/
lemma topSum_add_le_of_card_succ {Q R : Multiset ℕ} {k t : ℕ}
    (hcard : Q.card = k + 1) (hQ : ∀ q ∈ Q, t < q)
    (hR : ∀ r ∈ R, r ≤ t) :
    topSum k (Q + R) + (t + 1) ≤ Q.sum := by
  have hQne : Q ≠ 0 := by
    intro h0
    simp [h0] at hcard
  obtain ⟨q₀, hq₀, hmin⟩ := Multiset.exists_min_image id hQne
  simp only [id_eq] at hmin
  set Q' := Q.erase q₀ with hQ'def
  have hcard' : Q'.card = k := by
    rw [hQ'def, Multiset.card_erase_of_mem hq₀, hcard]
    simp
  have hsplit : Q + R = Q' + (R + {q₀}) := by
    conv_lhs => rw [← Multiset.cons_erase hq₀]
    rw [hQ'def, Multiset.cons_add, ← Multiset.singleton_add]
    ac_rfl
  have htop : topSum k (Q + R) = Q'.sum := by
    rw [hsplit, ← hcard']
    apply topSum_eq_sum_of_split q₀
    · intro q hq
      exact hmin q (Multiset.mem_of_mem_erase hq)
    · intro r hr
      rw [Multiset.mem_add] at hr
      rcases hr with hr | hr
      · have h1 := hR r hr
        have h2 := hQ q₀ hq₀
        omega
      · rw [Multiset.mem_singleton] at hr
        omega
  have hsum : Q.sum = q₀ + Q'.sum := by
    conv_lhs => rw [← Multiset.cons_erase hq₀]
    simp [hQ'def]
  have hq₀t := hQ q₀ hq₀
  omega

/-! ## Splitting factors into pairs and singletons -/

/-- The pair factors of `A`. -/
def pairFactors (A : Multiset Factor) : Multiset Factor :=
  A.filter fun f => 1 ≤ f.b

/-- The singleton factors of `A`. -/
def singFactors (A : Multiset Factor) : Multiset Factor :=
  A.filter fun f => f.b = 0

lemma pairFactors_add_singFactors (A : Multiset Factor) :
    pairFactors A + singFactors A = A :=
  filter_pair_add_singleton A

lemma mem_pairFactors {f : Factor} {A : Multiset Factor} :
    f ∈ pairFactors A ↔ f ∈ A ∧ 1 ≤ f.b :=
  Multiset.mem_filter

lemma mem_singFactors {f : Factor} {A : Multiset Factor} :
    f ∈ singFactors A ↔ f ∈ A ∧ f.b = 0 :=
  Multiset.mem_filter

lemma pairFactors_le (A : Multiset Factor) : pairFactors A ≤ A :=
  Multiset.filter_le _ A

lemma singFactors_le (A : Multiset Factor) : singFactors A ≤ A :=
  Multiset.filter_le _ A

lemma all_pairs_pairFactors (A : Multiset Factor) :
    ∀ _f ∈ pairFactors A, 1 ≤ _f.b :=
  fun f hf => (mem_pairFactors.mp hf).2

lemma pairFactors_of_all_pairs {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) : pairFactors D = D :=
  Multiset.filter_eq_self.mpr hD

lemma topsOf_pairFactors (A : Multiset Factor) :
    topsOf (pairFactors A) = topsOf A := by
  rw [topsOf_of_all_pairs (all_pairs_pairFactors A), topsOf_eq]
  rfl

lemma bottomsOf_pairFactors (A : Multiset Factor) :
    bottomsOf (pairFactors A) = bottomsOf A := by
  rw [bottomsOf_of_all_pairs (all_pairs_pairFactors A), bottomsOf_eq]
  rfl

lemma card_topsOf' (A : Multiset Factor) :
    (topsOf A).card = (pairFactors A).card := by
  rw [topsOf_eq, Multiset.card_map]
  rfl

lemma card_bottomsOf' (A : Multiset Factor) :
    (bottomsOf A).card = (pairFactors A).card := by
  rw [bottomsOf_eq, Multiset.card_map]
  rfl

lemma card_topsOf_of_all_pairs {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) : (topsOf D).card = D.card := by
  rw [topsOf_of_all_pairs hD, Multiset.card_map]

lemma card_bottomsOf_of_all_pairs {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) : (bottomsOf D).card = D.card := by
  rw [bottomsOf_of_all_pairs hD, Multiset.card_map]

lemma topsOf_add (X Y : Multiset Factor) :
    topsOf (X + Y) = topsOf X + topsOf Y := by
  rw [topsOf_eq, topsOf_eq, topsOf_eq, Multiset.filter_add,
    Multiset.map_add]

lemma bottomsOf_add (X Y : Multiset Factor) :
    bottomsOf (X + Y) = bottomsOf X + bottomsOf Y := by
  rw [bottomsOf_eq, bottomsOf_eq, bottomsOf_eq, Multiset.filter_add,
    Multiset.map_add]

lemma singlesOf_add (X Y : Multiset Factor) :
    singlesOf (X + Y) = singlesOf X + singlesOf Y := by
  unfold singlesOf
  rw [Multiset.filter_add, Multiset.map_add]

private lemma partsMultiset_add (X Y : Multiset Factor) :
    partsMultiset (X + Y) = partsMultiset X + partsMultiset Y := by
  unfold partsMultiset
  rw [Multiset.add_bind]

/-- The parts of `A` are its tops, its bottoms, and its singleton parts. -/
lemma partsMultiset_eq (A : Multiset Factor) :
    partsMultiset A = topsOf A + bottomsOf A + singlesOf A := by
  conv_lhs => rw [← pairFactors_add_singFactors A]
  rw [partsMultiset_add]
  have hpairs : partsMultiset (pairFactors A) = topsOf A + bottomsOf A := by
    unfold partsMultiset
    rw [Multiset.bind_congr (g := fun f => ({f.a} : Multiset ℕ) + {f.b})
      (fun f hf => by
        unfold Factor.parts
        rw [ite_eq_right (by have := (mem_pairFactors.mp hf).2; omega)]
        simp [Multiset.singleton_add])]
    rw [Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton,
      topsOf_eq, bottomsOf_eq]
    rfl
  have hsings : partsMultiset (singFactors A) = singlesOf A := by
    unfold partsMultiset singlesOf
    rw [Multiset.bind_congr (g := fun f => ({f.a} : Multiset ℕ))
      (fun f hf => by
        unfold Factor.parts
        rw [ite_eq_left (mem_singFactors.mp hf).2])]
    rw [Multiset.bind_singleton]
    rfl
  rw [hpairs, hsings]

lemma card_partsMultiset (A : Multiset Factor) :
    (partsMultiset A).card
      = 2 * (pairFactors A).card + (singlesOf A).card := by
  rw [partsMultiset_eq, Multiset.card_add, Multiset.card_add,
    card_topsOf', card_bottomsOf']
  omega

lemma totalDegree_eq_sums (A : Multiset Factor) :
    totalDegree A
      = (topsOf A).sum + (bottomsOf A).sum + (singlesOf A).sum := by
  rw [← partsMultiset_sum, partsMultiset_eq, Multiset.sum_add,
    Multiset.sum_add]

/-- Weight of a multiset of pairs: tops plus bottoms. -/
lemma totalDegree_of_all_pairs {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) :
    totalDegree D = (topsOf D).sum + (bottomsOf D).sum := by
  rw [totalDegree_eq_sums, singlesOf_of_all_pairs hD]
  simp

lemma totalDegree_eq_pair_add_singles (A : Multiset Factor) :
    totalDegree A = totalDegree (pairFactors A) + (singlesOf A).sum := by
  rw [totalDegree_of_all_pairs (all_pairs_pairFactors A),
    topsOf_pairFactors, bottomsOf_pairFactors, totalDegree_eq_sums,
    add_assoc]

lemma a_le_totalDegree {f : Factor} {A : Multiset Factor} (hf : f ∈ A) :
    f.a ≤ totalDegree A := by
  have h1 : f.degree ≤ totalDegree A := by
    unfold totalDegree
    exact Multiset.single_le_sum (fun x _ => Nat.zero_le x) f.degree
      (Multiset.mem_map.mpr ⟨f, hf, rfl⟩)
  unfold Factor.degree at h1
  omega

lemma mem_topsOf_of_all_pairs {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) {x : ℕ} (hx : x ∈ topsOf D) :
    ∃ f ∈ D, f.a = x := by
  rw [topsOf_of_all_pairs hD] at hx
  obtain ⟨f, hf, hfx⟩ := Multiset.mem_map.mp hx
  exact ⟨f, hf, hfx⟩

lemma mem_bottomsOf_of_all_pairs {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) {x : ℕ} (hx : x ∈ bottomsOf D) :
    ∃ f ∈ D, f.b = x := by
  rw [bottomsOf_of_all_pairs hD] at hx
  obtain ⟨f, hf, hfx⟩ := Multiset.mem_map.mp hx
  exact ⟨f, hf, hfx⟩

/-! ## Nestedness basics -/

private lemma interlace_symm' :
    Std.Symm (fun x y : Factor => ¬ Interlace x y) :=
  ⟨fun {_x _y} h hi => h (interlace_symm.mp hi)⟩

lemma nested_subset {X Y : Multiset Factor} (hY : Y ≤ X)
    (hX : Nested X) : Nested Y := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.mp hY
  obtain ⟨l, hl, hlp⟩ := hX
  obtain ⟨l₁, rfl⟩ : ∃ l : List Factor, (↑l : Multiset Factor) = Y :=
    Quotient.exists_rep Y
  obtain ⟨l₂, rfl⟩ : ∃ l : List Factor, (↑l : Multiset Factor) = Z :=
    Quotient.exists_rep Z
  rw [Multiset.coe_add] at hl
  have hperm : (l₁ ++ l₂).Perm l := Multiset.coe_eq_coe.mp hl
  have hpair : List.Pairwise (fun x y => ¬ Interlace x y) (l₁ ++ l₂) :=
    (hperm.pairwise_iff (fun {x y} h hi => h (interlace_symm.mp hi))).mpr hlp
  exact ⟨l₁, rfl, (List.pairwise_append.mp hpair).1⟩

lemma nested_cons_cons {f g : Factor} {X : Multiset Factor}
    (h : Nested (f ::ₘ g ::ₘ X)) : ¬ Interlace f g := by
  obtain ⟨l, hl, hlp⟩ := h
  obtain ⟨lX, rfl⟩ : ∃ l : List Factor, (↑l : Multiset Factor) = X :=
    Quotient.exists_rep X
  rw [Multiset.cons_coe, Multiset.cons_coe] at hl
  have hperm : (f :: g :: lX).Perm l := Multiset.coe_eq_coe.mp hl
  have hpair : List.Pairwise (fun x y => ¬ Interlace x y) (f :: g :: lX) :=
    (hperm.pairwise_iff (fun {x y} h hi => h (interlace_symm.mp hi))).mpr hlp
  exact (List.pairwise_cons.mp hpair).1 g List.mem_cons_self

lemma card_singlesOf_le_one {A : Multiset Factor} (hA : Nested A) :
    (singlesOf A).card ≤ 1 := by
  rw [card_singlesOf]
  show (singFactors A).card ≤ 1
  by_contra h
  push Not at h
  obtain ⟨l, hl⟩ : ∃ l : List Factor, (↑l : Multiset Factor)
      = singFactors A := Quotient.exists_rep _
  have hcard : 2 ≤ l.length := by
    have h2 : (singFactors A).card = l.length := by rw [← hl]; simp
    omega
  obtain ⟨f, g, T, hT⟩ : ∃ f g T, singFactors A = f ::ₘ g ::ₘ T := by
    cases l with
    | nil => simp at hcard
    | cons f l =>
      cases l with
      | nil => simp at hcard
      | cons g l => exact ⟨f, g, ↑l, by rw [← hl]; simp⟩
  have hnest : Nested (singFactors A) :=
    nested_subset (singFactors_le A) hA
  rw [hT] at hnest
  have hnot := nested_cons_cons hnest
  have hf : f.b = 0 := by
    have : f ∈ singFactors A := by rw [hT]; exact Multiset.mem_cons_self f _
    exact (mem_singFactors.mp this).2
  have hg : g.b = 0 := by
    have : g ∈ singFactors A := by
      rw [hT]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self g T)
    exact (mem_singFactors.mp this).2
  apply hnot
  unfold Interlace
  rw [ite_eq_left ⟨hf, hg⟩]
  trivial

private lemma prodPoly_ne_zero (A : Multiset Factor) : prodPoly A ≠ 0 := by
  have hw : Concave (fun q : ℕ => -(q : ℝ) ^ 2) := by
    constructor
    · simp
    · intro a b hb1 hba
      have hb1' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub hb1]; simp
      have hba' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
      simp only []
      push_cast [hb1']
      nlinarith [hba']
  have hcoeff := (prodPoly_leading hw A).1
  intro h0
  rw [h0] at hcoeff
  simp at hcoeff

lemma endpointPoly_ne_zero (D : Multiset Factor) : endpointPoly D ≠ 0 := by
  unfold endpointPoly
  apply Multiset.prod_ne_zero
  intro hmem
  obtain ⟨f, -, hf⟩ := Multiset.mem_map.mp hmem
  have hc := congrArg
    (fun p : MvPolynomial ℕ ℝ => p.coeff (Finsupp.single f.b 1)) hf
  have hne : Finsupp.single f.b 1 ≠ Finsupp.single (f.a + 1) 1 := by
    intro hEq
    have h2 := congrFun (congrArg DFunLike.coe hEq) f.b
    simp [Finsupp.single_eq_of_ne (show f.b ≠ f.a + 1 by
      have := f.hb; omega)] at h2
  simp [show f.b ≠ f.a + 1 by have := f.hb; omega] at hc

lemma expOf_injective {P Q : Multiset ℕ} (h : expOf P = expOf Q) :
    P = Q := by
  apply Multiset.ext.mpr
  intro k
  have h2 := congrFun (congrArg DFunLike.coe h) k
  simpa [expOf, Multiset.toFinsupp_apply] using h2

lemma wt_expOf_map (w : ℕ → ℤ) (s : Multiset ℕ) :
    Interval.wt w (expOf s) = (s.map w).sum := by
  induction s using Multiset.induction with
  | empty => simp [Interval.wt_zero]
  | cons a s ih =>
    have hcons : expOf (a ::ₘ s) = expOf {a} + expOf s := by
      rw [← Multiset.singleton_add, expOf_add]
    rw [hcons, Interval.wt_add, ih]
    have hsing : expOf ({a} : Multiset ℕ) = Finsupp.single a 1 := by
      simp [expOf]
    rw [hsing, Interval.wt_single]
    simp [Multiset.map_cons, Multiset.sum_cons]

/-! ## Filter partitions and interval counts -/

private lemma filter_partition3 {P : Multiset Factor}
    {p q r : Factor → Prop} [DecidablePred p] [DecidablePred q]
    [DecidablePred r]
    (hdisj : ∀ f, ¬ (p f ∧ q f) ∧ ¬ (p f ∧ r f) ∧ ¬ (q f ∧ r f))
    (hcov : ∀ f ∈ P, p f ∨ q f ∨ r f) :
    P.filter p + P.filter q + P.filter r = P := by
  apply Multiset.ext.mpr
  intro a
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter,
    Multiset.count_filter, Multiset.count_filter]
  by_cases hp : p a
  · have hq : ¬ q a := fun hq => (hdisj a).1 ⟨hp, hq⟩
    have hr : ¬ r a := fun hr => (hdisj a).2.1 ⟨hp, hr⟩
    simp [hp, hq, hr]
  · by_cases hq : q a
    · have hr : ¬ r a := fun hr => (hdisj a).2.2 ⟨hq, hr⟩
      simp [hp, hq, hr]
    · by_cases hr : r a
      · simp [hp, hq, hr]
      · have ha : a ∉ P := fun ha => by
          rcases hcov a ha with h | h | h <;> contradiction
        simp [hp, hq, hr, Multiset.count_eq_zero.mpr ha]

private lemma filter_add_le_of_disjoint {P : Multiset Factor}
    {p q r : Factor → Prop} [DecidablePred p] [DecidablePred q]
    [DecidablePred r]
    (hdisj : ∀ f, ¬ (p f ∧ q f) ∧ ¬ (p f ∧ r f) ∧ ¬ (q f ∧ r f)) :
    P.filter p + P.filter q + P.filter r ≤ P := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter,
    Multiset.count_filter, Multiset.count_filter]
  by_cases hp : p a
  · have hq : ¬ q a := fun hq => (hdisj a).1 ⟨hp, hq⟩
    have hr : ¬ r a := fun hr => (hdisj a).2.1 ⟨hp, hr⟩
    simp [hp, hq, hr]
  · by_cases hq : q a
    · have hr : ¬ r a := fun hr => (hdisj a).2.2 ⟨hq, hr⟩
      simp [hp, hq, hr]
    · by_cases hr : r a
      · simp [hp, hq, hr]
      · simp [hp, hq, hr]

/-- Interval counts do not see a summand with no pairs inside. -/
lemma intervalCount_add_eq {x y : ℕ} (hx : 1 ≤ x)
    {D R : Multiset Factor}
    (hR : ∀ f ∈ R, ¬ (x ≤ f.b ∧ f.a ≤ y)) :
    intervalCount x y (D + R) = intervalCount x y D := by
  rw [intervalCount_eq_card_filter hx, intervalCount_eq_card_filter hx,
    Multiset.filter_add, Multiset.filter_eq_nil.mpr hR]
  simp

lemma intervalCount_pairFactors {x y : ℕ} (hx : 1 ≤ x)
    (A : Multiset Factor) :
    intervalCount x y (pairFactors A) = intervalCount x y A := by
  have h : intervalCount x y (pairFactors A + singFactors A)
      = intervalCount x y (pairFactors A) :=
    intervalCount_add_eq hx (fun f hf hcon => by
      have hb := (mem_singFactors.mp hf).2
      omega)
  rw [pairFactors_add_singFactors] at h
  exact h.symm

lemma intervalCount_one_eq_card {N : ℕ} {A : Multiset Factor}
    (hdeg : totalDegree A = N) :
    intervalCount 1 N A = (pairFactors A).card := by
  rw [intervalCount_eq_card_filter (le_refl 1)]
  congr 1
  apply Multiset.filter_congr
  intro f hf
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_⟩
    have := a_le_totalDegree hf
    omega

lemma intervalPoly_one_eq {N : ℕ} {A : Multiset Factor}
    (hdeg : totalDegree A = N) :
    intervalPoly 1 N A = endpointPoly (pairFactors A) := by
  rw [intervalPoly_eq_endpointPoly_filter (le_refl 1)]
  congr 1
  apply Multiset.filter_congr
  intro f hf
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_⟩
    have := a_le_totalDegree hf
    omega

lemma factor_eq_of_a_b {f : Factor} {c d : ℕ} (ha : f.a = c)
    (hb : f.b = d) {hc : 1 ≤ c} {hdc : d ≤ c} :
    f = ⟨c, d, hc, hdc⟩ := by
  obtain ⟨a, b, ha', hb'⟩ := f
  simp only [] at ha hb
  subst ha; subst hb
  rfl


/-! ## Blocks around a singleton `(c)` -/

/-- Pairs with top `< c`. -/
def lowerBlock (c : ℕ) (A : Multiset Factor) : Multiset Factor :=
  (pairFactors A).filter fun f => f.a < c

/-- Pairs equal to `(c, c)`. -/
def midBlock (c : ℕ) (A : Multiset Factor) : Multiset Factor :=
  (pairFactors A).filter fun f => f.a = c ∧ f.b = c

/-- Pairs with bottom `> c`. -/
def upperBlock (c : ℕ) (A : Multiset Factor) : Multiset Factor :=
  (pairFactors A).filter fun f => c < f.b

lemma mem_lowerBlock {c : ℕ} {f : Factor} {A : Multiset Factor} :
    f ∈ lowerBlock c A ↔ f ∈ pairFactors A ∧ f.a < c :=
  Multiset.mem_filter

lemma mem_midBlock {c : ℕ} {f : Factor} {A : Multiset Factor} :
    f ∈ midBlock c A ↔ f ∈ pairFactors A ∧ (f.a = c ∧ f.b = c) :=
  Multiset.mem_filter

lemma mem_upperBlock {c : ℕ} {f : Factor} {A : Multiset Factor} :
    f ∈ upperBlock c A ↔ f ∈ pairFactors A ∧ c < f.b :=
  Multiset.mem_filter

lemma all_pairs_lowerBlock (c : ℕ) (A : Multiset Factor) :
    ∀ f ∈ lowerBlock c A, 1 ≤ f.b :=
  fun f hf => all_pairs_pairFactors A f (mem_lowerBlock.mp hf).1

lemma all_pairs_midBlock (c : ℕ) (A : Multiset Factor) :
    ∀ f ∈ midBlock c A, 1 ≤ f.b :=
  fun f hf => all_pairs_pairFactors A f (mem_midBlock.mp hf).1

lemma all_pairs_upperBlock (c : ℕ) (A : Multiset Factor) :
    ∀ f ∈ upperBlock c A, 1 ≤ f.b :=
  fun f hf => all_pairs_pairFactors A f (mem_upperBlock.mp hf).1

lemma lowerBlock_le (c : ℕ) (A : Multiset Factor) :
    lowerBlock c A ≤ A :=
  (Multiset.filter_le _ _).trans (pairFactors_le A)

lemma midBlock_le (c : ℕ) (A : Multiset Factor) :
    midBlock c A ≤ A :=
  (Multiset.filter_le _ _).trans (pairFactors_le A)

lemma upperBlock_le (c : ℕ) (A : Multiset Factor) :
    upperBlock c A ≤ A :=
  (Multiset.filter_le _ _).trans (pairFactors_le A)

private lemma block_disj (c : ℕ) (f : Factor) :
    ¬ (f.a < c ∧ (f.a = c ∧ f.b = c)) ∧ ¬ (f.a < c ∧ c < f.b)
      ∧ ¬ ((f.a = c ∧ f.b = c) ∧ c < f.b) := by
  have hb := f.hb
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Nestedness against a singleton `(c)` splits the pairs into the
three blocks. -/
lemma pairFactors_eq_blocks_of_nested {c : ℕ} {A : Multiset Factor}
    (hA : Nested A) {s : Factor} (hs : s ∈ A) (hsb : s.b = 0)
    (hsa : s.a = c) :
    pairFactors A = lowerBlock c A + midBlock c A + upperBlock c A := by
  unfold lowerBlock midBlock upperBlock
  rw [filter_partition3 (block_disj c)]
  intro f hf
  have hfb : 1 ≤ f.b := all_pairs_pairFactors A f hf
  by_cases h1 : f.a < c
  · exact Or.inl h1
  · by_cases h2 : c < f.b
    · exact Or.inr (Or.inr h2)
    · refine Or.inr (Or.inl ?_)
      by_contra hmid
      have hfA : f ∈ A := (mem_pairFactors.mp hf).1
      have hne : f ≠ s := by
        intro hEq
        rw [hEq, hsb] at hfb
        omega
      have hnot : ¬ Interlace f s :=
        @Multiset.Pairwise.forall _ _ _ interlace_symm' hA _ hfA _ hs hne
      apply hnot
      unfold Interlace
      rw [ite_eq_right (by omega : ¬ (f.b = 0 ∧ s.b = 0)),
        ite_eq_right (by omega : ¬ f.b = 0), ite_eq_left hsb]
      have hb := f.hb
      refine ⟨by omega, by omega, by omega⟩

/-- The three blocks of any competitor are disjoint submultisets of its
pairs. -/
lemma blocks_le_pairFactors (c : ℕ) (A : Multiset Factor) :
    lowerBlock c A + midBlock c A + upperBlock c A ≤ pairFactors A :=
  filter_add_le_of_disjoint (block_disj c)

lemma card_lowerBlock (c : ℕ) (A : Multiset Factor) :
    (lowerBlock c A).card = intervalCount 1 (c - 1) A := by
  rw [intervalCount_eq_card_filter (le_refl 1)]
  unfold lowerBlock pairFactors
  rw [Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro f _
  have ha := f.ha
  omega

lemma card_midBlock {c : ℕ} (hc : 1 ≤ c) (A : Multiset Factor) :
    (midBlock c A).card = intervalCount c c A := by
  rw [intervalCount_eq_card_filter hc]
  unfold midBlock pairFactors
  rw [Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro f _
  have hb := f.hb
  omega

lemma card_upperBlock {c N : ℕ} {A : Multiset Factor}
    (hdeg : totalDegree A = N) :
    (upperBlock c A).card = intervalCount (c + 1) N A := by
  rw [intervalCount_eq_card_filter (by omega : 1 ≤ c + 1)]
  unfold upperBlock pairFactors
  rw [Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro f hf
  have haN : f.a ≤ N := by
    have := a_le_totalDegree hf
    omega
  omega

lemma midBlock_eq_replicate {c : ℕ} (hc : 1 ≤ c) (A : Multiset Factor) :
    midBlock c A
      = Multiset.replicate (midBlock c A).card ⟨c, c, hc, le_refl c⟩ := by
  apply Multiset.eq_replicate_card.mpr
  intro f hf
  have h := (mem_midBlock.mp hf).2
  exact factor_eq_of_a_b h.1 h.2

lemma topsOf_lowerBlock_lt {c : ℕ} {A : Multiset Factor} {x : ℕ}
    (hx : x ∈ topsOf (lowerBlock c A)) : x < c := by
  obtain ⟨f, hf, hfx⟩ :=
    mem_topsOf_of_all_pairs (all_pairs_lowerBlock c A) hx
  rw [← hfx]
  exact (mem_lowerBlock.mp hf).2

lemma bottomsOf_lowerBlock_lt {c : ℕ} {A : Multiset Factor} {x : ℕ}
    (hx : x ∈ bottomsOf (lowerBlock c A)) : x < c := by
  obtain ⟨f, hf, hfx⟩ :=
    mem_bottomsOf_of_all_pairs (all_pairs_lowerBlock c A) hx
  rw [← hfx]
  have h1 := (mem_lowerBlock.mp hf).2
  have h2 := f.hb
  omega

lemma topsOf_midBlock_eq {c : ℕ} {A : Multiset Factor} {x : ℕ}
    (hx : x ∈ topsOf (midBlock c A)) : x = c := by
  obtain ⟨f, hf, hfx⟩ :=
    mem_topsOf_of_all_pairs (all_pairs_midBlock c A) hx
  rw [← hfx]
  exact (mem_midBlock.mp hf).2.1

lemma bottomsOf_midBlock_eq {c : ℕ} {A : Multiset Factor} {x : ℕ}
    (hx : x ∈ bottomsOf (midBlock c A)) : x = c := by
  obtain ⟨f, hf, hfx⟩ :=
    mem_bottomsOf_of_all_pairs (all_pairs_midBlock c A) hx
  rw [← hfx]
  exact (mem_midBlock.mp hf).2.2

lemma topsOf_upperBlock_gt {c : ℕ} {A : Multiset Factor} {x : ℕ}
    (hx : x ∈ topsOf (upperBlock c A)) : c < x := by
  obtain ⟨f, hf, hfx⟩ :=
    mem_topsOf_of_all_pairs (all_pairs_upperBlock c A) hx
  rw [← hfx]
  have h1 := (mem_upperBlock.mp hf).2
  have h2 := f.hb
  omega

lemma bottomsOf_upperBlock_gt {c : ℕ} {A : Multiset Factor} {x : ℕ}
    (hx : x ∈ bottomsOf (upperBlock c A)) : c < x := by
  obtain ⟨f, hf, hfx⟩ :=
    mem_bottomsOf_of_all_pairs (all_pairs_upperBlock c A) hx
  rw [← hfx]
  exact (mem_upperBlock.mp hf).2

lemma topsOf_eq_blocks {c : ℕ} {A : Multiset Factor}
    (h : pairFactors A
      = lowerBlock c A + midBlock c A + upperBlock c A) :
    topsOf A = topsOf (lowerBlock c A) + topsOf (midBlock c A)
      + topsOf (upperBlock c A) := by
  rw [← topsOf_pairFactors, h, topsOf_add, topsOf_add]

lemma bottomsOf_eq_blocks {c : ℕ} {A : Multiset Factor}
    (h : pairFactors A
      = lowerBlock c A + midBlock c A + upperBlock c A) :
    bottomsOf A = bottomsOf (lowerBlock c A) + bottomsOf (midBlock c A)
      + bottomsOf (upperBlock c A) := by
  rw [← bottomsOf_pairFactors, h, bottomsOf_add, bottomsOf_add]

lemma totalDegree_pairFactors_eq_blocks {c : ℕ} {A : Multiset Factor}
    (h : pairFactors A
      = lowerBlock c A + midBlock c A + upperBlock c A) :
    totalDegree (pairFactors A) = totalDegree (lowerBlock c A)
      + totalDegree (midBlock c A) + totalDegree (upperBlock c A) := by
  rw [h, totalDegree_add, totalDegree_add]

/-! ## The mixed monomial `θ` -/

/-- Weight for the mixed monomial: `-k` for `k ≤ c`, `+k` for `k > c`. -/
def mixWeight (c k : ℕ) : ℤ := if k ≤ c then -(k : ℤ) else (k : ℤ)

/-- Preferred endpoint: top `+1` below `c`, bottom above `c`. -/
def mixChoice (c : ℕ) (f : Factor) : ℕ :=
  if c < f.b then f.b else f.a + 1

lemma mixChoice_of_a_lt {c : ℕ} {f : Factor} (h : f.a < c) :
    mixChoice c f = f.a + 1 := by
  unfold mixChoice
  rw [ite_eq_right (by have hb := f.hb; omega)]

lemma mixChoice_of_c_lt_b {c : ℕ} {f : Factor} (h : c < f.b) :
    mixChoice c f = f.b := by
  unfold mixChoice
  rw [ite_eq_left h]

lemma mixWeight_of_le {c k : ℕ} (h : k ≤ c) :
    mixWeight c k = -(k : ℤ) := by
  unfold mixWeight
  rw [ite_eq_left h]

lemma mixWeight_of_gt {c k : ℕ} (h : c < k) :
    mixWeight c k = (k : ℤ) := by
  unfold mixWeight
  rw [ite_eq_right (by omega)]

private lemma sum_map_neg_succ (s : Multiset ℕ) :
    ((s.map fun x : ℕ => -((x : ℤ) + 1)).sum)
      = -(s.sum : ℤ) - (s.card : ℤ) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    rw [ih]
    push_cast
    ring

private lemma map_mixChoice_lower (c : ℕ) (A : Multiset Factor) :
    (lowerBlock c A).map (mixChoice c)
      = (topsOf (lowerBlock c A)).map (· + 1) := by
  rw [topsOf_of_all_pairs (all_pairs_lowerBlock c A), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro f hf
  exact mixChoice_of_a_lt (mem_lowerBlock.mp hf).2

private lemma map_mixChoice_upper (c : ℕ) (A : Multiset Factor) :
    (upperBlock c A).map (mixChoice c) = bottomsOf (upperBlock c A) := by
  rw [bottomsOf_of_all_pairs (all_pairs_upperBlock c A)]
  apply Multiset.map_congr rfl
  intro f hf
  exact mixChoice_of_c_lt_b (mem_upperBlock.mp hf).2

private lemma map_mixWeight_sum (c : ℕ) (A : Multiset Factor) :
    (((lowerBlock c A + upperBlock c A).map
        fun f => mixWeight c (mixChoice c f)).sum)
      = -((topsOf (lowerBlock c A)).sum : ℤ)
        - ((lowerBlock c A).card : ℤ)
        + ((bottomsOf (upperBlock c A)).sum : ℤ) := by
  rw [Multiset.map_add, Multiset.sum_add]
  have hlower : ((lowerBlock c A).map
        fun f => mixWeight c (mixChoice c f)).sum
      = -((topsOf (lowerBlock c A)).sum : ℤ)
        - ((lowerBlock c A).card : ℤ) := by
    have h1 : (lowerBlock c A).map (fun f => mixWeight c (mixChoice c f))
        = (topsOf (lowerBlock c A)).map (fun x : ℕ => -((x : ℤ) + 1)) := by
      rw [topsOf_of_all_pairs (all_pairs_lowerBlock c A),
        Multiset.map_map]
      apply Multiset.map_congr rfl
      intro f hf
      have ha : f.a < c := (mem_lowerBlock.mp hf).2
      simp only [Function.comp_apply]
      rw [mixChoice_of_a_lt ha, mixWeight_of_le (by omega)]
      push_cast
      ring
    rw [h1, sum_map_neg_succ,
      card_topsOf_of_all_pairs (all_pairs_lowerBlock c A)]
  have hupper : ((upperBlock c A).map
        fun f => mixWeight c (mixChoice c f)).sum
      = ((bottomsOf (upperBlock c A)).sum : ℤ) := by
    have h1 : (upperBlock c A).map (fun f => mixWeight c (mixChoice c f))
        = (bottomsOf (upperBlock c A)).map (fun x : ℕ => (x : ℤ)) := by
      rw [bottomsOf_of_all_pairs (all_pairs_upperBlock c A),
        Multiset.map_map]
      apply Multiset.map_congr rfl
      intro f hf
      have hb : c < f.b := (mem_upperBlock.mp hf).2
      simp only [Function.comp_apply]
      rw [mixChoice_of_c_lt_b hb, mixWeight_of_gt hb]
    rw [h1]
    simp
  rw [hlower, hupper]

private lemma wt_mixed_exp (c : ℕ) (A : Multiset Factor) :
    Interval.wt (mixWeight c)
        (expOf ((topsOf (lowerBlock c A)).map (· + 1)
          + bottomsOf (upperBlock c A)))
      = -((topsOf (lowerBlock c A)).sum : ℤ)
        - ((lowerBlock c A).card : ℤ)
        + ((bottomsOf (upperBlock c A)).sum : ℤ) := by
  rw [wt_expOf_map, Multiset.map_add, Multiset.sum_add]
  have h1 : (((topsOf (lowerBlock c A)).map (· + 1)).map
        (mixWeight c)).sum
      = -((topsOf (lowerBlock c A)).sum : ℤ)
        - ((lowerBlock c A).card : ℤ) := by
    rw [Multiset.map_map]
    have h2 : (topsOf (lowerBlock c A)).map (mixWeight c ∘ (· + 1))
        = (topsOf (lowerBlock c A)).map (fun x : ℕ => -((x : ℤ) + 1)) := by
      apply Multiset.map_congr rfl
      intro x hx
      have hxc : x < c := topsOf_lowerBlock_lt hx
      simp only [Function.comp_apply]
      rw [mixWeight_of_le (by omega)]
      push_cast
      ring
    rw [h2, sum_map_neg_succ,
      card_topsOf_of_all_pairs (all_pairs_lowerBlock c A)]
  have h3 : ((bottomsOf (upperBlock c A)).map (mixWeight c)).sum
      = ((bottomsOf (upperBlock c A)).sum : ℤ) := by
    have h4 : (bottomsOf (upperBlock c A)).map (mixWeight c)
        = (bottomsOf (upperBlock c A)).map (fun x : ℕ => (x : ℤ)) := by
      apply Multiset.map_congr rfl
      intro x hx
      exact mixWeight_of_gt (bottomsOf_upperBlock_gt hx)
    rw [h4]
    simp
  rw [h1, h3]

/-- Coefficient of the mixed monomial `θ_Y` in `P_{lower X} P_{upper X}`,
given the endpoint sum inequalities between the blocks of `X` and `Y`
(Lemma 4.2, extremal-weight form). -/
lemma coeff_endpointPoly_mixed {c : ℕ} {X Y : Multiset Factor}
    (hcard : (lowerBlock c X).card = (lowerBlock c Y).card)
    (htops : (topsOf (lowerBlock c X)).sum
      ≤ (topsOf (lowerBlock c Y)).sum)
    (hbottoms : (bottomsOf (upperBlock c Y)).sum
      ≤ (bottomsOf (upperBlock c X)).sum) :
    (endpointPoly (lowerBlock c X + upperBlock c X)).coeff
        (expOf ((topsOf (lowerBlock c Y)).map (· + 1)
          + bottomsOf (upperBlock c Y)))
      = if (topsOf (lowerBlock c Y)).map (· + 1)
            + bottomsOf (upperBlock c Y)
          = (topsOf (lowerBlock c X)).map (· + 1)
            + bottomsOf (upperBlock c X)
        then (-1 : ℝ) ^ (lowerBlock c Y).card else 0 := by
  have hM : ∀ f ∈ lowerBlock c X + upperBlock c X, 1 ≤ f.b := by
    intro f hf
    rw [Multiset.mem_add] at hf
    rcases hf with hf | hf
    · exact all_pairs_lowerBlock c X f hf
    · exact all_pairs_upperBlock c X f hf
  have hch : ∀ f ∈ lowerBlock c X + upperBlock c X,
      mixChoice c f = f.b ∨ mixChoice c f = f.a + 1 := by
    intro f hf
    rw [Multiset.mem_add] at hf
    rcases hf with hf | hf
    · exact Or.inr (mixChoice_of_a_lt (mem_lowerBlock.mp hf).2)
    · exact Or.inl (mixChoice_of_c_lt_b (mem_upperBlock.mp hf).2)
  have hw : ∀ f ∈ lowerBlock c X + upperBlock c X,
      mixWeight c (mixChoice c f)
        < mixWeight c (if mixChoice c f = f.b then f.a + 1 else f.b) := by
    intro f hf
    rw [Multiset.mem_add] at hf
    rcases hf with hf | hf
    · have ha : f.a < c := (mem_lowerBlock.mp hf).2
      have hb := f.hb
      rw [mixChoice_of_a_lt ha, ite_eq_right (by omega : ¬ f.a + 1 = f.b),
        mixWeight_of_le (by omega), mixWeight_of_le (by omega)]
      push_cast
      omega
    · have hb : c < f.b := (mem_upperBlock.mp hf).2
      have hba := f.hb
      rw [mixChoice_of_c_lt_b hb, ite_eq_left rfl,
        mixWeight_of_gt hb, mixWeight_of_gt (by omega)]
      push_cast
      omega
  have he : Interval.wt (mixWeight c)
        (expOf ((topsOf (lowerBlock c Y)).map (· + 1)
          + bottomsOf (upperBlock c Y)))
      ≤ ((lowerBlock c X + upperBlock c X).map
          fun f => mixWeight c (mixChoice c f)).sum := by
    rw [wt_mixed_exp, map_mixWeight_sum, hcard]
    have h1 : ((topsOf (lowerBlock c X)).sum : ℤ)
        ≤ ((topsOf (lowerBlock c Y)).sum : ℤ) := by exact_mod_cast htops
    have h2 : ((bottomsOf (upperBlock c Y)).sum : ℤ)
        ≤ ((bottomsOf (upperBlock c X)).sum : ℤ) := by
      exact_mod_cast hbottoms
    linarith
  have hcoeff := coeff_endpointPoly_extremal hM hch hw he
  have hmap : (lowerBlock c X + upperBlock c X).map (mixChoice c)
      = (topsOf (lowerBlock c X)).map (· + 1)
        + bottomsOf (upperBlock c X) := by
    rw [Multiset.map_add, map_mixChoice_lower, map_mixChoice_upper]
  have hsign : ((lowerBlock c X + upperBlock c X).map
        fun f => if mixChoice c f = f.b then (1 : ℝ) else -1).prod
      = (-1 : ℝ) ^ (lowerBlock c Y).card := by
    rw [Multiset.map_add, Multiset.prod_add]
    have hlower : ((lowerBlock c X).map
          fun f => if mixChoice c f = f.b then (1 : ℝ) else -1)
        = (lowerBlock c X).map (fun _ => (-1 : ℝ)) := by
      apply Multiset.map_congr rfl
      intro f hf
      have ha : f.a < c := (mem_lowerBlock.mp hf).2
      have hb := f.hb
      rw [mixChoice_of_a_lt ha, ite_eq_right (by omega : ¬ f.a + 1 = f.b)]
    have hupper : ((upperBlock c X).map
          fun f => if mixChoice c f = f.b then (1 : ℝ) else -1)
        = (upperBlock c X).map (fun _ => (1 : ℝ)) := by
      apply Multiset.map_congr rfl
      intro f hf
      have hb : c < f.b := (mem_upperBlock.mp hf).2
      rw [mixChoice_of_c_lt_b hb, ite_eq_left rfl]
    rw [hlower, hupper]
    simp [hcard]
  rw [hcoeff, hmap, hsign]
  by_cases hcond : (topsOf (lowerBlock c Y)).map (· + 1)
        + bottomsOf (upperBlock c Y)
      = (topsOf (lowerBlock c X)).map (· + 1)
        + bottomsOf (upperBlock c X)
  · rw [ite_eq_left (by rw [hcond]), ite_eq_left hcond]
  · rw [ite_eq_right (fun hEq => hcond (expOf_injective hEq)), ite_eq_right hcond]

/-- Separating the mixed monomial equality at the threshold `c`. -/
lemma tops_bottoms_of_mixed_eq {c : ℕ} {X Y : Multiset Factor}
    (h : (topsOf (lowerBlock c Y)).map (· + 1)
          + bottomsOf (upperBlock c Y)
        = (topsOf (lowerBlock c X)).map (· + 1)
          + bottomsOf (upperBlock c X)) :
    topsOf (lowerBlock c Y) = topsOf (lowerBlock c X)
      ∧ bottomsOf (upperBlock c Y) = bottomsOf (upperBlock c X) := by
  have hfilter_le : ∀ Z : Multiset Factor,
      ((topsOf (lowerBlock c Z)).map (· + 1)
        + bottomsOf (upperBlock c Z)).filter (fun x => x ≤ c)
        = (topsOf (lowerBlock c Z)).map (· + 1) := by
    intro Z
    rw [Multiset.filter_add,
      Multiset.filter_eq_self.mpr (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        have := topsOf_lowerBlock_lt ht
        omega),
      Multiset.filter_eq_nil.mpr (fun x hx => by
        have := bottomsOf_upperBlock_gt hx
        omega)]
    simp
  have hfilter_gt : ∀ Z : Multiset Factor,
      ((topsOf (lowerBlock c Z)).map (· + 1)
        + bottomsOf (upperBlock c Z)).filter (fun x => c < x)
        = bottomsOf (upperBlock c Z) := by
    intro Z
    rw [Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        have := topsOf_lowerBlock_lt ht
        omega),
      Multiset.filter_eq_self.mpr (fun x hx =>
        bottomsOf_upperBlock_gt hx)]
    simp
  constructor
  · have h2 := congrArg (Multiset.filter (fun x => x ≤ c)) h
    rw [hfilter_le, hfilter_le] at h2
    exact Multiset.map_injective (fun x y hxy => by omega) h2
  · have h2 := congrArg (Multiset.filter (fun x => c < x)) h
    rwa [hfilter_gt, hfilter_gt] at h2

lemma singFactors_eq_singleton {c : ℕ} (hc : 1 ≤ c)
    {A : Multiset Factor} (h : singlesOf A = {c}) :
    singFactors A = {⟨c, 0, hc, Nat.zero_le c⟩} := by
  have hcard : (singFactors A).card = 1 := by
    show (A.filter fun f => f.b = 0).card = 1
    rw [← card_singlesOf, h]
    simp
  obtain ⟨f, hf⟩ := Multiset.card_eq_one.mp hcard
  have hfmem : f ∈ singFactors A := by
    rw [hf]
    exact Multiset.mem_singleton_self f
  have hfb : f.b = 0 := (mem_singFactors.mp hfmem).2
  have hfa : f.a = c := by
    have hmem : f.a ∈ singlesOf A := by
      unfold singlesOf
      exact Multiset.mem_map.mpr ⟨f, hfmem, rfl⟩
    rw [h] at hmem
    exact Multiset.mem_singleton.mp hmem
  rw [hf, factor_eq_of_a_b hfa hfb]

private lemma factor_pair_injective :
    Function.Injective (fun f : Factor => (f.a, f.b)) := by
  intro f g h
  cases f
  cases g
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

lemma pairFactors_eq_of_pairsOf_eq {X Y : Multiset Factor}
    (h : pairsOf X = pairsOf Y) : pairFactors X = pairFactors Y := by
  unfold pairsOf at h
  exact Multiset.map_injective factor_pair_injective h


/-! ## Bounds for block parts -/

private lemma card_tops_add_bottoms {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) :
    (topsOf D + bottomsOf D).card = 2 * D.card := by
  rw [Multiset.card_add, card_topsOf_of_all_pairs hD,
    card_bottomsOf_of_all_pairs hD]
  omega

private lemma sum_tops_add_bottoms {D : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) :
    (topsOf D + bottomsOf D).sum = totalDegree D := by
  rw [Multiset.sum_add, ← totalDegree_of_all_pairs hD]

private lemma lt_c_of_mem_lower_parts {c : ℕ} {Z : Multiset Factor}
    {x : ℕ} (hx : x ∈ topsOf (lowerBlock c Z)
      + bottomsOf (lowerBlock c Z)) : x < c := by
  rw [Multiset.mem_add] at hx
  rcases hx with hx | hx
  · exact topsOf_lowerBlock_lt hx
  · exact bottomsOf_lowerBlock_lt hx

private lemma le_c_of_mem_lower_mid_parts {c : ℕ} {Z : Multiset Factor}
    {x : ℕ} (hx : x ∈ topsOf (lowerBlock c Z)
      + bottomsOf (lowerBlock c Z) + topsOf (midBlock c Z)
      + bottomsOf (midBlock c Z)) : x ≤ c := by
  simp only [Multiset.mem_add] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · have := topsOf_lowerBlock_lt hx; omega
  · have := bottomsOf_lowerBlock_lt hx; omega
  · have := topsOf_midBlock_eq hx; omega
  · have := bottomsOf_midBlock_eq hx; omega

private lemma c_lt_of_mem_upper_parts {c : ℕ} {Z : Multiset Factor}
    {x : ℕ} (hx : x ∈ topsOf (upperBlock c Z)
      + bottomsOf (upperBlock c Z)) : c < x := by
  rw [Multiset.mem_add] at hx
  rcases hx with hx | hx
  · exact topsOf_upperBlock_gt hx
  · exact bottomsOf_upperBlock_gt hx

private lemma c_le_of_mem_mid_upper_parts {c : ℕ} {Z : Multiset Factor}
    {x : ℕ} (hx : x ∈ topsOf (midBlock c Z)
      + bottomsOf (midBlock c Z) + topsOf (upperBlock c Z)
      + bottomsOf (upperBlock c Z)) : c ≤ x := by
  simp only [Multiset.mem_add] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · have := topsOf_midBlock_eq hx; omega
  · have := bottomsOf_midBlock_eq hx; omega
  · have := topsOf_upperBlock_gt hx; omega
  · have := bottomsOf_upperBlock_gt hx; omega

/-! ## The main theorem (§5) -/

/-- **Anderson §5**: a nested multiset `A` of total degree `N ≥ 1`
spans an extreme ray, assuming the reduction to nested competitors
(`hreduction`, Lemma 2.2 of the manuscript). -/
theorem nested_whiteExtreme {N : ℕ} (_hN : 1 ≤ N) {A : Multiset Factor}
    (hA : Nested A) (hdegA : totalDegree A = N)
    (hreduction : ∀ (S : Finset (Multiset Factor)) (c : Multiset Factor → ℝ),
      (∀ B ∈ S, totalDegree B = N ∧ B ≠ A ∧ 0 < c B) →
      prodPoly A = ∑ B ∈ S, c B • prodPoly B →
      ∃ (S' : Finset (Multiset Factor)) (c' : Multiset Factor → ℝ),
        (∀ B ∈ S', totalDegree B = N ∧ B ≠ A ∧ 0 < c' B ∧ Nested B) ∧
        prodPoly A = ∑ B ∈ S', c' B • prodPoly B) :
    WhiteExtreme N A := by
  rintro ⟨S, c, hS, hdecomp⟩
  obtain ⟨S', c', hS', hdecomp'⟩ := hreduction S c hS hdecomp
  set m := (pairFactors A).card with hm
  have hS'ne : S'.Nonempty := by
    rcases S'.eq_empty_or_nonempty with h | h
    · exfalso
      apply prodPoly_ne_zero A
      rw [hdecomp', h]
      simp
    · exact h
  have hc' : ∀ B ∈ S', 0 < c' B := fun B hB => (hS' B hB).2.2.1
  have hcount : ∀ x y : ℕ, 1 ≤ x → ∀ B ∈ S',
      intervalCount x y A ≤ intervalCount x y B :=
    fun x y hx B hB =>
      (interval_degeneration_factor hx hS'ne hc' hdecomp').1 B hB
  have hdom : ∀ B ∈ S', ∀ k : ℕ,
      topSum k (partsMultiset A) ≤ topSum k (partsMultiset B) :=
    fun B hB k => topSum_parts_le_of_decomp hc' hdecomp' hB k
  -- Basic facts about each competitor: exactly `m` pairs, at most one
  -- singleton, and the parts-count bound from dominance.
  have hBbasic : ∀ B ∈ S', (pairFactors B).card = m
      ∧ (singlesOf B).card ≤ 1 ∧ totalDegree B = N ∧ B ≠ A ∧ Nested B
      ∧ 2 * (pairFactors B).card + (singlesOf B).card
        ≤ 2 * m + (singlesOf A).card := by
    intro B hB
    obtain ⟨hdegB, hneB, -, hnestB⟩ := hS' B hB
    have hpairs_ge : m ≤ (pairFactors B).card := by
      have h := hcount 1 N (le_refl 1) B hB
      rw [intervalCount_one_eq_card hdegA,
        intervalCount_one_eq_card hdegB, ← hm] at h
      exact h
    have hsingB : (singlesOf B).card ≤ 1 := card_singlesOf_le_one hnestB
    have hsingA : (singlesOf A).card ≤ 1 := card_singlesOf_le_one hA
    have hcardparts : (partsMultiset B).card
        ≤ (partsMultiset A).card := by
      by_contra hcon
      push Not at hcon
      have h1 := hdom B hB (partsMultiset A).card
      rw [topSum_card] at h1
      have h2 : topSum (partsMultiset A).card (partsMultiset B)
          < (partsMultiset B).sum := by
        apply topSum_lt_sum hcon
        intro p hp
        unfold partsMultiset at hp
        obtain ⟨f, -, hpf⟩ := Multiset.mem_bind.mp hp
        exact Factor.parts_pos hpf
      rw [partsMultiset_sum, hdegB] at h2
      rw [partsMultiset_sum, hdegA] at h1
      omega
    rw [card_partsMultiset, card_partsMultiset, ← hm] at hcardparts
    exact ⟨by omega, hsingB, hdegB, hneB, hnestB, hcardparts⟩
  -- The endpoint polynomial identity on `I = [1, N]`.
  obtain ⟨-, hId⟩ := interval_degeneration_factor (x := 1) (y := N)
    (le_refl 1) hS'ne hc' hdecomp'
  have hfilter : S'.filter
      (fun B => intervalCount 1 N B = intervalCount 1 N A) = S' := by
    apply Finset.filter_true_of_mem
    intro B hB
    rw [intervalCount_one_eq_card (hBbasic B hB).2.2.1,
      intervalCount_one_eq_card hdegA, (hBbasic B hB).1, hm]
  rw [hfilter, intervalPoly_one_eq hdegA] at hId
  have hId' : C (intervalConst 1 N A) * endpointPoly (pairFactors A)
      = ∑ B ∈ S', C (c' B * intervalConst 1 N B)
          * endpointPoly (pairFactors B) := by
    apply hId.trans
    apply Finset.sum_congr rfl
    intro B hB
    rw [intervalPoly_one_eq (hBbasic B hB).2.2.1]
  have hKA : 0 < intervalConst 1 N A := intervalConst_pos 1 N A
  by_cases hsingA0 : (singlesOf A).card = 0
  · -- §5.1: no singleton.
    have hsingA : singlesOf A = 0 := Multiset.card_eq_zero.mp hsingA0
    have hBend : ∀ B ∈ S',
        ((bottomsOf A).sum ≤ (bottomsOf B).sum
          ∧ ((bottomsOf A).sum = (bottomsOf B).sum
            → bottomsOf A = bottomsOf B))
        ∧ ((topsOf B).sum ≤ (topsOf A).sum
          ∧ ((topsOf B).sum = (topsOf A).sum → topsOf B = topsOf A))
        ∧ (singlesOf B).card = 0 := by
      intro B hB
      obtain ⟨hcardB, -, hdegB, -, -, hcardparts⟩ := hBbasic B hB
      have hsingB0 : (singlesOf B).card = 0 := by
        rw [hcardB, hsingA0] at hcardparts
        omega
      have hend := endpoint_inequalities_factor (w := 1) (u := N)
        (le_refl 1) (D := pairFactors A) (M := pairFactors B)
        (fun f hf => ⟨all_pairs_pairFactors A f hf, by
          have h := a_le_totalDegree (mem_pairFactors.mp hf).1
          omega⟩)
        (fun f hf => ⟨all_pairs_pairFactors B f hf, by
          have h := a_le_totalDegree (mem_pairFactors.mp hf).1
          omega⟩)
        (by rw [hcardB, hm])
        (fun x y hx _ _ => by
          rw [intervalCount_pairFactors hx, intervalCount_pairFactors hx]
          exact hcount x y hx B hB)
      rw [bottomsOf_pairFactors, bottomsOf_pairFactors,
        topsOf_pairFactors, topsOf_pairFactors] at hend
      exact ⟨hend.1, hend.2, hsingB0⟩
    -- Coefficient of `δ^{β(D)}`.
    have hcoeffL : (C (intervalConst 1 N A)
          * endpointPoly (pairFactors A)).coeff (expOf (bottomsOf A))
        = intervalConst 1 N A := by
      rw [coeff_C_mul,
        coeff_endpointPoly_bottom (all_pairs_pairFactors A)
          (le_of_eq (congrArg Multiset.sum
            (bottomsOf_pairFactors A).symm)),
        bottomsOf_pairFactors, ite_eq_left rfl, mul_one]
    have hcoeff : ∀ B ∈ S',
        (C (c' B * intervalConst 1 N B)
            * endpointPoly (pairFactors B)).coeff (expOf (bottomsOf A))
          = (c' B * intervalConst 1 N B)
            * (if bottomsOf A = bottomsOf B then 1 else 0) := by
      intro B hB
      rw [coeff_C_mul,
        coeff_endpointPoly_bottom (all_pairs_pairFactors B) (by
          rw [bottomsOf_pairFactors]
          exact (hBend B hB).1.1),
        bottomsOf_pairFactors]
    have hsumcoeff : ∑ B ∈ S', (c' B * intervalConst 1 N B)
          * (if bottomsOf A = bottomsOf B then (1 : ℝ) else 0)
        = intervalConst 1 N A := by
      have h := congrArg (fun p => p.coeff (expOf (bottomsOf A))) hId'
      rw [hcoeffL, coeff_sum] at h
      rw [h]
      exact Finset.sum_congr rfl fun B hB => (hcoeff B hB).symm
    obtain ⟨B, hB, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := S') (by rw [hsumcoeff]; exact ne_of_gt hKA)
    have hbottoms : bottomsOf A = bottomsOf B := by
      by_contra hcon
      rw [ite_eq_right hcon, mul_zero] at hterm
      exact hterm rfl
    obtain ⟨-, -, hdegB, hneB, hnestB, -⟩ := hBbasic B hB
    obtain ⟨-, hend_top, hsingB0⟩ := hBend B hB
    have htops_sum : (topsOf B).sum = (topsOf A).sum := by
      have h1 := totalDegree_eq_sums A
      have h2 := totalDegree_eq_sums B
      have hsA : (singlesOf A).sum = 0 := by rw [hsingA]; simp
      have hsB : (singlesOf B).sum = 0 := by
        rw [Multiset.card_eq_zero.mp hsingB0]; simp
      have hbot_sum : (bottomsOf B).sum = (bottomsOf A).sum := by
        rw [hbottoms]
      omega
    have htops : topsOf B = topsOf A := hend_top.2 htops_sum
    have hpairs : pairsOf A = pairsOf B :=
      pairsOf_eq_of_topsOf_bottomsOf_eq hA hnestB htops.symm hbottoms
    have hpairFactors : pairFactors A = pairFactors B :=
      pairFactors_eq_of_pairsOf_eq hpairs
    have hsingFactorsA : singFactors A = 0 := by
      apply Multiset.card_eq_zero.mp
      show (A.filter fun f => f.b = 0).card = 0
      rw [← card_singlesOf, hsingA0]
    have hsingFactorsB : singFactors B = 0 := by
      apply Multiset.card_eq_zero.mp
      show (B.filter fun f => f.b = 0).card = 0
      rw [← card_singlesOf, hsingB0]
    apply hneB
    calc B = pairFactors B + singFactors B :=
          (pairFactors_add_singFactors B).symm
      _ = pairFactors A + singFactors A := by
          rw [← hpairFactors, hsingFactorsB, hsingFactorsA]
      _ = A := pairFactors_add_singFactors A
  · -- §5.2: a singleton `(c)`.
    have hsingA1 : (singlesOf A).card = 1 := by
      have h := card_singlesOf_le_one hA
      omega
    obtain ⟨c, hc_sing⟩ := Multiset.card_eq_one.mp hsingA1
    have hc_pos : 1 ≤ c := by
      have hmem : c ∈ singlesOf A := by
        rw [hc_sing]
        exact Multiset.mem_singleton_self c
      exact singlesOf_pos A c hmem
    have hsingFactorsA : singFactors A
        = {⟨c, 0, hc_pos, Nat.zero_le c⟩} :=
      singFactors_eq_singleton hc_pos hc_sing
    have hsA : (⟨c, 0, hc_pos, Nat.zero_le c⟩ : Factor) ∈ A := by
      have hmem : (⟨c, 0, hc_pos, Nat.zero_le c⟩ : Factor)
          ∈ singFactors A := by
        rw [hsingFactorsA]
        exact Multiset.mem_singleton_self _
      exact (mem_singFactors.mp hmem).1
    have hAblocks : pairFactors A
        = lowerBlock c A + midBlock c A + upperBlock c A :=
      pairFactors_eq_blocks_of_nested hA hsA rfl rfl
    -- Block decomposition of each competitor, from interval counts.
    have hBblocks : ∀ B ∈ S',
        pairFactors B = lowerBlock c B + midBlock c B + upperBlock c B
        ∧ (lowerBlock c B).card = (lowerBlock c A).card
        ∧ (midBlock c B).card = (midBlock c A).card
        ∧ (upperBlock c B).card = (upperBlock c A).card
        ∧ midBlock c B = midBlock c A := by
      intro B hB
      obtain ⟨hcardB, -, hdegB, -, -, -⟩ := hBbasic B hB
      have hlower_ge : (lowerBlock c A).card
          ≤ (lowerBlock c B).card := by
        rw [card_lowerBlock, card_lowerBlock]
        exact hcount 1 (c - 1) (le_refl 1) B hB
      have hmid_ge : (midBlock c A).card ≤ (midBlock c B).card := by
        rw [card_midBlock hc_pos, card_midBlock hc_pos]
        exact hcount c c hc_pos B hB
      have hupper_ge : (upperBlock c A).card
          ≤ (upperBlock c B).card := by
        rw [card_upperBlock hdegA, card_upperBlock hdegB]
        exact hcount (c + 1) N (by omega) B hB
      have hcardA : (lowerBlock c A).card + (midBlock c A).card
          + (upperBlock c A).card = m := by
        have h := congrArg Multiset.card hAblocks
        rw [Multiset.card_add, Multiset.card_add, ← hm] at h
        omega
      have hle := blocks_le_pairFactors c B
      have hcardle : (lowerBlock c B).card + (midBlock c B).card
          + (upperBlock c B).card ≤ m := by
        have h := Multiset.card_le_card hle
        rw [Multiset.card_add, Multiset.card_add, hcardB] at h
        exact h
      have hcards : (lowerBlock c B).card = (lowerBlock c A).card
          ∧ (midBlock c B).card = (midBlock c A).card
          ∧ (upperBlock c B).card = (upperBlock c A).card := by
        omega
      have hdecompB : pairFactors B
          = lowerBlock c B + midBlock c B + upperBlock c B := by
        apply (Multiset.eq_of_le_of_card_le hle ?_).symm
        rw [Multiset.card_add, Multiset.card_add, hcardB]
        omega
      have hmid_eq : midBlock c B = midBlock c A := by
        rw [midBlock_eq_replicate hc_pos B,
          midBlock_eq_replicate hc_pos A, hcards.2.1]
      exact ⟨hdecompB, hcards.1, hcards.2.1, hcards.2.2, hmid_eq⟩
    -- Endpoint inequalities in the lower and upper blocks.
    have hBend : ∀ B ∈ S',
        (((bottomsOf (lowerBlock c A)).sum
            ≤ (bottomsOf (lowerBlock c B)).sum
          ∧ ((bottomsOf (lowerBlock c A)).sum
              = (bottomsOf (lowerBlock c B)).sum
            → bottomsOf (lowerBlock c A)
              = bottomsOf (lowerBlock c B)))
        ∧ ((topsOf (lowerBlock c B)).sum
            ≤ (topsOf (lowerBlock c A)).sum
          ∧ ((topsOf (lowerBlock c B)).sum
              = (topsOf (lowerBlock c A)).sum
            → topsOf (lowerBlock c B) = topsOf (lowerBlock c A))))
        ∧ (((bottomsOf (upperBlock c A)).sum
            ≤ (bottomsOf (upperBlock c B)).sum
          ∧ ((bottomsOf (upperBlock c A)).sum
              = (bottomsOf (upperBlock c B)).sum
            → bottomsOf (upperBlock c A)
              = bottomsOf (upperBlock c B)))
        ∧ ((topsOf (upperBlock c B)).sum
            ≤ (topsOf (upperBlock c A)).sum
          ∧ ((topsOf (upperBlock c B)).sum
              = (topsOf (upperBlock c A)).sum
            → topsOf (upperBlock c B)
              = topsOf (upperBlock c A)))) := by
      intro B hB
      obtain ⟨hdecompB, hcard_lower, -, hcard_upper, -⟩ := hBblocks B hB
      have hcount_lower : ∀ x y : ℕ, 1 ≤ x → y ≤ c - 1 →
          intervalCount x y (lowerBlock c A) = intervalCount x y A
          ∧ intervalCount x y (lowerBlock c B)
            = intervalCount x y B := by
        intro x y hx hy
        constructor
        · have hAeq : A = lowerBlock c A
              + (midBlock c A + upperBlock c A + singFactors A) := by
            conv_lhs => rw [← pairFactors_add_singFactors A, hAblocks]
            ac_rfl
          conv_rhs => rw [hAeq]
          apply Eq.symm
          apply intervalCount_add_eq hx
          intro f hf hcon
          simp only [Multiset.mem_add] at hf
          rcases hf with (hf | hf) | hf
          · have h := (mem_midBlock.mp hf).2.1
            omega
          · have h1 := (mem_upperBlock.mp hf).2
            have h2 := f.hb
            omega
          · have h := (mem_singFactors.mp hf).2
            omega
        · have hBeq : B = lowerBlock c B
              + (midBlock c B + upperBlock c B + singFactors B) := by
            conv_lhs => rw [← pairFactors_add_singFactors B, hdecompB]
            ac_rfl
          conv_rhs => rw [hBeq]
          apply Eq.symm
          apply intervalCount_add_eq hx
          intro f hf hcon
          simp only [Multiset.mem_add] at hf
          rcases hf with (hf | hf) | hf
          · have h := (mem_midBlock.mp hf).2.1
            omega
          · have h1 := (mem_upperBlock.mp hf).2
            have h2 := f.hb
            omega
          · have h := (mem_singFactors.mp hf).2
            omega
      have hcount_upper : ∀ x y : ℕ, c + 1 ≤ x →
          intervalCount x y (upperBlock c A) = intervalCount x y A
          ∧ intervalCount x y (upperBlock c B)
            = intervalCount x y B := by
        intro x y hx
        constructor
        · have hAeq : A = upperBlock c A
              + (lowerBlock c A + midBlock c A + singFactors A) := by
            conv_lhs => rw [← pairFactors_add_singFactors A, hAblocks]
            ac_rfl
          conv_rhs => rw [hAeq]
          apply Eq.symm
          apply intervalCount_add_eq (by omega)
          intro f hf hcon
          simp only [Multiset.mem_add] at hf
          rcases hf with (hf | hf) | hf
          · have h1 := (mem_lowerBlock.mp hf).2
            have h2 := f.hb
            omega
          · have h := (mem_midBlock.mp hf).2.2
            omega
          · have h := (mem_singFactors.mp hf).2
            omega
        · have hBeq : B = upperBlock c B
              + (lowerBlock c B + midBlock c B + singFactors B) := by
            conv_lhs => rw [← pairFactors_add_singFactors B, hdecompB]
            ac_rfl
          conv_rhs => rw [hBeq]
          apply Eq.symm
          apply intervalCount_add_eq (by omega)
          intro f hf hcon
          simp only [Multiset.mem_add] at hf
          rcases hf with (hf | hf) | hf
          · have h1 := (mem_lowerBlock.mp hf).2
            have h2 := f.hb
            omega
          · have h := (mem_midBlock.mp hf).2.2
            omega
          · have h := (mem_singFactors.mp hf).2
            omega
      constructor
      · exact endpoint_inequalities_factor (w := 1) (u := c - 1)
          (le_refl 1)
          (fun f hf => ⟨all_pairs_lowerBlock c A f hf, by
            have h := (mem_lowerBlock.mp hf).2
            omega⟩)
          (fun f hf => ⟨all_pairs_lowerBlock c B f hf, by
            have h := (mem_lowerBlock.mp hf).2
            omega⟩)
          hcard_lower
          (fun x y hx _ hy => by
            rw [(hcount_lower x y hx hy).1,
              (hcount_lower x y hx hy).2]
            exact hcount x y hx B hB)
      · obtain ⟨-, -, hdegB, -, -, -⟩ := hBbasic B hB
        exact endpoint_inequalities_factor (w := c + 1) (u := N)
          (by omega)
          (fun f hf => ⟨by
              have h := (mem_upperBlock.mp hf).2
              omega, by
              have h := a_le_totalDegree
                (mem_pairFactors.mp (mem_upperBlock.mp hf).1).1
              omega⟩)
          (fun f hf => ⟨by
              have h := (mem_upperBlock.mp hf).2
              omega, by
              have h := a_le_totalDegree
                (mem_pairFactors.mp (mem_upperBlock.mp hf).1).1
              omega⟩)
          hcard_upper
          (fun x y hx _ _ => by
            rw [(hcount_upper x y hx).1, (hcount_upper x y hx).2]
            exact hcount x y (by omega) B hB)
    -- Cancel `P_{D₀}` from the endpoint identity.
    have hId2 : C (intervalConst 1 N A)
          * (endpointPoly (lowerBlock c A)
            * endpointPoly (upperBlock c A))
        = ∑ B ∈ S', C (c' B * intervalConst 1 N B)
            * (endpointPoly (lowerBlock c B)
              * endpointPoly (upperBlock c B)) := by
      apply mul_left_cancel₀ (endpointPoly_ne_zero (midBlock c A))
      calc endpointPoly (midBlock c A)
            * (C (intervalConst 1 N A)
              * (endpointPoly (lowerBlock c A)
                * endpointPoly (upperBlock c A)))
          = C (intervalConst 1 N A)
              * endpointPoly (pairFactors A) := by
            rw [hAblocks, endpointPoly_add, endpointPoly_add]
            ring
        _ = ∑ B ∈ S', C (c' B * intervalConst 1 N B)
              * endpointPoly (pairFactors B) := hId'
        _ = endpointPoly (midBlock c A)
              * ∑ B ∈ S', C (c' B * intervalConst 1 N B)
                * (endpointPoly (lowerBlock c B)
                  * endpointPoly (upperBlock c B)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro B hB
            obtain ⟨hdecompB, -, -, -, hmid_eq⟩ := hBblocks B hB
            rw [hdecompB, hmid_eq, endpointPoly_add, endpointPoly_add]
            ring
    -- Coefficient of the mixed monomial `θ`.
    set θ : Multiset ℕ := (topsOf (lowerBlock c A)).map (· + 1)
      + bottomsOf (upperBlock c A) with hθ
    have hcoeffL : (C (intervalConst 1 N A)
          * (endpointPoly (lowerBlock c A)
            * endpointPoly (upperBlock c A))).coeff (expOf θ)
        = intervalConst 1 N A * (-1 : ℝ) ^ (lowerBlock c A).card := by
      rw [coeff_C_mul, ← endpointPoly_add]
      have h := coeff_endpointPoly_mixed (c := c) (X := A) (Y := A) rfl le_rfl le_rfl
      rw [← hθ] at h
      rw [h, ite_eq_left rfl]
    have hcoeffB : ∀ B ∈ S',
        (C (c' B * intervalConst 1 N B)
            * (endpointPoly (lowerBlock c B)
              * endpointPoly (upperBlock c B))).coeff (expOf θ)
          = (c' B * intervalConst 1 N B)
            * (if θ = (topsOf (lowerBlock c B)).map (· + 1)
                  + bottomsOf (upperBlock c B)
                then (-1 : ℝ) ^ (lowerBlock c A).card else 0) := by
      intro B hB
      obtain ⟨-, hcard_lower, -, -, -⟩ := hBblocks B hB
      obtain ⟨hlow_end, hup_end⟩ := hBend B hB
      rw [coeff_C_mul, ← endpointPoly_add]
      have h := coeff_endpointPoly_mixed (c := c) (X := B) (Y := A)
        hcard_lower hlow_end.2.1 hup_end.1.1
      rw [← hθ] at h
      rw [h]
    obtain ⟨B, hB, hterm⟩ : ∃ B ∈ S',
        θ = (topsOf (lowerBlock c B)).map (· + 1)
          + bottomsOf (upperBlock c B) := by
      by_contra hcon
      push Not at hcon
      have h := congrArg (fun p => p.coeff (expOf θ)) hId2
      rw [hcoeffL, coeff_sum] at h
      have hzero : ∑ B ∈ S', (C (c' B * intervalConst 1 N B)
            * (endpointPoly (lowerBlock c B)
              * endpointPoly (upperBlock c B))).coeff (expOf θ) = 0 := by
        apply Finset.sum_eq_zero
        intro B hB
        rw [hcoeffB B hB, ite_eq_right (hcon B hB), mul_zero]
      rw [hzero] at h
      have hne : intervalConst 1 N A
          * (-1 : ℝ) ^ (lowerBlock c A).card ≠ 0 :=
        mul_ne_zero (ne_of_gt hKA) (pow_ne_zero _ (by norm_num))
      exact hne h
    -- Fix this `B`; show `B = A`.
    obtain ⟨-, hsingBcard, hdegB, hneB, hnestB, -⟩ := hBbasic B hB
    obtain ⟨hdecompB, -, -, hcard_upper, hmid_eq⟩ := hBblocks B hB
    obtain ⟨hlow_end, hup_end⟩ := hBend B hB
    obtain ⟨htops_lower, hbottoms_upper⟩ :=
      tops_bottoms_of_mixed_eq hterm
    set p : ℕ := (bottomsOf (lowerBlock c B)).sum
      - (bottomsOf (lowerBlock c A)).sum with hp_def
    set q : ℕ := (topsOf (upperBlock c A)).sum
      - (topsOf (upperBlock c B)).sum with hq_def
    have hp_eq : (bottomsOf (lowerBlock c B)).sum
        = (bottomsOf (lowerBlock c A)).sum + p := by
      have h := hlow_end.1.1
      omega
    have hq_eq : (topsOf (upperBlock c A)).sum
        = (topsOf (upperBlock c B)).sum + q := by
      have h := hup_end.2.1
      omega
    have hwt_lower : totalDegree (lowerBlock c B)
        = totalDegree (lowerBlock c A) + p := by
      rw [totalDegree_of_all_pairs (all_pairs_lowerBlock c B),
        totalDegree_of_all_pairs (all_pairs_lowerBlock c A),
        ← htops_lower, hp_eq]
      omega
    have hwt_upper : totalDegree (upperBlock c A)
        = totalDegree (upperBlock c B) + q := by
      rw [totalDegree_of_all_pairs (all_pairs_upperBlock c A),
        totalDegree_of_all_pairs (all_pairs_upperBlock c B),
        hbottoms_upper, hq_eq]
      omega
    have hwt_mid : totalDegree (midBlock c B)
        = totalDegree (midBlock c A) := by rw [hmid_eq]
    have hc'_eq : (singlesOf B).sum + p = c + q := by
      have hA_tot : totalDegree A = totalDegree (lowerBlock c A)
          + totalDegree (midBlock c A) + totalDegree (upperBlock c A)
          + c := by
        rw [totalDegree_eq_pair_add_singles,
          totalDegree_pairFactors_eq_blocks hAblocks, hc_sing]
        simp
      have hB_tot : totalDegree B = totalDegree (lowerBlock c B)
          + totalDegree (midBlock c B) + totalDegree (upperBlock c B)
          + (singlesOf B).sum := by
        rw [totalDegree_eq_pair_add_singles,
          totalDegree_pairFactors_eq_blocks hdecompB]
      omega
    -- Parts decompositions for the dominance comparisons.
    have hpartsA : partsMultiset A
        = (topsOf (upperBlock c A) + bottomsOf (upperBlock c A))
          + (topsOf (lowerBlock c A) + bottomsOf (lowerBlock c A)
            + topsOf (midBlock c A) + bottomsOf (midBlock c A)
            + {c}) := by
      rw [partsMultiset_eq, topsOf_eq_blocks hAblocks,
        bottomsOf_eq_blocks hAblocks, hc_sing]
      ac_rfl
    have hpartsB : partsMultiset B
        = (topsOf (upperBlock c B) + bottomsOf (upperBlock c B))
          + (topsOf (lowerBlock c B) + bottomsOf (lowerBlock c B)
            + topsOf (midBlock c B) + bottomsOf (midBlock c B)
            + singlesOf B) := by
      rw [partsMultiset_eq, topsOf_eq_blocks hdecompB,
        bottomsOf_eq_blocks hdecompB]
      ac_rfl
    have htopA : topSum (2 * (upperBlock c A).card) (partsMultiset A)
        = totalDegree (upperBlock c A) := by
      rw [hpartsA]
      have h := topSum_eq_sum_of_split (Q := topsOf (upperBlock c A)
          + bottomsOf (upperBlock c A))
        (R := topsOf (lowerBlock c A) + bottomsOf (lowerBlock c A)
          + topsOf (midBlock c A) + bottomsOf (midBlock c A) + {c})
        c
        (fun x hx => by
          have h := c_lt_of_mem_upper_parts hx
          omega)
        (fun x hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx | hx
          · exact le_c_of_mem_lower_mid_parts hx
          · rw [Multiset.mem_singleton] at hx
            omega)
      rw [card_tops_add_bottoms (all_pairs_upperBlock c A),
        sum_tops_add_bottoms (all_pairs_upperBlock c A)] at h
      exact h
    -- The singleton of `B` is at most `c`.
    have hc'_le : (singlesOf B).sum ≤ c := by
      by_contra hcon
      push Not at hcon
      have hsingB_eq : singlesOf B = {(singlesOf B).sum} := by
        have hcard1 : (singlesOf B).card = 1 := by
          rcases Nat.lt_or_ge (singlesOf B).card 1 with h | h
          · have h0 : (singlesOf B).card = 0 := by omega
            rw [Multiset.card_eq_zero.mp h0] at hcon
            simp at hcon
          · omega
        obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard1
        rw [hx]
        simp
      have hpartsB' : partsMultiset B
          = (topsOf (upperBlock c B) + bottomsOf (upperBlock c B)
              + {(singlesOf B).sum})
            + (topsOf (lowerBlock c B) + bottomsOf (lowerBlock c B)
              + topsOf (midBlock c B) + bottomsOf (midBlock c B)) := by
        rw [hpartsB, hsingB_eq]
        ac_rfl
      have hQcard : (topsOf (upperBlock c B)
            + bottomsOf (upperBlock c B) + {(singlesOf B).sum}).card
          = 2 * (upperBlock c A).card + 1 := by
        rw [Multiset.card_add,
          card_tops_add_bottoms (all_pairs_upperBlock c B), hcard_upper]
        simp
      have htopB_le : topSum (2 * (upperBlock c A).card)
            (partsMultiset B) + (c + 1)
          ≤ totalDegree (upperBlock c B) + (singlesOf B).sum := by
        rw [hpartsB']
        have h := topSum_add_le_of_card_succ
          (Q := topsOf (upperBlock c B) + bottomsOf (upperBlock c B)
            + {(singlesOf B).sum})
          (R := topsOf (lowerBlock c B) + bottomsOf (lowerBlock c B)
            + topsOf (midBlock c B) + bottomsOf (midBlock c B))
          (k := 2 * (upperBlock c A).card) (t := c) hQcard
          (fun x hx => by
            rw [Multiset.mem_add] at hx
            rcases hx with hx | hx
            · exact c_lt_of_mem_upper_parts hx
            · rw [Multiset.mem_singleton] at hx
              omega)
          (fun x hx => le_c_of_mem_lower_mid_parts hx)
        have hsumQ : (topsOf (upperBlock c B)
              + bottomsOf (upperBlock c B)
              + {(singlesOf B).sum}).sum
            = totalDegree (upperBlock c B) + (singlesOf B).sum := by
          rw [Multiset.sum_add,
            sum_tops_add_bottoms (all_pairs_upperBlock c B)]
          simp
        omega
      have hdom_r := hdom B hB (2 * (upperBlock c A).card)
      rw [htopA] at hdom_r
      omega
    -- Hence `q = 0`.
    have hq0 : q = 0 := by
      have htopB : topSum (2 * (upperBlock c A).card) (partsMultiset B)
          = totalDegree (upperBlock c B) := by
        rw [hpartsB]
        have h := topSum_eq_sum_of_split
          (Q := topsOf (upperBlock c B) + bottomsOf (upperBlock c B))
          (R := topsOf (lowerBlock c B) + bottomsOf (lowerBlock c B)
            + topsOf (midBlock c B) + bottomsOf (midBlock c B)
            + singlesOf B)
          c
          (fun x hx => by
            have h := c_lt_of_mem_upper_parts hx
            omega)
          (fun x hx => by
            rw [Multiset.mem_add] at hx
            rcases hx with hx | hx
            · exact le_c_of_mem_lower_mid_parts hx
            · have h := Multiset.single_le_sum
                (fun x _ => Nat.zero_le x) x hx
              omega)
        rw [card_tops_add_bottoms (all_pairs_upperBlock c B),
          hcard_upper,
          sum_tops_add_bottoms (all_pairs_upperBlock c B)] at h
        exact h
      have hdom_r := hdom B hB (2 * (upperBlock c A).card)
      rw [htopA, htopB] at hdom_r
      omega
    -- And `p = 0`, via the `2m₀ + 2m₊ + 1` largest parts.
    have hp0 : p = 0 := by
      by_contra hpne
      have hp_pos : 0 < p := Nat.pos_of_ne_zero hpne
      set k : ℕ := 2 * (midBlock c A).card
        + 2 * (upperBlock c A).card + 1 with hk_def
      have hpartsA2 : partsMultiset A
          = (topsOf (midBlock c A) + bottomsOf (midBlock c A)
              + topsOf (upperBlock c A) + bottomsOf (upperBlock c A)
              + {c})
            + (topsOf (lowerBlock c A)
              + bottomsOf (lowerBlock c A)) := by
        rw [partsMultiset_eq, topsOf_eq_blocks hAblocks,
          bottomsOf_eq_blocks hAblocks, hc_sing]
        ac_rfl
      have hpartsB2 : partsMultiset B
          = (topsOf (midBlock c B) + bottomsOf (midBlock c B)
              + topsOf (upperBlock c B) + bottomsOf (upperBlock c B))
            + (topsOf (lowerBlock c B) + bottomsOf (lowerBlock c B)
              + singlesOf B) := by
        rw [partsMultiset_eq, topsOf_eq_blocks hdecompB,
          bottomsOf_eq_blocks hdecompB]
        ac_rfl
      have htopA2 : topSum k (partsMultiset A)
          = totalDegree (midBlock c A) + totalDegree (upperBlock c A)
            + c := by
        rw [hpartsA2]
        have h := topSum_eq_sum_of_split
          (Q := topsOf (midBlock c A) + bottomsOf (midBlock c A)
            + topsOf (upperBlock c A) + bottomsOf (upperBlock c A)
            + {c})
          (R := topsOf (lowerBlock c A) + bottomsOf (lowerBlock c A))
          (c - 1)
          (fun x hx => by
            rw [Multiset.mem_add] at hx
            rcases hx with hx | hx
            · have h := c_le_of_mem_mid_upper_parts hx
              omega
            · rw [Multiset.mem_singleton] at hx
              omega)
          (fun x hx => by
            have h := lt_c_of_mem_lower_parts hx
            omega)
        have hcardQ : (topsOf (midBlock c A)
              + bottomsOf (midBlock c A) + topsOf (upperBlock c A)
              + bottomsOf (upperBlock c A) + {c}).card = k := by
          rw [hk_def, Multiset.card_add, Multiset.card_add,
            Multiset.card_add, Multiset.card_add,
            card_topsOf_of_all_pairs (all_pairs_midBlock c A),
            card_bottomsOf_of_all_pairs (all_pairs_midBlock c A),
            card_topsOf_of_all_pairs (all_pairs_upperBlock c A),
            card_bottomsOf_of_all_pairs (all_pairs_upperBlock c A)]
          simp
          omega
        have hsumQ : (topsOf (midBlock c A)
              + bottomsOf (midBlock c A) + topsOf (upperBlock c A)
              + bottomsOf (upperBlock c A) + {c}).sum
            = totalDegree (midBlock c A)
              + totalDegree (upperBlock c A) + c := by
          have h1 := totalDegree_of_all_pairs (all_pairs_midBlock c A)
          have h2 := totalDegree_of_all_pairs (all_pairs_upperBlock c A)
          rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_add,
            Multiset.sum_add]
          simp
          omega
        rw [hcardQ, hsumQ] at h
        exact h
      have htopB2_le : topSum k (partsMultiset B)
          ≤ totalDegree (midBlock c B) + totalDegree (upperBlock c B)
            + (c - 1) := by
        rw [hpartsB2]
        have h := topSum_succ_le_of_split
          (Q := topsOf (midBlock c B) + bottomsOf (midBlock c B)
            + topsOf (upperBlock c B) + bottomsOf (upperBlock c B))
          (R := topsOf (lowerBlock c B) + bottomsOf (lowerBlock c B)
            + singlesOf B)
          (c - 1)
          (fun x hx => by
            have h := c_le_of_mem_mid_upper_parts hx
            omega)
          (fun x hx => by
            rw [Multiset.mem_add] at hx
            rcases hx with hx | hx
            · have h := lt_c_of_mem_lower_parts hx
              omega
            · have h := Multiset.single_le_sum
                (fun x _ => Nat.zero_le x) x hx
              omega)
        have hcardQ : (topsOf (midBlock c B)
              + bottomsOf (midBlock c B) + topsOf (upperBlock c B)
              + bottomsOf (upperBlock c B)).card + 1 = k := by
          obtain ⟨-, -, hcard_mid, -, -⟩ := hBblocks B hB
          rw [hk_def, Multiset.card_add, Multiset.card_add,
            Multiset.card_add,
            card_topsOf_of_all_pairs (all_pairs_midBlock c B),
            card_bottomsOf_of_all_pairs (all_pairs_midBlock c B),
            card_topsOf_of_all_pairs (all_pairs_upperBlock c B),
            card_bottomsOf_of_all_pairs (all_pairs_upperBlock c B),
            hcard_mid, hcard_upper]
          omega
        have hsumQ : (topsOf (midBlock c B)
              + bottomsOf (midBlock c B) + topsOf (upperBlock c B)
              + bottomsOf (upperBlock c B)).sum
            = totalDegree (midBlock c B)
              + totalDegree (upperBlock c B) := by
          have h1 := totalDegree_of_all_pairs (all_pairs_midBlock c B)
          have h2 := totalDegree_of_all_pairs (all_pairs_upperBlock c B)
          rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_add]
          omega
        rw [hcardQ, hsumQ] at h
        exact h
      have hdom_k := hdom B hB k
      rw [htopA2] at hdom_k
      omega
    -- All endpoint equalities hold; reconstruct per block.
    have hc'_eq_c : (singlesOf B).sum = c := by omega
    have hbottoms_lower : bottomsOf (lowerBlock c A)
        = bottomsOf (lowerBlock c B) :=
      hlow_end.1.2 (by omega)
    have htops_upper : topsOf (upperBlock c B)
        = topsOf (upperBlock c A) :=
      hup_end.2.2 (by omega)
    have hlower_eq : lowerBlock c A = lowerBlock c B :=
      nested_eq_of_topsOf_bottomsOf_eq
        (nested_subset (lowerBlock_le c A) hA)
        (nested_subset (lowerBlock_le c B) hnestB)
        (all_pairs_lowerBlock c A) (all_pairs_lowerBlock c B)
        htops_lower hbottoms_lower
    have hupper_eq : upperBlock c A = upperBlock c B :=
      nested_eq_of_topsOf_bottomsOf_eq
        (nested_subset (upperBlock_le c A) hA)
        (nested_subset (upperBlock_le c B) hnestB)
        (all_pairs_upperBlock c A) (all_pairs_upperBlock c B)
        htops_upper.symm hbottoms_upper
    have hpairFactors : pairFactors A = pairFactors B := by
      rw [hAblocks, hdecompB, hlower_eq, hupper_eq, hmid_eq]
    have hsinglesB : singlesOf B = {c} := by
      have hcard1 : (singlesOf B).card = 1 := by
        rcases Nat.lt_or_ge (singlesOf B).card 1 with h | h
        · have h0 : (singlesOf B).card = 0 := by omega
          rw [Multiset.card_eq_zero.mp h0] at hc'_eq_c
          simp at hc'_eq_c
          omega
        · omega
      obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard1
      rw [hx] at hc'_eq_c ⊢
      simp at hc'_eq_c
      rw [hc'_eq_c]
    have hsingFactorsB : singFactors B
        = {⟨c, 0, hc_pos, Nat.zero_le c⟩} :=
      singFactors_eq_singleton hc_pos hsinglesB
    apply hneB
    calc B = pairFactors B + singFactors B :=
          (pairFactors_add_singFactors B).symm
      _ = pairFactors A + singFactors A := by
          rw [← hpairFactors, hsingFactorsB, hsingFactorsA]
      _ = A := pairFactors_add_singFactors A

end SchurCone
