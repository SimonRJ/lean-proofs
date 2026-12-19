module

public import SchurCone.Dominance

@[expose] public section

/-!
# OPAC-009: necessity (non-nested ⇒ replacement decomposition)

White's four identities, adapted to the `Factor` structure encoding of
`SchurCone.Basic`: if `B` is not nested, two interlacing factors can be
replaced in two ways, giving `s_B = s_{B'} + s_{B''}` where `B'` has the
same parts multiset as `B` and `B''` has strictly larger sum of squares of
parts.  Also the positive evaluation functional `L : h_k ↦ 1/k!`.
-/

namespace SchurCone

open MvPolynomial

namespace Factor

/-- A pair factor `(a, b)` with `1 ≤ b ≤ a`. -/
def pair (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) : Factor :=
  ⟨a, b, by omega, hba⟩

/-- A singleton factor `(c)` with `1 ≤ c`. -/
def singleton (c : ℕ) (hc : 1 ≤ c) : Factor :=
  ⟨c, 0, hc, Nat.zero_le c⟩

@[simp] theorem pair_a (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    (pair a b hb hba).a = a := rfl

@[simp] theorem pair_b (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    (pair a b hb hba).b = b := rfl

@[simp] theorem singleton_a (c : ℕ) (hc : 1 ≤ c) :
    (singleton c hc).a = c := rfl

@[simp] theorem singleton_b (c : ℕ) (hc : 1 ≤ c) :
    (singleton c hc).b = 0 := rfl

theorem pair_degree (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    (pair a b hb hba).degree = a + b := rfl

theorem singleton_degree (c : ℕ) (hc : 1 ≤ c) :
    (singleton c hc).degree = c := by simp [degree]

theorem pair_parts (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    (pair a b hb hba).parts = {a, b} := by
  simp [parts, show b ≠ 0 by omega]

theorem singleton_parts (c : ℕ) (hc : 1 ≤ c) :
    (singleton c hc).parts = {c} := by simp [parts]

end Factor

theorem factorPoly_pair_constructor (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    factorPoly (Factor.pair a b hb hba)
      = h a * h b - h (a + 1) * h (b - 1) := by
  simp [factorPoly, show b ≠ 0 by omega]

theorem factorPoly_singleton_constructor (c : ℕ) (hc : 1 ≤ c) :
    factorPoly (Factor.singleton c hc) = h c := by
  simp [factorPoly]

theorem factorPoly_of_b_eq_zero {f : Factor} (hf : f.b = 0) :
    factorPoly f = h f.a := by simp [factorPoly, hf]

theorem factorPoly_of_b_ne_zero {f : Factor} (hf : f.b ≠ 0) :
    factorPoly f = h f.a * h f.b - h (f.a + 1) * h (f.b - 1) := by
  simp [factorPoly, hf]

theorem parts_of_b_eq_zero {f : Factor} (hf : f.b = 0) :
    f.parts = {f.a} := by simp [Factor.parts, hf]

theorem parts_of_b_ne_zero {f : Factor} (hf : f.b ≠ 0) :
    f.parts = {f.a, f.b} := by simp [Factor.parts, hf]

/-- The optional singleton factor: `{singleton k}` if `k ≥ 1`, else empty.
This absorbs the degenerate `single 0` in White's identities (2) and (4):
its polynomial is `h k` (with `h 0 = 1`), its degree is `k`, and its
parts-square-sum is `k ^ 2`, uniformly in `k`. -/
def singletonOpt (k : ℕ) : Multiset Factor :=
  if hk : 1 ≤ k then {Factor.singleton k hk} else 0

theorem prodPoly_singletonOpt (k : ℕ) : prodPoly (singletonOpt k) = h k := by
  by_cases hk : 1 ≤ k
  · simp [singletonOpt, hk, prodPoly, factorPoly_singleton_constructor]
  · have hk0 : k = 0 := by omega
    simp [singletonOpt, hk0]

theorem totalDegree_singletonOpt (k : ℕ) : totalDegree (singletonOpt k) = k := by
  by_cases hk : 1 ≤ k
  · simp [singletonOpt, hk, totalDegree, Factor.singleton_degree]
  · have hk0 : k = 0 := by omega
    simp [singletonOpt, hk0]

theorem partsMultiset_singletonOpt (k : ℕ) :
    partsMultiset (singletonOpt k) = if k = 0 then 0 else {k} := by
  by_cases hk : 1 ≤ k
  · simp [singletonOpt, hk, partsMultiset, Factor.singleton_parts,
      show k ≠ 0 by omega]
  · have hk0 : k = 0 := by omega
    simp [singletonOpt, hk0, partsMultiset]

/-! ### Multiset bookkeeping for chunks -/

theorem totalDegree_pair_chunk (u v : Factor) :
    totalDegree {u, v} = u.degree + v.degree := by
  simp [totalDegree]

theorem totalDegree_singleton_chunk (u : Factor) :
    totalDegree {u} = u.degree := by simp [totalDegree]

theorem prodPoly_pair_chunk (u v : Factor) :
    prodPoly {u, v} = factorPoly u * factorPoly v := by
  simp [prodPoly]

theorem prodPoly_singleton_chunk (u : Factor) :
    prodPoly {u} = factorPoly u := by simp [prodPoly]

theorem partsMultiset_add (A B : Multiset Factor) :
    partsMultiset (A + B) = partsMultiset A + partsMultiset B := by
  simp [partsMultiset]

theorem partsMultiset_pair_chunk (u v : Factor) :
    partsMultiset {u, v} = u.parts + v.parts := by
  simp [partsMultiset]

theorem partsMultiset_singleton_chunk (u : Factor) :
    partsMultiset {u} = u.parts := by simp [partsMultiset]

theorem partsSqSum_add (A B : Multiset Factor) :
    partsSqSum (A + B) = partsSqSum A + partsSqSum B := by
  simp [partsSqSum, partsMultiset_add, Multiset.map_add, Multiset.sum_add]

theorem partsSqSum_pair_chunk (u v : Factor) :
    partsSqSum {u, v} = partsSqSum {u} + partsSqSum {v} := by
  have : ({u, v} : Multiset Factor) = {u} + {v} := by
    rw [Multiset.singleton_add, Multiset.insert_eq_cons]
  rw [this, partsSqSum_add]

theorem partsSqSum_singletonOpt (k : ℕ) :
    partsSqSum (singletonOpt k) = k ^ 2 := by
  simp [partsSqSum, partsMultiset_singletonOpt]
  by_cases hk : k = 0 <;> simp [hk]

theorem partsSqSum_singleton_factor (c : ℕ) (hc : 1 ≤ c) :
    partsSqSum {Factor.singleton c hc} = c ^ 2 := by
  simp [partsSqSum, partsMultiset_singleton_chunk, Factor.singleton_parts]

theorem partsSqSum_pair_factor (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    partsSqSum {Factor.pair a b hb hba} = a ^ 2 + b ^ 2 := by
  simp [partsSqSum, partsMultiset_singleton_chunk, Factor.pair_parts]

theorem partsSqSum_of_b_eq_zero {f : Factor} (hf : f.b = 0) :
    partsSqSum {f} = f.a ^ 2 := by
  simp [partsSqSum, partsMultiset_singleton_chunk, parts_of_b_eq_zero hf]

theorem partsSqSum_of_b_ne_zero {f : Factor} (hf : f.b ≠ 0) :
    partsSqSum {f} = f.a ^ 2 + f.b ^ 2 := by
  simp [partsSqSum, partsMultiset_singleton_chunk, parts_of_b_ne_zero hf]

/-! ### The positive evaluation functional `L` -/

/-- Evaluation at `h_k = 1/k!`.  Strictly positive on every `s_B`; this is
what makes White's cone pointed and forces the coefficient of `s_A` in a
decomposition of `s_A` to be `< 1` when other terms are present. -/
noncomputable def L : MvPolynomial ℕ ℝ →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval (fun k => 1 / (k.factorial : ℝ))

theorem L_h (k : ℕ) : L (h k) = 1 / (k.factorial : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp [L]
  · rw [h_of_pos (Nat.pos_of_ne_zero hk)]; simp [L]

theorem L_factorPoly_pos (f : Factor) : 0 < L (factorPoly f) := by
  by_cases hb : f.b = 0
  · rw [factorPoly_of_b_eq_zero hb, L_h]
    exact one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos f.a)
  · have hb1 : 1 ≤ f.b := by omega
    have hba : f.b ≤ f.a := f.hb
    have e : L (factorPoly f)
        = 1 / (f.a.factorial : ℝ) * (1 / (f.b.factorial : ℝ))
          - 1 / ((f.a + 1).factorial : ℝ) * (1 / ((f.b - 1).factorial : ℝ)) := by
      simp [factorPoly_of_b_ne_zero hb, map_sub, map_mul, L_h]
    have e2 : ((f.a + 1).factorial : ℝ) = ((f.a : ℝ) + 1) * f.a.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e3 : (f.b.factorial : ℝ) = (f.b : ℝ) * (f.b - 1).factorial := by
      conv_lhs => rw [show f.b = (f.b - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      push_cast [Nat.cast_sub hb1]
      ring
    have key : 1 / (f.a.factorial : ℝ) * (1 / (f.b.factorial : ℝ))
          - 1 / ((f.a + 1).factorial : ℝ) * (1 / ((f.b - 1).factorial : ℝ))
        = ((f.a : ℝ) + 1 - f.b) / ((f.a + 1).factorial * f.b.factorial) := by
      rw [e2, e3]
      field_simp
    rw [e, key]
    apply div_pos
    · have hba' : (f.b : ℝ) ≤ f.a := by exact_mod_cast hba
      linarith
    · positivity

theorem L_prodPoly_pos (A : Multiset Factor) : 0 < L (prodPoly A) := by
  rw [prodPoly, map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_pos
  intro x hx
  obtain ⟨f, -, rfl⟩ := Multiset.mem_map.mp hx
  exact L_factorPoly_pos f

theorem prodPoly_ne_zero (A : Multiset Factor) : prodPoly A ≠ 0 :=
  fun h0 => ne_of_gt (L_prodPoly_pos A) (by rw [h0]; simp)

/-! ### Nested bridge -/

/-- If no two members (counted with multiplicity) interlace, then `A` is
nested.  Proved by induction; this is the direction that handles repeated
factors (in particular two equal singletons, which do interlace) without
any case analysis on equality. -/
theorem nested_of_forall {A : Multiset Factor}
    (h : ∀ R u v, A = R + {u, v} → ¬ Interlace u v) : Nested A := by
  induction A using Multiset.induction with
  | empty => exact Multiset.pairwise_zero _
  | cons x A ih =>
    have ih' : Nested A := ih (fun R u v hA => h (x ::ₘ R) u v (by
      rw [hA, Multiset.cons_add]))
    obtain ⟨l, hl, hpair⟩ := ih'
    refine ⟨x :: l, ?_, ?_⟩
    · simp [hl]
    · rw [List.pairwise_cons]
      refine ⟨?_, hpair⟩
      intro y hy
      have hyA : y ∈ A := by rw [hl]; exact hy
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hyA
      apply h R x y
      rw [hR]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl

/-- A non-nested multiset contains two interlacing factors, counted with
multiplicity: `A = R + {u, v}` with `Interlace u v`. -/
theorem exists_interlace_of_not_nested {A : Multiset Factor}
    (hA : ¬ Nested A) :
    ∃ R u v, A = R + {u, v} ∧ Interlace u v := by
  by_contra hcon
  push Not at hcon
  exact hA (nested_of_forall hcon)

/-! ### Replacement of an interlacing pair -/

/-- Replacement data for a pair of factors `{u, v}`: multisets `X` (same
parts as `{u, v}`) and `Y` (strictly larger parts-square-sum), both of the
same total degree, with `s_{u,v} = s_X + s_Y` and `X, Y ≠ {u, v}`. -/
def ReplacementPair (u v : Factor) : Prop :=
  ∃ X Y : Multiset Factor,
    totalDegree X = totalDegree {u, v} ∧
    totalDegree Y = totalDegree {u, v} ∧
    prodPoly {u, v} = prodPoly X + prodPoly Y ∧
    partsMultiset X = partsMultiset {u, v} ∧
    partsSqSum {u, v} < partsSqSum Y ∧
    X ≠ {u, v} ∧ Y ≠ {u, v}

/-- Assembling a replacement of two factors inside a larger multiset. -/
theorem exists_replacement_of_replacementPair {B R : Multiset Factor}
    {u v : Factor} (hB : B = R + {u, v}) (h : ReplacementPair u v) :
    ∃ B' B'',
      totalDegree B' = totalDegree B ∧
      totalDegree B'' = totalDegree B ∧
      prodPoly B = prodPoly B' + prodPoly B'' ∧
      partsMultiset B' = partsMultiset B ∧
      partsSqSum B < partsSqSum B'' ∧
      B' ≠ B ∧ B'' ≠ B := by
  obtain ⟨X, Y, hdegX, hdegY, hprod, hparts, hsq, hneX, hneY⟩ := h
  refine ⟨R + X, R + Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB, totalDegree_add, totalDegree_add, hdegX]
  · rw [hB, totalDegree_add, totalDegree_add, hdegY]
  · rw [hB, prodPoly_add, prodPoly_add, prodPoly_add, hprod]; ring
  · rw [hB, partsMultiset_add, partsMultiset_add, hparts]
  · rw [hB, partsSqSum_add, partsSqSum_add]
    exact Nat.add_lt_add_left hsq _
  · intro hcon
    apply hneX
    apply add_left_cancel (a := R)
    rw [← hB]; exact hcon
  · intro hcon
    apply hneY
    apply add_left_cancel (a := R)
    rw [← hB]; exact hcon

private theorem sq_succ (n : ℕ) : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring

private theorem sq_pred_add {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) ^ 2 + 2 * n = n ^ 2 + 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp; ring

/-- A chunk containing a factor different from both `u` and `v` is not
`{u, v}`.  This is how `X ≠ {u, v}` and `Y ≠ {u, v}` are proved in each
case, via a distinguishing factor. -/
private theorem chunk_ne_of_mem_ne {X : Multiset Factor} {x u v : Factor}
    (hxX : x ∈ X) (hxu : x ≠ u) (hxv : x ≠ v) : X ≠ {u, v} := by
  intro h
  rw [h] at hxX
  simp at hxX
  rcases hxX with rfl | rfl
  · exact hxu rfl
  · exact hxv rfl

/-- White's identity (1): interlacing pairs `(a, b)`, `(d, e)` with
`a > d ≥ b > e ≥ 1` (here `u = (a, b)`, `v = (d, e)`):
`s₍ₐ,ᵦ₎s₍ᵈ,ₑ₎ = s₍ₐ,ₑ₎s₍ᵈ,ᵦ₎ + s₍ₐ,ᵈ₊₁₎s₍ᵦ₋₁,ₑ₎`. -/
private theorem replacementPair_pair_pair {u v : Factor}
    (hu : u.b ≠ 0) (hv : v.b ≠ 0)
    (h1 : v.a < u.a) (h2 : u.b ≤ v.a) (h3 : v.b < u.b) :
    ReplacementPair u v := by
  have hu1 : 1 ≤ u.b := by omega
  have hv1 : 1 ≤ v.b := by omega
  have hub : u.b ≤ u.a := u.hb
  have hvb : v.b ≤ v.a := v.hb
  refine ⟨{Factor.pair u.a v.b hv1 (by omega),
      Factor.pair v.a u.b hu1 h2},
    {Factor.pair u.a (v.a + 1) (by omega) (by omega),
      Factor.pair (u.b - 1) v.b hv1 (by omega)},
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
      Factor.degree]
    omega
  · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
      Factor.degree]
    omega
  · rw [prodPoly_pair_chunk, prodPoly_pair_chunk, prodPoly_pair_chunk,
      factorPoly_of_b_ne_zero hu, factorPoly_of_b_ne_zero hv,
      factorPoly_pair_constructor, factorPoly_pair_constructor, factorPoly_pair_constructor, factorPoly_pair_constructor]
    simp only [Nat.add_sub_cancel, show u.b - 1 + 1 = u.b by omega]
    ring
  · rw [partsMultiset_pair_chunk, partsMultiset_pair_chunk,
      Factor.pair_parts, Factor.pair_parts,
      parts_of_b_ne_zero hu, parts_of_b_ne_zero hv]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  · rw [partsSqSum_pair_chunk, partsSqSum_pair_chunk,
      partsSqSum_of_b_ne_zero hu, partsSqSum_of_b_ne_zero hv,
      partsSqSum_pair_factor, partsSqSum_pair_factor]
    have e1 := sq_succ v.a
    have e2 := sq_pred_add hu1
    omega
  · apply chunk_ne_of_mem_ne (x := Factor.pair u.a v.b hv1 (by omega))
    · simp
    · intro hcon
      have := congrArg Factor.b hcon
      simp at this; omega
    · intro hcon
      have := congrArg Factor.a hcon
      simp at this; omega
  · apply chunk_ne_of_mem_ne
      (x := Factor.pair u.a (v.a + 1) (by omega) (by omega))
    · simp
    · intro hcon
      have := congrArg Factor.b hcon
      simp at this; omega
    · intro hcon
      have := congrArg Factor.a hcon
      simp at this; omega

/-- White's identities (2) and (3): a pair `(a, b)` and a singleton `(c)`
with `b < a` and `b ≤ c ≤ a` (here `u = (a, b)`, `v = (c)`).
If `c < a`, identity (2):
`s₍ₐ,ᵦ₎s₍c₎ = s₍ₐ₎s₍c,ᵦ₎ + s₍ᵦ₋₁₎s₍ₐ,c₊₁₎` (first factor omitted if `b = 1`).
If `c = a`, identity (3):
`s₍ₐ,ᵦ₎s₍c₎ = s₍ᵦ₎s₍ₐ,c₎ + s₍ₐ₊₁₎s₍c₋₁,ᵦ₎`. -/
private theorem replacementPair_pair_singleton {u v : Factor}
    (hu : u.b ≠ 0) (hv : v.b = 0)
    (h1 : u.b < u.a) (h2 : u.b ≤ v.a) (h3 : v.a ≤ u.a) :
    ReplacementPair u v := by
  have hu1 : 1 ≤ u.b := by omega
  by_cases hc : v.a < u.a
  · -- Identity (2), `c < a`.
    refine ⟨{Factor.singleton u.a u.ha, Factor.pair v.a u.b hu1 h2},
      singletonOpt (u.b - 1) + {Factor.pair u.a (v.a + 1) (by omega) (by omega)},
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
        Factor.degree]
      omega
    · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
        totalDegree_add, totalDegree_singletonOpt, Factor.degree]
      omega
    · rw [prodPoly_pair_chunk, prodPoly_pair_chunk, prodPoly_add,
        prodPoly_singletonOpt, prodPoly_singleton_chunk,
        factorPoly_of_b_ne_zero hu, factorPoly_of_b_eq_zero hv,
        factorPoly_singleton_constructor, factorPoly_pair_constructor, factorPoly_pair_constructor]
      simp only [Nat.add_sub_cancel]
      ring
    · rw [partsMultiset_pair_chunk, partsMultiset_pair_chunk,
        Factor.singleton_parts, Factor.pair_parts,
        parts_of_b_ne_zero hu, parts_of_b_eq_zero hv]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    · rw [partsSqSum_pair_chunk, partsSqSum_add,
        partsSqSum_of_b_ne_zero hu, partsSqSum_of_b_eq_zero hv,
        partsSqSum_singletonOpt, partsSqSum_pair_factor]
      have e1 := sq_succ v.a
      have e2 := sq_pred_add hu1
      omega
    · apply chunk_ne_of_mem_ne (x := Factor.singleton u.a u.ha)
      · simp
      · intro hcon
        have := congrArg Factor.b hcon
        simp at this; omega
      · intro hcon
        have := congrArg Factor.a hcon
        simp at this; omega
    · apply chunk_ne_of_mem_ne
        (x := Factor.pair u.a (v.a + 1) (by omega) (by omega))
      · simp
      · intro hcon
        have := congrArg Factor.b hcon
        simp at this; omega
      · intro hcon
        have := congrArg Factor.b hcon
        simp [hv] at this
  · -- Identity (3), `c = a`.
    refine ⟨{Factor.singleton u.b hu1, Factor.pair u.a v.a v.ha h3},
      {Factor.singleton (u.a + 1) (by omega),
        Factor.pair (v.a - 1) u.b hu1 (by omega)},
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
        Factor.degree]
      omega
    · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
        Factor.degree]
      omega
    · rw [prodPoly_pair_chunk, prodPoly_pair_chunk, prodPoly_pair_chunk,
        factorPoly_of_b_ne_zero hu, factorPoly_of_b_eq_zero hv,
        factorPoly_singleton_constructor, factorPoly_pair_constructor,
        factorPoly_singleton_constructor, factorPoly_pair_constructor]
      simp only [show v.a - 1 + 1 = v.a by have := v.ha; omega]
      ring
    · rw [partsMultiset_pair_chunk, partsMultiset_pair_chunk,
        Factor.singleton_parts, Factor.pair_parts,
        parts_of_b_ne_zero hu, parts_of_b_eq_zero hv]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    · rw [partsSqSum_pair_chunk, partsSqSum_pair_chunk,
        partsSqSum_of_b_ne_zero hu, partsSqSum_of_b_eq_zero hv,
        partsSqSum_singleton_factor, partsSqSum_pair_factor]
      have e1 := sq_succ u.a
      have e2 := sq_pred_add v.ha
      omega
    · apply chunk_ne_of_mem_ne (x := Factor.singleton u.b hu1)
      · simp
      · intro hcon
        have := congrArg Factor.b hcon
        simp at this; omega
      · intro hcon
        have := congrArg Factor.a hcon
        simp at this; omega
    · apply chunk_ne_of_mem_ne (x := Factor.singleton (u.a + 1) (by omega))
      · simp
      · intro hcon
        have := congrArg Factor.b hcon
        simp at this; omega
      · intro hcon
        have := congrArg Factor.a hcon
        simp at this; omega

/-- White's identity (4): singletons `(c)`, `(d)` with `c ≥ d ≥ 1`
(here `u = (c)`, `v = (d)`):
`s₍c₎s₍ᵈ₎ = s₍c,ᵈ₎ + s₍c₊₁₎s₍ᵈ₋₁₎` (last factor omitted if `d = 1`). -/
private theorem replacementPair_singleton_singleton {u v : Factor}
    (hu : u.b = 0) (hv : v.b = 0) (hle : v.a ≤ u.a) :
    ReplacementPair u v := by
  refine ⟨{Factor.pair u.a v.a v.ha hle},
    {Factor.singleton (u.a + 1) (by omega)} + singletonOpt (v.a - 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
      Factor.degree]
    omega
  · simp [Multiset.insert_eq_cons, totalDegree_cons, totalDegree_singleton_chunk,
      totalDegree_singletonOpt, Factor.degree]
    have := v.ha; omega
  · rw [prodPoly_pair_chunk, prodPoly_singleton_chunk, prodPoly_add,
      prodPoly_singleton_chunk, prodPoly_singletonOpt,
      factorPoly_of_b_eq_zero hu, factorPoly_of_b_eq_zero hv,
      factorPoly_pair_constructor, factorPoly_singleton_constructor]
    ring
  · rw [partsMultiset_pair_chunk, partsMultiset_singleton_chunk,
      Factor.pair_parts, parts_of_b_eq_zero hu, parts_of_b_eq_zero hv]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  · rw [partsSqSum_pair_chunk, partsSqSum_add,
      partsSqSum_of_b_eq_zero hu, partsSqSum_of_b_eq_zero hv,
      partsSqSum_singleton_factor, partsSqSum_singletonOpt]
    have e1 := sq_succ u.a
    have e2 := sq_pred_add v.ha
    omega
  · apply chunk_ne_of_mem_ne (x := Factor.pair u.a v.a v.ha hle)
    · simp
    · intro hcon
      have := congrArg Factor.b hcon
      simp [hu] at this
      have := v.ha; omega
    · intro hcon
      have := congrArg Factor.b hcon
      simp [hv] at this
      have := v.ha; omega
  · apply chunk_ne_of_mem_ne (x := Factor.singleton (u.a + 1) (by omega))
    · simp
    · intro hcon
      have := congrArg Factor.a hcon
      simp at this
    · intro hcon
      have := congrArg Factor.a hcon
      simp at this; omega

/-- **Necessity replacement.** If `B` is not nested, then
`s_B = s_{B'} + s_{B''}` where `B', B''` have the same total degree as `B`,
`B'` has the same parts multiset as `B`, `B''` has strictly larger
sum of squares of parts, and `B', B'' ≠ B`. -/
theorem exists_replacement_of_not_nested {B : Multiset Factor}
    (hB : ¬ Nested B) :
    ∃ B' B'',
      totalDegree B' = totalDegree B ∧
      totalDegree B'' = totalDegree B ∧
      prodPoly B = prodPoly B' + prodPoly B'' ∧
      partsMultiset B' = partsMultiset B ∧
      partsSqSum B < partsSqSum B'' ∧
      B' ≠ B ∧ B'' ≠ B := by
  obtain ⟨R, u, v, hdecomp, hinter⟩ := exists_interlace_of_not_nested hB
  by_cases hu : u.b = 0 <;> by_cases hv : v.b = 0
  · -- Two singletons: identity (4), ordering them first.
    by_cases hle : v.a ≤ u.a
    · exact exists_replacement_of_replacementPair hdecomp
        (replacementPair_singleton_singleton hu hv hle)
    · have hle' : u.a ≤ v.a := by omega
      apply exists_replacement_of_replacementPair (R := R) (u := v) (v := u) _
        (replacementPair_singleton_singleton hv hu hle')
      rw [hdecomp, Multiset.pair_comm]
  · -- Singleton and pair: swap to pair/singleton, identities (2)/(3).
    have hinter' : Interlace v u := interlace_symm.mp hinter
    have hcond : v.b < v.a ∧ v.b ≤ u.a ∧ u.a ≤ v.a := by
      unfold Interlace at hinter'
      simp [hu, hv] at hinter'
      exact hinter'
    apply exists_replacement_of_replacementPair (R := R) (u := v) (v := u) _
      (replacementPair_pair_singleton hv hu hcond.1 hcond.2.1 hcond.2.2)
    rw [hdecomp, Multiset.pair_comm]
  · -- Pair and singleton: identities (2)/(3).
    have hcond : u.b < u.a ∧ u.b ≤ v.a ∧ v.a ≤ u.a := by
      unfold Interlace at hinter
      simp [hu, hv] at hinter
      exact hinter
    exact exists_replacement_of_replacementPair hdecomp
      (replacementPair_pair_singleton hu hv hcond.1 hcond.2.1 hcond.2.2)
  · -- Two pairs: identity (1), in one of the two orientations.
    have hcond : (v.a < u.a ∧ u.b ≤ v.a ∧ v.b < u.b)
        ∨ (u.a < v.a ∧ v.b ≤ u.a ∧ u.b < v.b) := by
      unfold Interlace at hinter
      simp [hu, hv] at hinter
      exact hinter
    rcases hcond with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact exists_replacement_of_replacementPair hdecomp
        (replacementPair_pair_pair hu hv h1 h2 h3)
    · apply exists_replacement_of_replacementPair (R := R) (u := v) (v := u) _
        (replacementPair_pair_pair hv hu h1 h2 h3)
      rw [hdecomp, Multiset.pair_comm]

end SchurCone
