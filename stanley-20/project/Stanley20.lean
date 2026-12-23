import Mathlib

/-!
# Stanley's Problem 20 (the Neggers–Stanley poset conjecture) is false

A labelled poset on `{1,…,p}` is given by cover pairs `(a, b)`, read `a ≺ b`.
Vertices are their own labels. A linear extension is an ordering of
`1,…,p` that places `a` before `b` for every cover pair. Its descents are
the positions where the next label is smaller. The conjecture says the
descent polynomial `W(P,t) = ∑ t^des` always factors into real linear
factors. We formalise Stembridge's 10-element counterexample
(Family #1, class #1 of his 2004 data, polynomial `t^7·…` in his
`t^(1+des)` convention).
-/

namespace Stanley20
open Polynomial List

/-- The labels `1,…,p`. -/
def labels (p : ℕ) : List ℕ := (List.range p).map (· + 1)

/-- Number of descents of a sequence. -/
def des : List ℕ → ℕ
  | a :: b :: t => (if b < a then 1 else 0) + des (b :: t)
  | _ => 0

/-- `l` respects every cover pair: `a` occurs before `b`. -/
def Respects (covers : List (ℕ × ℕ)) (l : List ℕ) : Prop :=
  ∀ c ∈ covers, [c.1, c.2] <+ l

instance (covers : List (ℕ × ℕ)) (l : List ℕ) : Decidable (Respects covers l) := by
  unfold Respects; infer_instance

/-- The linear extensions, as a set of orderings of `1,…,p`. -/
def extensions (p : ℕ) (covers : List (ℕ × ℕ)) : Finset (List ℕ) :=
  (labels p).permutations.toFinset.filter (Respects covers)

/-- The descent polynomial `W(P,t) = ∑_{linear extensions} t^des`. -/
noncomputable def W (p : ℕ) (covers : List (ℕ × ℕ)) : ℝ[X] :=
  ∑ l ∈ extensions p covers, X ^ des l

/-- The statement of the conjecture: every descent polynomial is a real
constant times a product of real linear factors. -/
def RealRooted (f : ℝ[X]) : Prop :=
  ∃ (a : ℝ) (s : Multiset ℝ), f = C a * (s.map fun r => X - C r).prod

/-! ## A verified enumerator of linear extensions -/

/-- `x` may come next: no cover `(a, x)` with `a` still unplaced. -/
def ok (covers : List (ℕ × ℕ)) (S : List ℕ) (x : ℕ) : Bool :=
  covers.all fun c => !(c.2 == x && S.contains c.1)

def lin (covers : List (ℕ × ℕ)) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, S => S.flatMap fun x =>
      if ok covers S x then (lin covers n (S.erase x)).map (x :: ·) else []

/-- Specification on a remaining set `S`: orderings of `S` respecting the
covers whose ends both lie in `S`. -/
def Spec (covers : List (ℕ × ℕ)) (S l : List ℕ) : Prop :=
  l.Perm S ∧ ∀ c ∈ covers, c.1 ∈ S → c.2 ∈ S → [c.1, c.2] <+ l

theorem pair_sublist_cons {a b x : ℕ} {l : List ℕ} (h : a ≠ x) :
    [a, b] <+ x :: l ↔ [a, b] <+ l := by
  constructor
  · intro hs
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, hr, h2⟩
    · exact h1
    · simp only [List.cons.injEq] at hr; exact absurd hr.1 h
  · exact fun hs => hs.cons x

theorem mem_lin (covers : List (ℕ × ℕ)) :
    ∀ (n : ℕ) (S : List ℕ), S.Nodup → S.length = n →
      ∀ l, l ∈ lin covers n S ↔ Spec covers S l := by
  intro n
  induction n with
  | zero =>
    intro S _ hl l
    rw [List.length_eq_zero_iff] at hl; subst hl
    simp [lin, Spec]
  | succ n ih =>
    intro S nd hl l
    simp only [lin, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hm⟩
      split at hm
      · rename_i hok
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hm
        have nd' := nd.erase x
        have hlen : (S.erase x).length = n := by
          rw [List.length_erase_of_mem hx, hl]; rfl
        obtain ⟨hp, hc⟩ := (ih _ nd' hlen l').mp hl'
        refine ⟨(hp.cons x).trans (List.perm_cons_erase hx).symm, ?_⟩
        intro c hc1 hS1 hS2
        simp only [ok, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, List.contains_eq_any_beq] at hok
        have hcx : c.2 ≠ x := by
          intro e
          rcases hok c hc1 with h | h
          · exact h e
          · simp only [List.any_eq_false, beq_iff_eq] at h; exact h _ hS1 rfl
        by_cases h1 : c.1 = x
        · have : c.2 ∈ l' := hp.mem_iff.mpr ((List.Nodup.mem_erase_iff nd).mpr ⟨hcx, hS2⟩)
          rw [h1]; exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr this)
        · exact (pair_sublist_cons h1).mpr
            (hc c hc1 ((List.Nodup.mem_erase_iff nd).mpr ⟨h1, hS1⟩)
              ((List.Nodup.mem_erase_iff nd).mpr ⟨hcx, hS2⟩))
      · simp at hm
    · rintro ⟨hp, hc⟩
      have lnd : l.Nodup := hp.nodup_iff.mpr nd
      cases l with
      | nil => have := hp.length_eq; simp [hl] at this
      | cons x l' =>
        have hx : x ∈ S := hp.mem_iff.mp (List.mem_cons_self ..)
        have hxl : x ∉ l' := (List.nodup_cons.mp lnd).1
        refine ⟨x, hx, ?_⟩
        have hok : ok covers S x = true := by
          simp only [ok, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            beq_eq_false_iff_ne, List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
          intro c hc1
          by_cases e : c.2 = x
          · right; intro a ha hae; subst hae
            have hs := hc c hc1 ha (e ▸ hx)
            rw [e] at hs
            apply hxl
            rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, hr, h2⟩
            · exact h1.subset (by simp)
            · simp only [List.cons.injEq] at hr
              exact h2.subset (by rw [← hr.2]; simp)
          · left; exact e
        rw [if_pos hok]
        refine List.mem_map.mpr ⟨l', ?_, rfl⟩
        have nd' := nd.erase x
        have hlen : (S.erase x).length = n := by
          rw [List.length_erase_of_mem hx, hl]; rfl
        refine (ih _ nd' hlen l').mpr ⟨(hp.trans (List.perm_cons_erase hx)).cons_inv, ?_⟩
        · intro c hc1 hS1 hS2
          have h1 := (List.Nodup.mem_erase_iff nd).mp hS1
          have h2 := (List.Nodup.mem_erase_iff nd).mp hS2
          exact (pair_sublist_cons h1.1).mp (hc c hc1 h1.2 h2.2)

theorem labels_nodup (p : ℕ) : (labels p).Nodup :=
  (List.nodup_range).map (fun _ _ h => Nat.succ_injective h)

theorem extensions_eq (p : ℕ) (covers : List (ℕ × ℕ))
    (hc : ∀ c ∈ covers, c.1 ∈ labels p ∧ c.2 ∈ labels p) :
    extensions p covers = (lin covers p (labels p)).toFinset := by
  ext l
  have hlen : (labels p).length = p := by simp [labels]
  rw [List.mem_toFinset, mem_lin covers p _ (labels_nodup p) hlen l]
  simp only [extensions, Finset.mem_filter, List.mem_toFinset, List.mem_permutations, Spec,
    Respects]
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, fun c hc1 _ _ => h c hc1⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, fun c hc1 => h c hc1 (hc c hc1).1 (hc c hc1).2⟩

/-! ## The Laguerre inequality for products of real linear factors -/

/-- `f'(x)² − f(x) f''(x)`. -/
noncomputable def lag (x : ℝ) (f : ℝ[X]) : ℝ :=
  (derivative f).eval x ^ 2 - f.eval x * (derivative (derivative f)).eval x

theorem lag_nonneg (x : ℝ) {f : ℝ[X]} (h : RealRooted f) : 0 ≤ lag x f := by
  obtain ⟨a, s, rfl⟩ := h
  have key : ∀ s : Multiset ℝ, 0 ≤ lag x (s.map fun r => X - C r).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [lag]
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      set g := (s.map fun r => X - C r).prod
      have e : lag x ((X - C r) * g) = g.eval x ^ 2 + (x - r) ^ 2 * lag x g := by
        simp only [lag, derivative_mul, derivative_sub, derivative_X, derivative_C,
          sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one,
          derivative_add, derivative_one, zero_mul, zero_add]
        ring
      rw [e]; positivity
  have e : lag x (C a * (s.map fun r => X - C r).prod) =
      a ^ 2 * lag x (s.map fun r => X - C r).prod := by
    simp only [lag, derivative_C_mul, eval_mul, eval_C]; ring
  rw [e]; exact mul_nonneg (sq_nonneg a) (key s)

/-! ## Stembridge's counterexample -/

/-- Ten elements, fourteen cover pairs `(a, b)` meaning `a ≺ b`. -/
def covers : List (ℕ × ℕ) :=
  [(6,5), (10,6), (9,8), (3,9), (1,4), (4,3), (5,7), (4,5), (6,8), (9,7),
   (2,3), (2,10), (1,10), (10,9)]

theorem covers_in : ∀ c ∈ covers, c.1 ∈ labels 10 ∧ c.2 ∈ labels 10 := by decide

theorem image_des :
    (lin covers 10 (labels 10)).toFinset.image des = {2, 3, 4, 5, 6} := by decide +kernel

theorem count_des (k : ℕ) (hk : k ∈ ({2, 3, 4, 5, 6} : Finset ℕ)) :
    ((lin covers 10 (labels 10)).toFinset.filter (fun l => des l = k)).card =
      [0, 0, 1, 14, 46, 41, 11].getD k 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem num_extensions : (extensions 10 covers).card = 113 := by
  rw [extensions_eq 10 covers covers_in]; decide +kernel

theorem W_eq : W 10 covers =
    X ^ 2 + 14 * X ^ 3 + 46 * X ^ 4 + 41 * X ^ 5 + 11 * X ^ 6 := by
  rw [W, extensions_eq 10 covers covers_in, Finset.sum_comp (fun k => (X : ℝ[X]) ^ k) des,
    image_des]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [count_des 2 (by decide), count_des 3 (by decide), count_des 4 (by decide),
    count_des 5 (by decide), count_des 6 (by decide)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul]
  ring

theorem lag_negative : lag (-42/25) (W 10 covers) < 0 := by
  rw [W_eq]
  simp [lag]
  norm_num

/-- Stembridge's ten-element labelled poset has a descent polynomial that is
not a product of real linear factors. -/
theorem counterexample : ¬ RealRooted (W 10 covers) :=
  fun h => absurd (lag_nonneg (-42/25) h) (not_le.mpr lag_negative)

/-- Negative answer to Stanley's Problem 20 (the poset conjecture). -/
theorem disproof :
    ¬ ∀ (p : ℕ) (cv : List (ℕ × ℕ)),
        (∀ c ∈ cv, c.1 ∈ labels p ∧ c.2 ∈ labels p) → RealRooted (W p cv) :=
  fun h => counterexample (h 10 covers covers_in)

#print axioms disproof
end Stanley20
