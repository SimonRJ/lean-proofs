import Profiles
import Count

/-!
# Exact partition counts for the number of fixed points

A partition is represented by its multiplicities, exactly as in Profiles.
The enumerator below recurses on the largest allowed part. It includes the
empty partition at degree zero. Neither a formula for the partition
function nor the existence of an enumeration is assumed.

The key operation puts j extra singleton parts into a partition of n-j.
A separate bound allows arbitrary exceptions to a proposed sign criterion.
-/

namespace OPAC038.Singletons

private theorem flatND {α β : Type} (xs : List α) (g : α → List β)
    (hx : xs.Nodup) (rows : ∀ a, a ∈ xs → (g a).Nodup)
    (sep : ∀ a b y, y ∈ g a → y ∈ g b → a = b) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨na, nx⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨rows x (by simp), ih nx (fun b hb => rows b (List.mem_cons_of_mem x hb)), ?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨z, hz, hm⟩ := List.mem_flatMap.mp hb
    exact na ((sep z x a hm ha) ▸ hz)

private theorem weight_succ (k : Nat) (f : Nat → Nat) :
    weight (k + 1) f = weight k f + (k + 1) * f (k + 1) := rfl

private theorem weight_congr (k : Nat) (f g : Nat → Nat)
    (h : ∀ i, i ≤ k → f i = g i) : weight k f = weight k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [weight_succ, weight_succ, ih (fun i hi => h i (by omega)), h (k+1) (by omega)]

/-- Change the multiplicity at one index only. -/
def put (i v : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  if j = i then v else f j

/-- Enumerate partitions of n using sizes 1 through k. -/
def bounded : Nat → Nat → List (Nat → Nat)
  | 0, n => if n = 0 then [fun _ => 0] else []
  | k+1, n =>
    (List.range (n / (k+1) + 1)).flatMap fun m =>
      (bounded k (n - (k+1) * m)).map (put (k+1) m)

/-- Exact characterization of the finite list, including support. -/
theorem mem_bounded (k n : Nat) (f : Nat → Nat) :
    f ∈ bounded k n ↔ f 0 = 0 ∧ (∀ i, k < i → f i = 0) ∧ weight k f = n := by
  induction k generalizing n f with
  | zero =>
    constructor
    · intro hf
      by_cases hn : n = 0
      · simp [bounded, hn] at hf
        subst f
        exact ⟨rfl, fun _ _ => rfl, hn.symm⟩
      · simp [bounded, hn] at hf
    · rintro ⟨h0, hs, ht⟩
      have hn : n = 0 := ht.symm
      simp only [bounded, hn, if_true, List.mem_singleton]
      funext i
      cases i with
      | zero => exact h0
      | succ i => exact hs (i+1) (by omega)
  | succ k ih =>
    rw [bounded, List.mem_flatMap]
    constructor
    · rintro ⟨m, hm, ha⟩
      obtain ⟨g, hg, eq⟩ := List.mem_map.mp ha
      subst f
      obtain ⟨h0, hs, ht⟩ := (ih _ _).mp hg
      have le : (k+1) * m ≤ n := by
        rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (Nat.succ_pos k)]
        exact Nat.le_of_lt_succ (List.mem_range.mp hm)
      refine ⟨by simp [put, h0], ?_, ?_⟩
      · intro i hi
        simp [put, show i ≠ k+1 by omega, hs i (by omega)]
      · have same : weight k (put (k+1) m g) = weight k g := by
          apply weight_congr
          intro i hi
          simp [put, show i ≠ k+1 by omega]
        rw [weight_succ, same, ht]
        simp only [put, if_true]
        exact Nat.sub_add_cancel le
    · rintro ⟨h0, hs, ht⟩
      rw [weight_succ] at ht
      let g := put (k+1) 0 f
      have hsame : weight k g = weight k f := by
        apply weight_congr
        intro i hi
        simp [g, put, show i ≠ k+1 by omega]
      have hg : g ∈ bounded k (n - (k+1) * f (k+1)) := by
        refine (ih _ _).mpr ⟨by simp [g, put, h0], ?_, by omega⟩
        intro i hi
        by_cases e : i = k+1
        · simp [g, put, e]
        · simp [g, put, e, hs i (by omega)]
      refine ⟨f (k+1), List.mem_range.mpr ?_, List.mem_map.mpr ⟨g, hg, ?_⟩⟩
      · apply Nat.lt_succ_of_le
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos k), Nat.mul_comm]
        exact ht ▸ Nat.le_add_left _ _
      · funext i
        by_cases e : i = k+1 <;> simp [g, put, e]

theorem bounded_nd (k n : Nat) : (bounded k n).Nodup := by
  induction k generalizing n with
  | zero => simp [bounded]; split <;> simp
  | succ k ih =>
    rw [bounded]
    apply flatND _ _ List.nodup_range
    · intro m _
      apply mapND _ _ (ih _)
      intro f hf g hg eq
      have fs := ((mem_bounded _ _ _).mp hf).2.1
      have gs := ((mem_bounded _ _ _).mp hg).2.1
      funext i
      by_cases e : i = k+1
      · exact (fs i (by omega)).trans (gs i (by omega)).symm
      · have hi := congrFun eq i
        simpa only [put, if_neg e] using hi
    · intro a b f ha hb
      obtain ⟨g, _, eg⟩ := List.mem_map.mp ha
      obtain ⟨h, _, eh⟩ := List.mem_map.mp hb
      have e := congrFun (eg.trans eh.symm) (k+1)
      simpa [put] using e

/-- Cycle types of S_n, one representative for each conjugacy class. -/
def columns (n : Nat) := bounded n n

def p (n : Nat) : Nat := (columns n).length

theorem columns_nd (n : Nat) : (columns n).Nodup := bounded_nd n n

theorem mem_columns (n : Nat) (f : Nat → Nat) : f ∈ columns n ↔ Profile n f :=
  mem_bounded n n f


private theorem weight_extend (k n : Nat) (f : Nat → Nat) (hs : ∀ i, k < i → f i = 0)
    (hk : k ≤ n) : weight n f = weight k f := by
  induction n with
  | zero =>
    have e : k = 0 := by omega
    rw [e]
  | succ n ih =>
    by_cases e : k = n+1
    · rw [e]
    · rw [weight_succ, hs (n+1) (by omega), Nat.mul_zero, Nat.add_zero]
      exact ih (by omega)

private theorem support_of_weight (n m : Nat) (f : Nat → Nat)
    (hs : ∀ i, n < i → f i = 0) (hw : weight n f = m) :
    ∀ i, m < i → f i = 0 := by
  intro i hi
  by_cases h : n < i
  · exact hs i h
  · have le : i * f i ≤ m := by
      rw [← hw]
      exact total_ge n (fun k => k * f k) i (by omega) (by omega)
    cases he : f i with
    | zero => rfl
    | succ t =>
      rw [he, Nat.mul_succ] at le
      omega

/-- Insert j parts of size one. -/
def insertOnes (j : Nat) (f : Nat → Nat) := put 1 (f 1 + j) f

/-- Remove j parts of size one. Only used as an inverse when f 1 ≥ j. -/
def deleteOnes (j : Nat) (f : Nat → Nat) := put 1 (f 1 - j) f

theorem leftInverse (j : Nat) (f : Nat → Nat) :
    deleteOnes j (insertOnes j f) = f := by
  funext i
  by_cases e : i = 1 <;> simp [deleteOnes, insertOnes, put, e]

theorem rightInverse (j : Nat) (f : Nat → Nat) (h : j ≤ f 1) :
    insertOnes j (deleteOnes j f) = f := by
  funext i
  by_cases e : i = 1 <;> simp [deleteOnes, insertOnes, put, e, Nat.sub_add_cancel h]

theorem weight_insert (n j : Nat) (f : Nat → Nat) (hn : 0 < n) :
    weight n (insertOnes j f) = weight n f + j := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [weight, total, insertOnes, put]
    | succ n ih =>
      have he : insertOnes j f (n+1+1) = f (n+1+1) := by
        simp [insertOnes, put, show n+1+1 ≠ 1 by omega]
      rw [weight_succ (n+1) (insertOnes j f), weight_succ (n+1) f, ih (by omega), he]
      omega

theorem insert_profile (n j : Nat) (f : Nat → Nat) (hn : 0 < n)
    (hj : j ≤ n) (hf : Profile (n-j) f) :
    Profile n (insertOnes j f) ∧ j ≤ insertOnes j f 1 := by
  obtain ⟨hz, hs, hw⟩ := hf
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [insertOnes, put, hz]
  · intro i hi
    simp [insertOnes, put, show i ≠ 1 by omega, hs i (by omega)]
  · rw [weight_insert n j f hn, weight_extend (n-j) n f hs (by omega), hw]
    omega
  · simp [insertOnes, put]

theorem delete_profile (n j : Nat) (f : Nat → Nat) (hn : 0 < n)
    (hf : Profile n f) (hj : j ≤ f 1) :
    Profile (n-j) (deleteOnes j f) := by
  obtain ⟨hz, hs, hw⟩ := hf
  have bound : ∀ i, n < i → deleteOnes j f i = 0 := by
    intro i hi
    simp [deleteOnes, put, show i ≠ 1 by omega, hs i hi]
  have he := weight_insert n j (deleteOnes j f) hn
  rw [rightInverse j f hj, hw] at he
  have hwt : weight n (deleteOnes j f) = n-j := by omega
  have hsup := support_of_weight n (n-j) _ bound hwt
  refine ⟨by simp [deleteOnes, put, hz], hsup, ?_⟩
  exact (weight_extend _ _ _ hsup (by omega : n-j ≤ n)).symm.trans hwt

def atLeast (j : Nat) (f : Nat → Nat) : Bool := decide (j ≤ f 1)
def window (d : Nat) (f : Nat → Nat) : Bool := decide (1 ≤ f 1 ∧ f 1 ≤ d)

/-- Counting the bijection between profiles of weight n-j and profiles
of weight n with at least j singleton parts. -/
theorem atLeast_count (n j : Nat) (hn : 0 < n) (hj : j ≤ n) :
    ((columns n).filter (atLeast j)).length = p (n-j) := by
  let ys := (columns (n-j)).map (insertOnes j)
  have nd : ys.Nodup := by
    apply mapND _ _ (columns_nd _)
    intro a _ b _ e
    simpa only [leftInverse] using congrArg (deleteOnes j) e
  have len : ys.length = p (n-j) := List.length_map _
  rw [← len]
  apply sameLength _ _ (List.Nodup.sublist List.filter_sublist (columns_nd n)) nd
  intro f
  rw [List.mem_filter, mem_columns, atLeast, decide_eq_true_eq]
  constructor
  · rintro ⟨hf, h⟩
    exact List.mem_map.mpr ⟨deleteOnes j f,
      (mem_columns _ _).mpr (delete_profile n j f hn hf h), rightInverse j f h⟩
  · intro h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    subst f
    exact insert_profile n j g hn hj ((mem_columns _ _).mp hg)

private theorem split_window (xs : List (Nat → Nat)) (d : Nat) :
    (xs.filter (window d)).length + (xs.filter (atLeast (d+1))).length =
      (xs.filter (atLeast 1)).length := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    simp only [List.filter_cons, window, atLeast, decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- Exact integer identity for the fixed-point window, including d = 0. -/
theorem window_mass (n d : Nat) (h : d < n) :
    ((columns n).filter (window d)).length + p (n-(d+1)) = p (n-1) := by
  have eq := split_window (columns n) d
  rw [atLeast_count n (d+1) (by omega) (by omega),
    atLeast_count n 1 (by omega) (by omega)] at eq
  exact eq

theorem window_count (n d : Nat) (h : d < n) :
    ((columns n).filter (window d)).length = p (n-1) - p (n-(d+1)) := by
  have := window_mass n d h
  omega

private theorem filter_union_le {α : Type} (xs : List α) (s b c : α → Bool)
    (h : ∀ a, a ∈ xs → s a = true → b a = false → c a = true) :
    (xs.filter s).length ≤ (xs.filter b).length + (xs.filter c).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have t := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have u := h a (by simp)
    cases hs : s a <;> cases hb : b a <;> cases hc : c a <;>
      simp [List.filter_cons, hs, hb, hc] at u ⊢ <;> omega

/-- Loss for exceptional columns. The input is a pointwise implication
and does not require independence of the exceptional set and fixed points. -/
theorem transfer (n d : Nat) (h : d < n) (bad neg : (Nat → Nat) → Bool)
    (good : ∀ f, Profile n f → 1 ≤ f 1 → f 1 ≤ d → bad f = false → neg f = true) :
    p (n - 1) ≤ p (n - (d + 1)) + ((columns n).filter bad).length +
      ((columns n).filter neg).length := by
  have le := filter_union_le (columns n) (window d) bad neg (by
    intro f hf hw
    obtain ⟨lo, hi⟩ := of_decide_eq_true hw
    exact good f ((mem_columns n f).mp hf) lo hi)
  have mass := window_mass n d h
  omega

end OPAC038.Singletons
