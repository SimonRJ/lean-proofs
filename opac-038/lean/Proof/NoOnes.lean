import Singletons

/-!
# Partitions without singleton parts have density zero

The proof is elementary. For a prescribed scale K, group no-one profiles
into three possibly overlapping families. The count in each family is
bounded by p(n)/K. All injections are given by explicit decoders.
-/

namespace OPAC038.NoOnes
open Singletons

private abbrev P := Nat → Nat

private def grid (xs : List P) (m : Nat) : List (P × Nat) :=
  xs.flatMap fun f => (List.range m).map (fun t => (f,t))

private theorem grid_mem (xs : List P) (m : Nat) (f : P) (t : Nat) :
    (f,t) ∈ grid xs m ↔ f ∈ xs ∧ t < m := by
  simp [grid]

private theorem grid_len (xs : List P) (m : Nat) :
    (grid xs m).length = m * xs.length := by
  unfold grid
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, ih, List.length_cons, Nat.mul_succ]
    omega

private theorem grid_nd (xs : List P) (m : Nat) (nd : xs.Nodup) :
    (grid xs m).Nodup := by
  induction xs with
  | nil => simp [grid]
  | cons f xs ih =>
    obtain ⟨nf, ns⟩ := List.nodup_cons.mp nd
    unfold grid
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨mapND _ _ List.nodup_range ?_, ih ns, ?_⟩
    · intro a _ b _ e
      exact congrArg Prod.snd e
    · intro a ha b hb e
      subst b
      obtain ⟨t, _, et⟩ := List.mem_map.mp ha
      subst a
      exact nf ((grid_mem xs m f t).mp hb).1

/-- A profile in a family has one decoded pair for every label below m. -/
private def Represented (ys : List (P × Nat)) (m : Nat) (f : P) : Prop :=
  ∀ t, t < m → (f,t) ∈ ys

private theorem budget (xs : List P) (nd : xs.Nodup) (K q N : Nat) (hq : 0 < q)
    (ys : List (P × Nat)) (len : ys.length = q * N)
    (rep : ∀ f, f ∈ xs → Represented ys (q*K) f) : K * xs.length ≤ N := by
  have le : (grid xs (q*K)).length ≤ ys.length := by
    apply lengthLE _ _ (grid_nd _ _ nd)
    rintro ⟨f, t⟩ h
    obtain ⟨hf, ht⟩ := (grid_mem _ _ _ _).mp h
    exact rep f hf t ht
  rw [grid_len, len, Nat.mul_assoc] at le
  exact Nat.le_of_mul_le_mul_left le hq

private theorem budgets (xs : List P) (nd : xs.Nodup) (K L N : Nat)
    (hk : 0 < K) (hl : 0 < L)
    (A B C : List (P × Nat)) (la : A.length = N) (lb : B.length = K*N)
    (lc : C.length = L*N)
    (cover : ∀ f, f ∈ xs → Represented A K f ∨ Represented B (K*K) f ∨
      Represented C (L*K) f) :
    K * xs.length ≤ 3 * N := by
  classical
  let s := xs.filter fun f => decide (Represented A K f)
  let t := xs.filter fun f => decide (Represented B (K*K) f)
  let u := xs.filter fun f => decide (Represented C (L*K) f)
  have a : K * s.length ≤ N :=
    budget s (nd.sublist List.filter_sublist) K 1 N (by decide) A (by simpa using la)
      (fun f hf => by simpa using (show Represented A K f from
        of_decide_eq_true (List.mem_filter.mp hf).2))
  have b : K * t.length ≤ N :=
    budget t (nd.sublist List.filter_sublist) K K N hk B lb
      (fun _ hf => of_decide_eq_true (List.mem_filter.mp hf).2)
  have c : K * u.length ≤ N :=
    budget u (nd.sublist List.filter_sublist) K L N hl C lc
      (fun _ hf => of_decide_eq_true (List.mem_filter.mp hf).2)
  have sub : xs.length ≤ (s ++ t ++ u).length := by
    apply lengthLE _ _ nd
    intro f hf
    simp only [s, t, u, List.mem_append, List.mem_filter, hf, true_and, decide_eq_true_eq]
    rcases cover f hf with ha | hb | hc
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hc
  have h := Nat.mul_le_mul_left K sub
  simp only [List.length_append, Nat.mul_add] at h
  omega

private theorem wstep (n : Nat) (f : P) :
    weight (n+1) f = weight n f + (n+1)*f (n+1) := rfl

private theorem unaffected (n i m : Nat) (f : P) (hi : n < i) :
    weight n (put i m f) = weight n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wstep, wstep n f, ih (by omega)]
    simp [put, show n+1 ≠ i by omega]

private theorem change_weight (n i m : Nat) (f : P) (hi : 0 < i) (hi' : i ≤ n) :
    weight n (put i m f) + i*f i = weight n f + i*m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [wstep, wstep n f]
    by_cases e : i = n+1
    · subst i
      rw [unaffected n (n+1) m f (by omega)]
      simp only [put, if_true]
      omega
    · have h := ih (by omega)
      have aux : put i m f (n+1) = f (n+1) := if_neg (Ne.symm e)
      rw [aux]
      omega

private def removeCopies (f : P) (j a : Nat) := put j (f j - a) f
private def addCopies (g : P) (j a : Nat) := put j (g j + a) g

private theorem restore (f : P) (j a : Nat) (h : a ≤ f j) :
    addCopies (removeCopies f j a) j a = f := by
  funext i
  by_cases e : i = j <;> simp [addCopies, removeCopies, put, e, Nat.sub_add_cancel h]

private theorem remove_weight (n j a : Nat) (f : P) (hj : 0 < j) (hj' : j ≤ n)
    (ha : a ≤ f j) : weight n (removeCopies f j a) + j*a = weight n f := by
  have h := change_weight n j (f j - a) f hj hj'
  have he : j*(f j - a) + j*a = j*f j := by rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  unfold removeCopies
  omega

private theorem prof_remove (n j a : Nat) (f : P) (hf : Profile n f)
    (hj : 1 < j) (hj' : j ≤ n) (ha : a ≤ f j) :
    Profile n (insertOnes (j*a) (removeCopies f j a)) := by
  refine ⟨?_,?_,?_⟩
  · simp [insertOnes, put, removeCopies, show 0 ≠ j by omega, hf.1]
  · intro i hi
    simp [insertOnes, put, removeCopies, show i ≠ j by omega, show i ≠ 1 by omega,
      hf.2.1 i hi]
  · rw [weight_insert _ _ _ (by omega), remove_weight n j a f (by omega) hj' ha]
    exact hf.2.2

private theorem image_ones (f : P) (j a : Nat) (hj : 1 < j) (hz : f 1 = 0) :
    insertOnes (j*a) (removeCopies f j a) 1 = j*a := by
  simp [insertOnes, removeCopies, put, show 1 ≠ j by omega, hz]

private def decodeA (g : P) : P × Nat :=
  (addCopies (deleteOnes (g 1) g) (g 1) 1, g 1 - 2)

private def decodeC (y : P × Nat) : P × Nat :=
  let g := y.1
  let j := y.2
  (addCopies (deleteOnes (g 1) g) j (g 1 / j), g 1 / j)

/-- All K successive small sizes occur. Change the only selected part
to singleton parts. Their count remembers which size was selected. -/
private theorem familyA (n K : Nat) (f : P) (hf : Profile n f) (hz : f 1 = 0)
    (many : ∀ j, 2 ≤ j → j < K+2 → 0 < f j) :
    Represented ((columns n).map decodeA) K f := by
  intro t ht
  let j := t + 2
  have hj : 1 < j := by omega
  have ha : 1 ≤ f j := many j (by omega) (by omega)
  have top : j ≤ n := by
    by_cases h : n < j
    · have := hf.2.1 j h
      omega
    · omega
  refine List.mem_map.mpr ⟨_, (mem_columns _ _).mpr (prof_remove n j 1 f hf hj top ha), ?_⟩
  unfold decodeA
  rw [image_ones f j 1 hj hz, leftInverse, Nat.mul_one, restore f j 1 ha]
  simp [j]

/-- A frequent part of bounded size j permits many different numbers
of copies to be changed to ones. The extra label records j. -/
private theorem familyC (n K L j : Nat) (f : P) (hf : Profile n f) (hz : f 1 = 0)
    (hj : 1 < j) (hj' : j < L) (top : j ≤ n) (ha : L*K ≤ f j) :
    Represented ((grid (columns n) L).map decodeC) (L*K) f := by
  intro t ht
  have hle : t ≤ f j := by omega
  let g := insertOnes (j*t) (removeCopies f j t)
  have mem : g ∈ columns n := (mem_columns _ _).mpr (prof_remove n j t f hf hj top hle)
  refine List.mem_map.mpr ⟨(g, j), (grid_mem _ _ _ _).mpr ⟨mem, hj'⟩, ?_⟩
  dsimp only [decodeC, g]
  rw [image_ones f j t hj hz, leftInverse, Nat.mul_div_cancel_left t (by omega)]
  rw [restore f j t hle]


private def decodeB (y : P × Nat) : P × Nat :=
  let g := y.1
  let r := y.2 + 2
  let j := g 1 + r * g r
  (addCopies (put r 0 (deleteOnes (g 1) g)) j 1, g r)

/-- A part j is large and a small part r is absent. Turn one j into
t parts of size r and j-r*t ones. Given r, the multiplicity at r returns
t, and the total weight in the two affected small sizes returns j. -/
private theorem familyB (n K j r : Nat) (f : P) (hf : Profile n f) (hz : f 1 = 0)
    (hr : 2 ≤ r) (hr' : r < K+2) (missing : f r = 0)
    (gap : (K+1)*(K*K) + (K+2) ≤ j) (ha : 0 < f j) :
    Represented ((grid (columns n) K).map decodeB) (K*K) f := by
  intro t ht
  have top : j ≤ n := by
    by_cases h : n < j
    · have := hf.2.1 j h
      omega
    · omega
  have cap : r*t ≤ j :=
    Nat.le_trans (Nat.mul_le_mul (by omega : r ≤ K+1) (Nat.le_of_lt ht)) (by omega)
  let h := removeCopies f j 1
  have hr0 : h r = 0 := by simp [h, removeCopies, put, show r ≠ j by omega, missing]
  let u := j - r*t
  let g := insertOnes u (put r t h)
  have hg : Profile n g := by
    refine ⟨?_,?_,?_⟩
    · simp [g, insertOnes, put, h, removeCopies, show 0 ≠ j by omega,
        show 0 ≠ r by omega, hf.1]
    · intro i hi
      simp [g, insertOnes, put, h, removeCopies, show i ≠ j by omega,
        show i ≠ 1 by omega, show i ≠ r by omega, hf.2.1 i hi]
    · have he : weight n h + j = n := by
        have e := remove_weight n j 1 f (by omega) top ha
        rw [hf.2.2, Nat.mul_one] at e
        exact e
      have hw := change_weight n r t h (by omega) (by omega)
      rw [hr0, Nat.mul_zero, Nat.add_zero] at hw
      unfold g
      rw [weight_insert _ _ _ (by omega), hw]
      omega
  have mem : g ∈ columns n := (mem_columns _ _).mpr hg
  refine List.mem_map.mpr ⟨(g, r-2), (grid_mem _ _ _ _).mpr ⟨mem, by omega⟩, ?_⟩
  have gs : g 1 = u := by
    simp [g, insertOnes, put, h, removeCopies, show 1 ≠ r by omega,
      show 1 ≠ j by omega, hz]
  have gr : g r = t := by simp [g, insertOnes, put, show r ≠ 1 by omega]
  have hg' : put r 0 (deleteOnes u g) = h := by
    unfold g
    rw [leftInverse]
    funext i
    by_cases e : i = r <;> simp [put, e, hr0]
  dsimp only [decodeB]
  rw [Nat.sub_add_cancel hr, gs, gr, show u + r*t = j by omega, hg']
  exact congrArg (fun a => (a,t)) (restore f j 1 ha)

private theorem weight_bound (f : P) (n L b : Nat)
    (lim : ∀ i, L ≤ i → f i = 0)
    (small : ∀ i, i < L → f i ≤ b) :
    weight n f ≤ L * (L * b) := by
  have aux : ∀ m, weight m f ≤ min m L * (L*b) := by
    intro m
    induction m with
    | zero => simp [weight, total]
    | succ m ih =>
      rw [wstep]
      by_cases e : m+1 < L
      · rw [Nat.min_eq_left (by omega)] at ih
        rw [Nat.min_eq_left (by omega), Nat.succ_mul m (L*b)]
        exact Nat.add_le_add ih (Nat.mul_le_mul (Nat.le_of_lt e) (small _ e))
      · rw [lim _ (by omega), Nat.mul_zero, Nat.add_zero]
        exact Nat.le_trans ih (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans (aux n) (Nat.mul_le_mul_right _ (by omega))

def cutoff (K : Nat) := (K+1)*(K*K) + (K+2)

def bound (K : Nat) :=
  let L := cutoff K
  L * (L * (L*K)) + 1

def noOnes (f : Nat → Nat) : Bool := decide (f 1 = 0)

/-- Every sufficiently large partition with no singleton parts belongs
to at least one of the three families. -/
theorem noOnes_bound (n K : Nat) (hk : 0 < K) (hn : bound K ≤ n) :
    K * ((columns n).filter noOnes).length ≤ 3 * p n := by
  let L := cutoff K
  have hl : 0 < L := by unfold L cutoff; omega
  let A := (columns n).map decodeA
  let B := (grid (columns n) K).map decodeB
  let C := (grid (columns n) L).map decodeC
  apply budgets _ ((columns_nd n).sublist List.filter_sublist) K L (p n) hk hl A B C
    (by simp [A, p]) (by simp [B, p, grid_len]) (by simp [C, p, grid_len])
  intro f hf
  obtain ⟨mem, empt⟩ := List.mem_filter.mp hf
  have hp := (mem_columns _ _).mp mem
  have hz : f 1 = 0 := of_decide_eq_true empt
  by_cases missing : ∃ r, 2 ≤ r ∧ r < K+2 ∧ f r = 0
  · obtain ⟨r, hr, hr', miss⟩ := missing
    by_cases large : ∃ j, L ≤ j ∧ 0 < f j
    · obtain ⟨j, hj, ha⟩ := large
      exact Or.inr (Or.inl (familyB n K j r f hp hz hr hr' miss hj ha))
    · have lim : ∀ i, L ≤ i → f i = 0 := by
        intro i hi
        by_cases e : f i = 0
        · exact e
        · exact False.elim (large ⟨i, hi, by omega⟩)
      by_cases freq : ∃ j, j < L ∧ L*K < f j
      · obtain ⟨j,hj,ha⟩ := freq
        have jlo : 1 < j := by
          have ne0 : j ≠ 0 := by intro e; rw [e, hp.1] at ha; omega
          have ne1 : j ≠ 1 := by intro e; rw [e, hz] at ha; omega
          omega
        have jhi : j ≤ n := by
          by_cases e : n < j
          · have := hp.2.1 j e
            omega
          · omega
        exact Or.inr (Or.inr (familyC n K L j f hp hz jlo hj jhi (by omega)))
      · have small : ∀ i, i < L → f i ≤ L*K := by
          intro i hi
          by_cases e : f i ≤ L*K
          · exact e
          · exact False.elim (freq ⟨i,hi,by omega⟩)
        have he := weight_bound f n L (L*K) lim small
        rw [hp.2.2] at he
        change L * (L * (L*K)) + 1 ≤ n at hn
        omega
  · left
    apply familyA n K f hp hz
    intro j hj hj'
    by_cases e : f j = 0
    · exact False.elim (missing ⟨j, hj, hj', e⟩)
    · omega

theorem splitOnes (xs : List P) :
    (xs.filter noOnes).length + (xs.filter (atLeast 1)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    simp only [List.filter_cons, noOnes, atLeast, decide_eq_true_eq, List.length_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- The proportion with no singleton parts is at most 1/k, eventually.
This follows without any asymptotic estimate for the partition function. -/
theorem eventual (k : Nat) (hk : 0 < k) :
    ∃ B : Nat, ∀ n : Nat, B ≤ n → k * p n ≤ k * p (n-1) + p n := by
  refine ⟨bound (3*k), ?_⟩
  intro n hn
  have hp : 0 < n := by unfold bound at hn; dsimp only at hn; omega
  have le := noOnes_bound n (3*k) (by omega) hn
  rw [Nat.mul_assoc] at le
  have loss := Nat.le_of_mul_le_mul_left le (by decide : 0 < 3)
  have he := splitOnes (columns n)
  rw [atLeast_count n 1 hp (by omega)] at he
  change _ + _ = p n at he
  have hm := congrArg (fun t => k*t) he
  dsimp only at hm
  rw [Nat.mul_add] at hm
  omega

end OPAC038.NoOnes
