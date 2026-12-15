import Moment

/-!
# Euler's exact recurrence for the partition function

Mark a cycle by choosing its size i, its occurrence number a between
1 and the multiplicity of i, and one of its i positions. The total number
of choices in a profile of weight n is n. Group the marks by j = i*a.
For any divisor i of j, deleting a copies of i gives a partition of n-j.
The proof below implements both counts as exchanges of finite sums and
a bijection of multiplicity profiles.
-/

namespace OPAC038.Euler
open Singletons Moment

private abbrev P := Nat → Nat

private theorem tstep (n : Nat) (f : P) : total (n+1) f = total n f + f (n+1) := rfl

private theorem agree (n : Nat) {f g : P}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, tstep n g, ih (fun i hi hj => h i hi (by omega)),
      h (n+1) (by omega) (by omega)]

private theorem extend (m n : Nat) (f : P)
    (z : ∀ i, m < i → f i = 0) (hm : m ≤ n) : total n f = total m f := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    rw [this]
  | succ n ih =>
    by_cases he : m = n+1
    · rw [he]
    · rw [total, z _ (by omega), Nat.add_zero]
      exact ih (by omega)

private theorem zeroSum (n : Nat) (f : P) (z : ∀ i, 0 < i → i ≤ n → f i = 0) :
    total n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, z _ (by omega) (by omega), Nat.add_zero]
    exact ih (fun i hi hj => z i hi (by omega))

private theorem pointMass (n i a : Nat) (hi : 0 < i) (hn : i ≤ n) :
    total n (fun j => if j = i then a else 0) = a := by
  rw [extend i n _ (fun j h => if_neg (by omega)) hn]
  cases i with
  | zero => omega
  | succ i =>
    rw [total, if_pos rfl, zeroSum i _ (fun j _ hj => if_neg (by omega)), Nat.zero_add]

private theorem totals_swap (m n : Nat) (F : Nat → Nat → Nat) :
    total m (fun i => total n (F i)) = total n (fun j => total m (fun i => F i j)) := by
  induction m with
  | zero =>
    exact (zeroSum n _ (fun _ _ _ => rfl)).symm
  | succ m ih =>
    rw [total, ih]
    exact (total_add n (fun j => total m (fun i => F i j)) (F (m+1))).symm

private theorem total_scale (n c : Nat) (f : P) :
    total n (fun i => f i * c) = total n f * c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, tstep n f, ih, Nat.add_mul]

private def copies (f : P) (i a : Nat) : P := put i (f i + a) f
private def remove (g : P) (i a : Nat) : P := put i (g i - a) g

private theorem undo (f : P) (i a : Nat) : remove (copies f i a) i a = f := by
  funext k
  by_cases e : k = i <;> simp [copies, remove, put, e]

private theorem redo (g : P) (i a : Nat) (ha : a ≤ g i) :
    copies (remove g i a) i a = g := by
  funext k
  by_cases e : k = i <;> simp [copies, remove, put, e, Nat.sub_add_cancel ha]

private theorem weight_copies (n i a : Nat) (f : P) (hi : 0 < i) (hi' : i ≤ n) :
    weight n (copies f i a) = weight n f + i*a := by
  unfold weight
  have he : total n (fun j => j * copies f i a j) =
      total n (fun j => j*f j + (if j = i then i*a else 0)) := by
    apply agree
    intro j _ _
    by_cases e : j = i <;> simp [copies, put, e, Nat.mul_add]
  rw [he, total_add n (fun j => j*f j) (fun j => if j = i then i*a else 0),
    pointMass n i (i*a) hi hi']

private theorem wt_extend (m n : Nat) (f : P)
    (h : ∀ r, m < r → f r = 0) (le : m ≤ n) :
    weight n f = weight m f := by
  apply extend m n _ _ le
  intro r hr
  simp [h r hr]

private theorem wt_support (n m : Nat) (f : P)
    (h : ∀ r, n < r → f r = 0) (wt : weight n f = m) :
    ∀ r, m < r → f r = 0 := by
  intro r hr
  by_cases le : r ≤ n
  · have bound : r*f r ≤ m := by
      rw [← wt]
      exact total_ge n (fun j => j*f j) r (by omega) le
    cases he : f r with
    | zero => rfl
    | succ a => rw [he, Nat.mul_succ] at bound; omega
  · exact h r (by omega)

private theorem copies_iff (n i j a : Nat) (hi : 0 < i) (hi' : i ≤ n)
    (hj : j ≤ n) (ha : i*a = j) (g : P) :
    (Profile n g ∧ j ≤ i*g i) ↔ ∃ f, Profile (n-j) f ∧ copies f i a = g := by
  constructor
  · rintro ⟨hg, ht⟩
    have le : a ≤ g i := Nat.le_of_mul_le_mul_left (ha.symm ▸ ht) hi
    have hz : ∀ r, n < r → remove g i a r = 0 := by
      intro r hr
      simp [remove, put, show r ≠ i by omega, hg.2.1 r hr]
    have hw := weight_copies n i a (remove g i a) hi hi'
    rw [redo _ _ _ le, hg.2.2, ha] at hw
    have e : weight n (remove g i a) = n-j := by omega
    have hs := wt_support _ _ _ hz e
    refine ⟨remove g i a, ⟨?_, hs, ?_⟩, redo _ _ _ le⟩
    · simp [remove, put, show 0 ≠ i by omega, hg.1]
    · exact (wt_extend _ _ _ hs (by omega : n-j ≤ n)).symm.trans e
  · rintro ⟨f, hf, e⟩
    subst g
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simp [copies, put, show 0 ≠ i by omega, hf.1]
    · intro r hr
      simp [copies, put, show r ≠ i by omega, hf.2.1 r (by omega)]
    · rw [weight_copies _ _ _ _ hi hi', wt_extend (n-j) n f hf.2.1 (by omega),
        hf.2.2, ha, Nat.sub_add_cancel hj]
    · simp only [copies, put, if_true, Nat.mul_add, ha]
      omega

/-- Fixing the size of a distinguished part and its occurrence number. -/
theorem marked_count (n i j : Nat) (hi : 0 < i) (hi' : i ≤ j) (hj : j ≤ n)
    (d : j % i = 0) :
    ((columns n).filter (fun g => decide (j ≤ i*g i))).length = p (n-j) := by
  let a := j / i
  have ha : i*a = j := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero d)
  let ys := (columns (n-j)).map (fun f => copies f i a)
  have nd : ys.Nodup := by
    apply mapND _ _ (columns_nd _)
    intro f _ g _ e
    simpa only [undo] using congrArg (fun x => remove x i a) e
  have len : ys.length = p (n-j) := List.length_map _
  rw [← len]
  apply sameLength _ _ ((columns_nd n).sublist List.filter_sublist) nd
  intro g
  simp only [ys, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_columns]
  exact copies_iff n i j a hi (by omega) hj ha g


/-- Marks with given size i and cumulative weight j. -/
private def marks (i m j : Nat) : Nat :=
  if j % i = 0 then (if j ≤ i*m then i else 0) else 0

private theorem marks_step (i m j : Nat) (hi : 0 < i) :
    marks i (m+1) j = marks i m j + (if j = i*(m+1) then i else 0) := by
  by_cases e : j = i*(m+1)
  · have d : j % i = 0 := Nat.mod_eq_zero_of_dvd ⟨m+1,e⟩
    have h : ¬ j ≤ i*m := by rw [e, Nat.mul_succ]; omega
    simp only [marks, if_pos d, if_pos e, if_neg h, Nat.zero_add]
    simp [e]
  · have eq : (j ≤ i*(m+1) ∧ j % i = 0) ↔ (j ≤ i*m ∧ j % i = 0) := by
      constructor
      · rintro ⟨hle,hd⟩
        obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero hd
        have lt : i*a < i*(m+1) := ha ▸ Nat.lt_of_le_of_ne hle e
        have aux := Nat.lt_of_mul_lt_mul_left lt
        exact ⟨ha.symm ▸ Nat.mul_le_mul_left i (Nat.le_of_lt_succ aux),hd⟩
      · rintro ⟨hle,hd⟩
        exact ⟨by rw [Nat.mul_succ]; omega,hd⟩
    by_cases d : j % i = 0
    · simp only [d, and_true] at eq
      simp only [marks, if_pos d, eq, if_neg e, Nat.add_zero]
    · simp [marks, d, e]

private theorem marks_sum (n i m : Nat) (hi : 0 < i) (hm : i*m ≤ n) :
    total n (marks i m) = i*m := by
  induction m with
  | zero =>
    rw [Nat.mul_zero]
    apply zeroSum
    intro j hj _
    simp [marks, Nat.ne_of_gt hj]
  | succ m ih =>
    have step : total n (marks i (m+1)) =
        total n (fun j => marks i m j + (if j = i*(m+1) then i else 0)) := by
      apply agree
      intro j _ _
      exact marks_step i m j hi
    rw [step, total_add, pointMass n _ _ (Nat.mul_pos hi (by omega)) hm]
    rw [Nat.mul_succ] at hm ⊢
    rw [ih (by omega)]

/-- A profile contributes exactly n marks. -/
theorem profile_marks (n : Nat) (f : Nat → Nat) (hf : Profile n f) :
    total n (fun j => total j (fun i => marks i (f i) j)) = n := by
  calc
    _ = total n (fun j => total n (fun i => marks i (f i) j)) := by
      apply agree
      intro j hj hj'
      symm
      apply extend _ _ _ _ hj'
      intro i h
      simp [marks, Nat.mod_eq_of_lt h, Nat.ne_of_gt hj]
    _ = total n (fun i => total n (marks i (f i))) :=
       totals_swap n n (fun j i => marks i (f i) j)
    _ = weight n f := by
      apply agree
      intro i hi hi'
      apply marks_sum n i (f i) hi
      rw [← hf.2.2]
      exact total_ge n (fun r => r*f r) i hi hi'
    _ = n := hf.2.2

private def csum (xs : List P) (F : P → Nat) : Nat := (xs.map F).sum

private theorem csum_congr (xs : List P) {F G : P → Nat}
    (h : ∀ f, f ∈ xs → F f = G f) : csum xs F = csum xs G := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem csum_const (xs : List P) (m : Nat) :
    csum xs (fun _ => m) = m * xs.length := by
  unfold csum
  induction xs with
  | nil => simp
  | cons f xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]
    omega

private theorem csum_filter (xs : List P) (m : Nat) (F : P → Prop)
    [DecidablePred F] :
    csum xs (fun f => if F f then m else 0) =
      m * (xs.filter (fun f => decide (F f))).length := by
  unfold csum
  induction xs with
  | nil => simp
  | cons f xs ih =>
    by_cases h : F f <;>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons, decide_eq_true_eq,
        h, if_true, if_false, List.length_cons, Nat.mul_succ] <;> omega

private theorem csum_total (xs : List P) (n : Nat) (F : P → Nat → Nat) :
    csum xs (fun f => total n (F f)) =
      total n (fun i => csum xs (fun f => F f i)) := by
  induction xs with
  | nil =>
    symm
    apply zeroSum
    intro i _ _
    rfl
  | cons f xs ih =>
    change total n (F f) + csum xs (fun g => total n (F g)) =
      total n (fun i => F f i + csum xs (fun g => F g i))
    rw [ih, total_add n (F f) (fun i => csum xs (fun g => F g i))]

private theorem csum_marks (n i j : Nat) (hi : 0 < i) (hi' : i ≤ j) (hj : j ≤ n) :
    csum (columns n) (fun f => marks i (f i) j) =
      (if j % i = 0 then i else 0) * p (n-j) := by
  by_cases d : j % i = 0
  · simp only [marks, if_pos d]
    rw [csum_filter (columns n) i (fun f => j ≤ i*f i), marked_count n i j hi hi' hj d]
  · simp only [marks, if_neg d, csum_const, Nat.zero_mul]

/-- Euler's recurrence. The equality also holds for n = 0. -/
theorem euler (n : Nat) : n * p n = total n (fun j => sigma j * p (n-j)) := by
  calc
    _ = csum (columns n) (fun _ => n) := (csum_const (columns n) n).symm
    _ = csum (columns n) (fun f => total n (fun j =>
        total j (fun i => marks i (f i) j))) := by
      apply csum_congr
      intro f hf
      exact (profile_marks n f ((mem_columns n f).mp hf)).symm
    _ = total n (fun j => csum (columns n) (fun f =>
        total j (fun i => marks i (f i) j))) :=
      csum_total (columns n) n (fun f j => total j (fun i => marks i (f i) j))
    _ = _ := by
      apply agree
      intro j _ hj
      rw [csum_total (columns n) j (fun f i => marks i (f i) j)]
      unfold sigma
      rw [← total_scale]
      apply agree
      intro i hi hi'
      exact csum_marks n i j hi hi' hj

end OPAC038.Euler
