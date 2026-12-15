import Singletons

/-!
# Exact sign-row count

The sign on a profile f of size n is negative precisely when
n - parts n f is odd. Scan k = 1,...,n for the first place where
there are two k's or an odd number of 2k's. If the latter count
is odd, split a 2k. Otherwise merge two k's. Earlier tests see
at most the parity of the changed count of k's. Hence the pivot
is preserved, making this a sign-reversing involution off its
fixed set. The fixed profiles are the partitions into distinct odd parts.
-/

namespace OPAC038.SignRow
open OPAC038.Singletons

def signNeg (n : Nat) (f : Nat → Nat) : Bool :=
  decide ((n - parts n f) % 2 = 1)

def Move (f : Nat → Nat) (k : Nat) : Prop :=
  0 < k ∧ (2 ≤ f k ∨ f (2*k) % 2 = 1)

instance (f : Nat → Nat) (k : Nat) : Decidable (Move f k) := by
  unfold Move
  infer_instance

def First (f : Nat → Nat) (k : Nat) : Prop :=
  Move f k ∧ ∀ j, j < k → ¬ Move f j

def pivot (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if pivot f n = 0 then (if Move f (n+1) then n+1 else 0)
    else pivot f n

theorem pivot_spec (f : Nat → Nat) (n : Nat) :
    (pivot f n = 0 ∧ ∀ j, j ≤ n → ¬ Move f j) ∨
    (First f (pivot f n) ∧ pivot f n ≤ n) := by
  induction n with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    intro j hj hm
    have := hm.1
    omega
  | succ n ih =>
    rw [pivot]
    rcases ih with ⟨hp, hnone⟩ | ⟨hp, hle⟩
    · rw [if_pos hp]
      by_cases hm : Move f (n+1)
      · rw [if_pos hm]
        right
        exact ⟨⟨hm, fun j hj => hnone j (by omega)⟩, Nat.le_refl _⟩
      · rw [if_neg hm]
        left
        refine ⟨rfl, ?_⟩
        intro j hj
        by_cases he : j = n + 1
        · simpa [he] using hm
        · exact hnone j (by omega)
    · rw [if_neg (Nat.ne_of_gt hp.1.1)]
      exact Or.inr ⟨hp, by omega⟩

theorem pivot_first {f : Nat → Nat} {k n : Nat} (h : First f k) (hle : k ≤ n) :
    pivot f n = k := by
  rcases pivot_spec f n with ⟨_, hnone⟩ | ⟨hfirst, _⟩
  · exact False.elim (hnone k hle h.1)
  · have h₁ : ¬ pivot f n < k := fun lt => h.2 _ lt hfirst.1
    have h₂ : ¬ k < pivot f n := fun lt => hfirst.2 _ lt h.1
    omega

def change (f : Nat → Nat) (k i : Nat) : Nat :=
  if i = k then (if f (2*k) % 2 = 1 then f k + 2 else f k - 2)
  else if i = 2*k then (if f (2*k) % 2 = 1 then f i - 1 else f i + 1)
  else f i

theorem unchanged {f : Nat → Nat} {k i : Nat} (ha : i ≠ k) (hb : i ≠ 2*k) :
    change f k i = f i := by
  simp [change, ha, hb]

theorem change_pair {f : Nat → Nat} {k : Nat} (h : Move f k) :
    (f (2*k) % 2 = 1 ∧ change f k k = f k + 2 ∧ change f k (2*k) + 1 = f (2*k)) ∨
    (f (2*k) % 2 = 0 ∧ change f k k + 2 = f k ∧ change f k (2*k) = f (2*k) + 1) := by
  obtain ⟨hpos, hm⟩ := h
  have hne : 2*k ≠ k := by omega
  by_cases ho : f (2*k) % 2 = 1
  · left
    simp [change, hne, ho]
    omega
  · right
    simp [change, hne, ho]
    omega

theorem first_change {f : Nat → Nat} {k : Nat} (h : First f k) :
    First (change f k) k := by
  have hp := h.1.1
  have hc := change_pair h.1
  constructor
  · unfold Move
    omega
  · intro j hj hm
    apply h.2 j hj
    obtain ⟨hpos, hm⟩ := hm
    refine ⟨hpos, ?_⟩
    rw [unchanged (by omega : j ≠ k) (by omega)] at hm
    by_cases he : 2*j = k
    · rw [he] at hm ⊢
      omega
    · rw [unchanged he (by omega)] at hm
      exact hm

theorem change_twice {f : Nat → Nat} {k : Nat} (h : First f k) :
    change (change f k) k = f := by
  have hc := change_pair h.1
  have hd := change_pair (first_change h).1
  funext i
  by_cases hi : i = k
  · subst i
    omega
  by_cases hj : i = 2*k
  · subst i
    omega
  rw [unchanged hi hj, unchanged hi hj]

theorem move_bound {f : Nat → Nat} {k n : Nat} (hf : Profile n f) (h : Move f k) :
    2*k ≤ n := by
  obtain ⟨_, hs, hw⟩ := hf
  obtain ⟨hpos, hm⟩ := h
  by_cases he : 2*k ≤ n
  · exact he
  have hzero := hs (2*k) (by omega)
  have htwo : 2 ≤ f k := by omega
  have hk : k ≤ n := by
    by_cases hbig : k ≤ n
    · exact hbig
    have := hs k (by omega)
    omega
  have ht : k * f k ≤ weight n f := total_ge n (fun i => i * f i) k hpos hk
  have hc := Nat.mul_le_mul_left k htwo
  omega

private def pulse (k a i : Nat) : Nat := if i = k then a else 0

private theorem pulse_sum (k a n : Nat) (hk : 0 < k) :
    total n (pulse k a) = if k ≤ n then a else 0 := by
  induction n with
  | zero => simp [total, show ¬ k ≤ 0 by omega]
  | succ n ih =>
    rw [total, ih]
    unfold pulse
    split <;> split <;> split <;> omega

private theorem balance (n k : Nat) (hk : 0 < k) (hn : 2*k ≤ n)
    (a b : Nat → Nat) (he : ∀ i, i ≠ k → i ≠ 2*k → a i = b i) :
    total n a + b k + b (2*k) = total n b + a k + a (2*k) := by
  have eq : (fun i => a i + pulse k (b k) i + pulse (2*k) (b (2*k)) i)
          = (fun i => b i + pulse k (a k) i + pulse (2*k) (a (2*k)) i) := by
    funext i
    by_cases hi : i = k
    · subst i
      simp [pulse, show k ≠ 2*k by omega, Nat.add_comm]
    by_cases hj : i = 2*k
    · subst i
      simp [pulse, show 2*k ≠ k by omega, Nat.add_comm]
    simp [pulse, hi, hj, he i hi hj]
  have ht := congrArg (total n) eq
  simp only [total_add, pulse_sum _ _ _ hk, pulse_sum _ _ _ (by omega : 0 < 2*k),
    if_pos (show k ≤ n by omega), if_pos hn] at ht
  exact ht

theorem change_profile {f : Nat → Nat} {n k : Nat} (hf : Profile n f) (h : Move f k) :
    Profile n (change f k) := by
  have hk := h.1
  have hn := move_bound hf h
  refine ⟨?_, ?_, ?_⟩
  · rw [unchanged (by omega : 0 ≠ k) (by omega)]
    exact hf.1
  · intro i hi
    rw [unchanged (by omega : i ≠ k) (by omega)]
    exact hf.2.1 i hi
  · have ht := balance n k hk hn (fun i => i * change f k i) (fun i => i * f i)
      (fun _ ha hb => congrArg _ (unchanged ha hb))
    change weight n (change f k) + k * f k + 2*k * f (2*k) =
      weight n f + k * change f k k + 2*k * change f k (2*k) at ht
    rw [hf.2.2] at ht
    rcases change_pair h with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
    · rw [ha, ← hb, Nat.mul_add, Nat.mul_add, Nat.mul_one] at ht
      omega
    · rw [← ha, hb, Nat.mul_add, Nat.mul_add, Nat.mul_one] at ht
      omega

theorem change_parts {f : Nat → Nat} {n k : Nat} (hf : Profile n f) (h : Move f k) :
    parts n (change f k) + 1 = parts n f ∨ parts n (change f k) = parts n f + 1 := by
  have ht := balance n k h.1 (move_bound hf h) (change f k) f
    (fun _ ha hb => unchanged ha hb)
  have hc := change_pair h
  unfold parts
  omega

theorem parts_le_weight (n : Nat) (f : Nat → Nat) :
    parts n f ≤ weight n f := by
  unfold parts weight
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    have ht := Nat.mul_le_mul_right (f (n+1)) (show 1 ≤ n+1 by omega)
    omega

/-- Every positive size has multiplicity at most one, and even sizes are absent. -/
def DistinctOdd (f : Nat → Nat) : Prop :=
  ∀ i, 0 < i → f i ≤ 1 ∧ f (2*i) = 0

theorem pivot_zero_iff {n : Nat} {f : Nat → Nat} (hf : Profile n f) :
    pivot f n = 0 ↔ DistinctOdd f := by
  constructor
  · intro hp
    have hnone : ∀ k, ¬ Move f k := by
      intro k hk
      have hb := move_bound hf hk
      rcases pivot_spec f n with ⟨_, hnone⟩ | ⟨hfirst, _⟩
      · exact hnone k (by omega) hk
      · have := hfirst.1.1
        omega
    intro i hi
    have ha := hnone i
    have hb := hnone (2*i)
    unfold Move at ha hb
    omega
  · intro hd
    rcases pivot_spec f n with ⟨hp, _⟩ | ⟨hfirst, _⟩
    · exact hp
    · have hm := hfirst.1
      have he := hd _ hm.1
      unfold Move at hm
      omega

theorem distinct_parity {f : Nat → Nat} (hd : DistinctOdd f) (n : Nat) :
    weight n f % 2 = parts n f % 2 := by
  unfold parts weight
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    have he := hd (n+1) (by omega)
    by_cases hz : f (n+1) = 0
    · simp only [hz, Nat.mul_zero, Nat.add_zero]
      exact ih
    · have ho : (n+1) % 2 = 1 := by
        by_cases ht : (n+1) % 2 = 1
        · exact ht
        have ha := (hd ((n+1)/2) (by omega)).2
        rw [show 2*((n+1)/2) = n+1 by omega] at ha
        contradiction
      rw [show f (n+1) = 1 by omega, Nat.mul_one]
      omega

theorem fixed_sign {n : Nat} {f : Nat → Nat} (hf : Profile n f) (hz : pivot f n = 0) :
    signNeg n f = false := by
  have hp := distinct_parity ((pivot_zero_iff hf).mp hz) n
  rw [hf.2.2] at hp
  unfold signNeg
  simp
  omega

def flip (n : Nat) (f : Nat → Nat) : Nat → Nat :=
  if pivot f n = 0 then f else change f (pivot f n)

theorem flip_nonfixed {n : Nat} {f : Nat → Nat} (hf : Profile n f) (hp : pivot f n ≠ 0) :
    Profile n (flip n f) ∧ flip n (flip n f) = f ∧
    pivot (flip n f) n ≠ 0 ∧ signNeg n (flip n f) = !(signNeg n f) := by
  rcases pivot_spec f n with ⟨hz, _⟩ | ⟨h, hle⟩
  · exact False.elim (hp hz)
  have hc := change_profile hf h.1
  have hp' := pivot_first (first_change h) hle
  have hf' : flip n f = change f (pivot f n) := by rw [flip, if_neg hp]
  rw [hf']
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [flip, hp', if_neg hp]
    exact change_twice h
  · rw [hp']
    exact hp
  · have hb := change_parts hf h.1
    have ha := parts_le_weight n f
    have hd := parts_le_weight n (change f (pivot f n))
    rw [hf.2.2] at ha
    rw [hc.2.2] at hd
    unfold signNeg
    by_cases ho : (n - parts n f) % 2 = 1
    · simp [ho]
      omega
    · simp [ho]
      omega

theorem flip_involution {n : Nat} {f : Nat → Nat} (hf : Profile n f) :
    Profile n (flip n f) ∧ flip n (flip n f) = f := by
  by_cases hp : pivot f n = 0
  · have he : flip n f = f := by simp [flip, hp]
    simp [he, hf]
  · obtain ⟨ha, hb, _⟩ := flip_nonfixed hf hp
    exact ⟨ha, hb⟩

def movedPos (n : Nat) (f : Nat → Nat) : Bool :=
  (!signNeg n f) && decide (pivot f n ≠ 0)

def distinctOdd (n : Nat) (f : Nat → Nat) : Bool :=
  decide (pivot f n = 0)

theorem distinctOdd_iff {n : Nat} {f : Nat → Nat} (hf : Profile n f) :
    distinctOdd n f = true ↔ DistinctOdd f := by
  simp [distinctOdd, pivot_zero_iff hf]

theorem count_split (n : Nat) (xs : List (Nat → Nat)) (sound : ∀ f ∈ xs, Profile n f) :
    (xs.filter (signNeg n)).length + (xs.filter (movedPos n)).length +
      (xs.filter (distinctOdd n)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    specialize ih (fun g hg => sound g (List.mem_cons_of_mem _ hg))
    have hf := sound f (by simp)
    by_cases hp : pivot f n = 0
    · have hn := fixed_sign hf hp
      have ha : movedPos n f = false := by simp [movedPos, hp]
      have hb : distinctOdd n f = true := by simp [distinctOdd, hp]
      simp [List.filter_cons, hn, ha, hb]
      omega
    · have hb : distinctOdd n f = false := by simp [distinctOdd, hp]
      cases hn : signNeg n f with
      | false =>
        have ha : movedPos n f = true := by simp [movedPos, hp, hn]
        simp [List.filter_cons, hn, ha, hb]
        omega
      | true =>
        have ha : movedPos n f = false := by simp [movedPos, hp, hn]
        simp [List.filter_cons, hn, ha, hb]
        omega

theorem count_paired (n : Nat) (xs : List (Nat → Nat)) (nd : xs.Nodup)
    (spec : ∀ f, f ∈ xs ↔ Profile n f) :
    (xs.filter (signNeg n)).length = (xs.filter (movedPos n)).length := by
  have hm : ((xs.filter (signNeg n)).map (flip n)).Nodup := by
    apply mapND _ _ (nd.sublist List.filter_sublist)
    intro f hfa g hga he
    have hf := (spec f).mp (List.mem_filter.mp hfa).1
    have hg := (spec g).mp (List.mem_filter.mp hga).1
    have hc := congrArg (flip n) he
    rw [(flip_involution hf).2, (flip_involution hg).2] at hc
    exact hc
  have hn : (xs.filter (movedPos n)).Nodup := nd.sublist List.filter_sublist
  rw [← List.length_map (flip n)]
  apply sameLength _ _ hm hn
  intro g
  constructor
  · intro hg
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hg
    subst g
    obtain ⟨hmem, hs⟩ := List.mem_filter.mp hf
    have hprofile := (spec f).mp hmem
    have hp : pivot f n ≠ 0 := by
      intro hz
      rw [fixed_sign hprofile hz] at hs
      contradiction
    obtain ⟨ht, _, hu, hv⟩ := flip_nonfixed hprofile hp
    apply List.mem_filter.mpr
    exact ⟨(spec _).mpr ht, by simp [movedPos, hu, hv, hs]⟩
  · intro hg
    obtain ⟨hmem, hs⟩ := List.mem_filter.mp hg
    simp [movedPos] at hs
    obtain ⟨ht, hback, _, hv⟩ := flip_nonfixed ((spec g).mp hmem) hs.2
    apply List.mem_map.mpr
    refine ⟨flip n g, List.mem_filter.mpr ⟨(spec _).mpr ht, ?_⟩, hback⟩
    simp [hv, hs.1]

/-- Twice the number of negative sign entries plus the number of partitions
into distinct odd parts equals the total number of classes. -/
theorem sign_count_exact (n : Nat) (xs : List (Nat → Nat)) (nd : xs.Nodup)
    (spec : ∀ f, f ∈ xs ↔ Profile n f) :
    2 * (xs.filter (signNeg n)).length + (xs.filter (distinctOdd n)).length = xs.length := by
  have h := count_split n xs (fun f hf => (spec f).mp hf)
  have he := count_paired n xs nd spec
  omega

theorem sign_le_half (n : Nat) (xs : List (Nat → Nat)) (nd : xs.Nodup)
    (spec : ∀ f, f ∈ xs ↔ Profile n f) :
    2 * (xs.filter (signNeg n)).length ≤ xs.length := by
  have h := sign_count_exact n xs nd spec
  omega

/-- Concrete sign-row identity using the verified enumerator. -/
theorem sign_count_columns (n : Nat) :
    2 * ((columns n).filter (signNeg n)).length +
      ((columns n).filter (distinctOdd n)).length = p n :=
  sign_count_exact n (columns n) (columns_nd n) (mem_columns n)

private theorem weight_pulse (n k : Nat) (hk : 0 < k) (hle : k ≤ n) :
    weight n (pulse k 1) = k := by
  have eq : (fun i => i * pulse k 1 i) = pulse k k := by
    funext i
    by_cases he : i = k
    · simp [pulse, he]
    · simp [pulse, he]
  unfold weight
  rw [eq, pulse_sum _ _ _ hk, if_pos hle]

private theorem weight_add (n : Nat) (f g : Nat → Nat) :
    weight n (fun i => f i + g i) = weight n f + weight n g := by
  unfold weight
  simp only [Nat.mul_add]
  exact total_add n (fun i => i*f i) (fun i => i*g i)

/-- For odd n use (n). For even n at least four use (n-1,1). -/
theorem distinctOdd_exists (n : Nat) (hn : 3 ≤ n) :
    ∃ f, Profile n f ∧ DistinctOdd f := by
  by_cases ho : n % 2 = 1
  · refine ⟨pulse n 1, ⟨?_, ?_, weight_pulse n n (by omega) (by omega)⟩, ?_⟩
    · simp [pulse, show 0 ≠ n by omega]
    · intro i hi
      simp [pulse, show i ≠ n by omega]
    · intro i hi
      unfold pulse
      split <;> split <;> omega
  · refine ⟨fun i => pulse 1 1 i + pulse (n-1) 1 i, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [pulse, show 0 ≠ n-1 by omega]
    · intro i hi
      simp [pulse, show i ≠ 1 by omega, show i ≠ n-1 by omega]
    · rw [weight_add, weight_pulse n 1 (by omega) (by omega),
        weight_pulse n (n-1) (by omega) (by omega)]
      omega
    · intro i hi
      simp only [pulse]
      split <;> split <;> split <;> split <;> omega

/-- The sign character is strictly below one half in every degree at least three. -/
theorem sign_lt_half (n : Nat) (hn : 3 ≤ n) :
    2 * ((columns n).filter (signNeg n)).length < p n := by
  obtain ⟨f, hf, hd⟩ := distinctOdd_exists n hn
  have hm : f ∈ (columns n).filter (distinctOdd n) :=
    List.mem_filter.mpr ⟨(mem_columns n _).mpr hf, (distinctOdd_iff hf).mpr hd⟩
  have hp := List.length_pos_of_mem hm
  have he := sign_count_columns n
  omega

end OPAC038.SignRow
