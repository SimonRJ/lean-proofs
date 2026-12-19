module

public import ChipFiring.Odometer

@[expose] public section

/-!
# The diamond grid

For a terminal sequence and `x, y < m` (where `m = k + 1`), let
`τ(x, y)` be the time of the firing move at site `x - y` that is the
`(min x y + 1)`-th from last at that site.  The diamond grid lemma
(Klivans–Liscio, Lemma 2.6, specialised to the three-chip move) says
that at time `τ(x, y)` there are exactly three chips at site `x - y`
— so the chips fired then are all the chips present — and that `τ` is
strictly antitone in each coordinate: `τ(x + 1, y) < τ(x, y)` and
`τ(x, y + 1) < τ(x, y)` whenever both sides are defined.
-/

namespace ChipFiring

namespace MoveSeq

variable {k : ℕ}

/-- The `j`-th firing at a site (counting from `0`) exists and is unique,
for `j` below the odometer value. -/
private theorem existsUnique_firing (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {s : ℤ} {j : ℕ}
    (hk : j < odometer k s) :
    ∃! t, t < S.T ∧ S.site t = s ∧ S.firings t s = j := by
  have hT : j < S.firings S.T s := by
    rw [S.firings_terminal_eq_odometer hterm]
    exact hk
  have hex : ∃ u, j < S.firings u s := ⟨S.T, hT⟩
  set u := Nat.find hex with hu
  have hu_spec : j < S.firings u s := Nat.find_spec hex
  have hu_le : u ≤ S.T := Nat.find_min' hex hT
  have hu_min : ∀ v, v < u → ¬ j < S.firings v s :=
    fun v hv => Nat.find_min hex hv
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, S.firings_zero] at hu_spec
      omega
    · exact h
  obtain ⟨t, ht⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
  rw [ht] at hu_spec hu_le
  have htT : t < S.T := by omega
  have hprev : S.firings t s ≤ j :=
    Nat.le_of_not_lt (hu_min t (by omega))
  have hsucc := S.firings_succ t s
  have hsite : S.site t = s := by
    by_contra h
    simp [h] at hsucc
    omega
  have hfir : S.firings t s = j := by
    simp [hsite] at hsucc
    omega
  refine ⟨t, ⟨htT, hsite, hfir⟩, ?_⟩
  intro t' ⟨_htT, hsite', hfir'⟩
  rcases lt_trichotomy t' t with h | h | h
  · have := S.firings_lt_of_site_eq hsite' h
    omega
  · exact h
  · have := S.firings_lt_of_site_eq hsite h
    omega

/-- There are at least `min x y + 1` firings at site `x - y` when
`x, y < k + 1`, so the `(min x y + 1)`-th from last firing exists. -/
private theorem min_add_one_le_odometer {x y : ℕ} (hx : x < k + 1)
    (hy : y < k + 1) :
    min x y + 1 ≤ odometer k ((x : ℤ) - y) := by
  -- The base `m - |x - y|` of the square odometer is at least
  -- `min x y + 1`, since `x, y ≤ m - 1`.
  have hbase : min x y + 1 ≤ k + 1 - ((x : ℤ) - y).natAbs := by
    have hcast : (((x : ℤ) - y).natAbs : ℤ) = |(x : ℤ) - y| :=
      Int.natCast_natAbs _
    omega
  unfold odometer
  calc min x y + 1 ≤ (min x y + 1) ^ 2 :=
        Nat.le_self_pow (by norm_num) _
    _ ≤ (k + 1 - ((x : ℤ) - y).natAbs) ^ 2 :=
        Nat.pow_le_pow_left hbase 2

/-- `diamondTime S hterm x y` is the time of the firing move at site
`x - y` that is the `(min x y + 1)`-th from last at that site, for
`x, y < k + 1`; it is `S.T` otherwise. -/
noncomputable def diamondTime (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) (x y : ℕ) : ℕ :=
  if h : x < k + 1 ∧ y < k + 1 then
    Classical.choose (p := fun t => t < S.T ∧ S.site t = (x : ℤ) - y ∧
      S.firings t ((x : ℤ) - y) =
        odometer k ((x : ℤ) - y) - (min x y + 1)) (by
      refine (existsUnique_firing S hterm ?_).exists
      have hbound := min_add_one_le_odometer h.1 h.2
      omega)
  else S.T

private theorem diamondTime_spec (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hx : x < k + 1) (hy : y < k + 1) :
    S.diamondTime hterm x y < S.T ∧
    S.site (S.diamondTime hterm x y) = (x : ℤ) - y ∧
    S.firings (S.diamondTime hterm x y) ((x : ℤ) - y) =
      odometer k ((x : ℤ) - y) - (min x y + 1) := by
  have hex : ∃ t, t < S.T ∧ S.site t = (x : ℤ) - y ∧
      S.firings t ((x : ℤ) - y) =
        odometer k ((x : ℤ) - y) - (min x y + 1) :=
    (existsUnique_firing S hterm (by
      have hbound := min_add_one_le_odometer hx hy
      omega)).exists
  have hspec := Classical.choose_spec hex
  unfold diamondTime
  rw [dite_eq_left ⟨hx, hy⟩]
  exact hspec

theorem diamondTime_lt (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hx : x < k + 1) (hy : y < k + 1) :
    S.diamondTime hterm x y < S.T :=
  (S.diamondTime_spec hterm hx hy).1

theorem diamondTime_site (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hx : x < k + 1) (hy : y < k + 1) :
    S.site (S.diamondTime hterm x y) = (x : ℤ) - y :=
  (S.diamondTime_spec hterm hx hy).2.1

theorem diamondTime_firings (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hx : x < k + 1) (hy : y < k + 1) :
    S.firings (S.diamondTime hterm x y) ((x : ℤ) - y) =
      odometer k ((x : ℤ) - y) - (min x y + 1) :=
  (S.diamondTime_spec hterm hx hy).2.2

/-- If few firings remain at site `x - y + 1` at time `τ(x, y)`, then
`τ(x + 1, y)` has already happened. -/
private theorem diamondTime_succ_left_lt_of_rem_le (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hx : x + 1 < k + 1) (hy : y < k + 1)
    (hrem : odometer k (((x : ℤ) - y) + 1) -
        S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) + 1) ≤
      min (x + 1) y) :
    S.diamondTime hterm (x + 1) y < S.diamondTime hterm x y := by
  have hsite_eq : (((x + 1 : ℕ) : ℤ) - (y : ℤ)) = ((x : ℤ) - y) + 1 := by
    push_cast
    ring
  have hfir_next : S.firings (S.diamondTime hterm (x + 1) y)
        (((x : ℤ) - y) + 1) =
      odometer k (((x : ℤ) - y) + 1) - (min (x + 1) y + 1) := by
    have h := S.diamondTime_firings hterm hx hy
    rw [hsite_eq] at h
    exact h
  have hbound : min (x + 1) y + 1 ≤ odometer k (((x : ℤ) - y) + 1) := by
    have h := min_add_one_le_odometer hx hy
    rw [hsite_eq] at h
    exact h
  have hle_odom := S.firings_le_odometer
    (le_of_lt (S.diamondTime_lt hterm (by omega) hy)) (((x : ℤ) - y) + 1)
  apply S.lt_of_firings_lt (i := ((x : ℤ) - y) + 1)
  omega

/-- If few firings remain at site `x - y - 1` at time `τ(x, y)`, then
`τ(x, y + 1)` has already happened. -/
private theorem diamondTime_succ_right_lt_of_rem_le (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hx : x < k + 1) (hy : y + 1 < k + 1)
    (hrem : odometer k (((x : ℤ) - y) - 1) -
        S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) - 1) ≤
      min x (y + 1)) :
    S.diamondTime hterm x (y + 1) < S.diamondTime hterm x y := by
  have hsite_eq : ((x : ℤ) - ((y + 1 : ℕ) : ℤ)) = ((x : ℤ) - y) - 1 := by
    push_cast
    ring
  have hfir_next : S.firings (S.diamondTime hterm x (y + 1))
        (((x : ℤ) - y) - 1) =
      odometer k (((x : ℤ) - y) - 1) - (min x (y + 1) + 1) := by
    have h := S.diamondTime_firings hterm hx hy
    rw [hsite_eq] at h
    exact h
  have hbound : min x (y + 1) + 1 ≤ odometer k (((x : ℤ) - y) - 1) := by
    have h := min_add_one_le_odometer hx hy
    rw [hsite_eq] at h
    exact h
  have hle_odom := S.firings_le_odometer
    (le_of_lt (S.diamondTime_lt hterm hx (by omega))) (((x : ℤ) - y) - 1)
  apply S.lt_of_firings_lt (i := ((x : ℤ) - y) - 1)
  omega

/-- If `τ(x, y) < τ(x - 1, y)`, then many firings remain at site
`x - y - 1` at time `τ(x, y)`. -/
private theorem pred_left_rem_le (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hxpos : 0 < x) (hx : x < k + 1) (hy : y < k + 1)
    (horder : S.diamondTime hterm x y < S.diamondTime hterm (x - 1) y) :
    min (x - 1) y + 1 ≤ odometer k (((x : ℤ) - y) - 1) -
      S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) - 1) := by
  have hsite_eq : (((x - 1 : ℕ) : ℤ) - (y : ℤ)) = ((x : ℤ) - y) - 1 := by
    have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
    rw [hcast]
    ring
  have hfir_pred : S.firings (S.diamondTime hterm (x - 1) y)
        (((x : ℤ) - y) - 1) =
      odometer k (((x : ℤ) - y) - 1) - (min (x - 1) y + 1) := by
    have h := S.diamondTime_firings hterm (x := x - 1) (y := y)
      (by omega) hy
    rw [hsite_eq] at h
    exact h
  have hbound : min (x - 1) y + 1 ≤ odometer k (((x : ℤ) - y) - 1) := by
    have h := min_add_one_le_odometer (x := x - 1) (y := y) (by omega) hy
    rw [hsite_eq] at h
    exact h
  have hmono := S.firings_mono (le_of_lt horder) (((x : ℤ) - y) - 1)
  omega

/-- If `τ(x, y) < τ(x, y - 1)`, then many firings remain at site
`x - y + 1` at time `τ(x, y)`. -/
private theorem pred_right_rem_le (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hypos : 0 < y) (hx : x < k + 1) (hy : y < k + 1)
    (horder : S.diamondTime hterm x y < S.diamondTime hterm x (y - 1)) :
    min x (y - 1) + 1 ≤ odometer k (((x : ℤ) - y) + 1) -
      S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) + 1) := by
  have hsite_eq : ((x : ℤ) - ((y - 1 : ℕ) : ℤ)) = ((x : ℤ) - y) + 1 := by
    have hcast : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
    rw [hcast]
    ring
  have hfir_pred : S.firings (S.diamondTime hterm x (y - 1))
        (((x : ℤ) - y) + 1) =
      odometer k (((x : ℤ) - y) + 1) - (min x (y - 1) + 1) := by
    have h := S.diamondTime_firings hterm (x := x) (y := y - 1)
      hx (by omega)
    rw [hsite_eq] at h
    exact h
  have hbound : min x (y - 1) + 1 ≤ odometer k (((x : ℤ) - y) + 1) := by
    have h := min_add_one_le_odometer (x := x) (y := y - 1) hx (by omega)
    rw [hsite_eq] at h
    exact h
  have hmono := S.firings_mono (le_of_lt horder) (((x : ℤ) - y) + 1)
  omega

/-- The arithmetic core of the grid lemma: the count equation at
`τ(x, y)`, together with the lower bounds on remaining neighbour
firings coming from the predecessor times, forces the count to be
exactly three and gives the matching upper bounds. -/
private theorem grid_arith {x y A B : ℕ} {c : ℤ}
    (hA : 0 < x → min (x - 1) y + 1 ≤ A)
    (hB : 0 < y → min x (y - 1) + 1 ≤ B)
    (hcount : c = (if x = y then (1 : ℤ) else 2) +
      2 * ((min x y + 1 : ℕ) : ℤ) - (A : ℤ) - (B : ℤ))
    (hthree : 3 ≤ c) :
    c = 3 ∧ A ≤ min x (y + 1) ∧ B ≤ min (x + 1) y := by
  have hA0 : min x y ≤ A := by
    by_cases hx : 0 < x
    · have := hA hx
      omega
    · omega
  have hB0 : min x y ≤ B := by
    by_cases hy : 0 < y
    · have := hB hy
      omega
    · omega
  rcases lt_trichotomy x y with h | h | h
  · have hB1 := hB (by omega)
    rw [ite_eq_right (ne_of_lt h)] at hcount
    exact ⟨by omega, by omega, by omega⟩
  · subst h
    rw [ite_eq_left rfl] at hcount
    exact ⟨by omega, by omega, by omega⟩
  · have hA1 := hA (by omega)
    rw [ite_eq_right (ne_of_gt h)] at hcount
    exact ⟨by omega, by omega, by omega⟩

private theorem diamond_grid_aux (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) (n : ℕ) :
    ∀ x y, x + y = n → x < k + 1 → y < k + 1 →
      count (S.pos (S.diamondTime hterm x y)) ((x : ℤ) - y) = 3 ∧
      (x + 1 < k + 1 → S.diamondTime hterm (x + 1) y <
        S.diamondTime hterm x y) ∧
      (y + 1 < k + 1 → S.diamondTime hterm x (y + 1) <
        S.diamondTime hterm x y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hsum hx hy
    -- Lower bounds on remaining neighbour firings, from the induction
    -- hypothesis applied to the predecessor grid points.
    have hA_bound : 0 < x → min (x - 1) y + 1 ≤
        odometer k (((x : ℤ) - y) - 1) -
          S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) - 1) := by
      intro hxpos
      have ihx := ih (x - 1 + y) (by omega) (x - 1) y rfl (by omega) hy
      have horder : S.diamondTime hterm x y <
          S.diamondTime hterm (x - 1) y := by
        have h := ihx.2.1 (by omega)
        rwa [show x - 1 + 1 = x by omega] at h
      exact S.pred_left_rem_le hterm hxpos hx hy horder
    have hB_bound : 0 < y → min x (y - 1) + 1 ≤
        odometer k (((x : ℤ) - y) + 1) -
          S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) + 1) := by
      intro hypos
      have ihy := ih (x + (y - 1)) (by omega) x (y - 1) rfl hx (by omega)
      have horder : S.diamondTime hterm x y <
          S.diamondTime hterm x (y - 1) := by
        have h := ihy.2.2 (by omega)
        rwa [show y - 1 + 1 = y by omega] at h
      exact S.pred_right_rem_le hterm hypos hx hy horder
    -- The count equation at time `τ(x, y)`.
    have hτlt : S.diamondTime hterm x y < S.T :=
      S.diamondTime_lt hterm hx hy
    have hfinal : finalCount k ((x : ℤ) - y) =
        if x = y then (1 : ℤ) else 2 := by
      have hnat : ((x : ℤ) - y).natAbs ≤ k := by
        have hcast : (((x : ℤ) - y).natAbs : ℤ) = |(x : ℤ) - y| :=
          Int.natCast_natAbs _
        omega
      by_cases hxy : x = y
      · subst hxy
        simp [finalCount]
      · rw [ite_eq_right hxy]
        unfold finalCount
        simp [show ((x : ℤ) - y).natAbs ≤ k + 1 by omega,
          show ((x : ℤ) - y) ≠ 0 by
            intro h
            apply hxy
            have h' : (x : ℤ) = (y : ℤ) := by omega
            exact_mod_cast h',
          show ((x : ℤ) - y).natAbs ≠ k + 1 by omega]
    have hrem_s : (odometer k ((x : ℤ) - y) : ℤ) -
          S.firings (S.diamondTime hterm x y) ((x : ℤ) - y) =
        ((min x y + 1 : ℕ) : ℤ) := by
      rw [S.diamondTime_firings hterm hx hy,
        Nat.cast_sub (min_add_one_le_odometer hx hy)]
      push_cast
      ring
    have hcastA : (odometer k (((x : ℤ) - y) - 1) : ℤ) -
          S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) - 1) =
        ((odometer k (((x : ℤ) - y) - 1) -
          S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) - 1) : ℕ) : ℤ) :=
      (Nat.cast_sub (S.firings_le_odometer (le_of_lt hτlt) _)).symm
    have hcastB : (odometer k (((x : ℤ) - y) + 1) : ℤ) -
          S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) + 1) =
        ((odometer k (((x : ℤ) - y) + 1) -
          S.firings (S.diamondTime hterm x y) (((x : ℤ) - y) + 1) : ℕ) : ℤ) :=
      (Nat.cast_sub (S.firings_le_odometer (le_of_lt hτlt) _)).symm
    have hcount : count (S.pos (S.diamondTime hterm x y)) ((x : ℤ) - y) =
        (if x = y then (1 : ℤ) else 2) +
          2 * ((min x y + 1 : ℕ) : ℤ) -
          ((odometer k (((x : ℤ) - y) - 1) -
            S.firings (S.diamondTime hterm x y)
              (((x : ℤ) - y) - 1) : ℕ) : ℤ) -
          ((odometer k (((x : ℤ) - y) + 1) -
            S.firings (S.diamondTime hterm x y)
              (((x : ℤ) - y) + 1) : ℕ) : ℤ) := by
      rw [S.count_eq_final_add (le_of_lt hτlt) ((x : ℤ) - y),
        hfinal, hrem_s, hcastA, hcastB]
    have hthree : 3 ≤
        count (S.pos (S.diamondTime hterm x y)) ((x : ℤ) - y) := by
      have h := S.three_le_count_site hτlt
      rwa [S.diamondTime_site hterm hx hy] at h
    obtain ⟨hcount3, hA_le, hB_le⟩ :=
      grid_arith hA_bound hB_bound hcount hthree
    exact ⟨hcount3,
      fun hx1 => S.diamondTime_succ_left_lt_of_rem_le hterm hx1 hy hB_le,
      fun hy1 => S.diamondTime_succ_right_lt_of_rem_le hterm hx hy1 hA_le⟩

/-- The diamond grid lemma: at time `τ(x, y)` there are exactly three
chips at site `x - y`, and `τ` strictly decreases in each coordinate. -/
theorem diamond_grid (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y : ℕ}
    (hx : x < k + 1) (hy : y < k + 1) :
    count (S.pos (S.diamondTime hterm x y)) ((x : ℤ) - y) = 3 ∧
    (x + 1 < k + 1 → S.diamondTime hterm (x + 1) y <
      S.diamondTime hterm x y) ∧
    (y + 1 < k + 1 → S.diamondTime hterm x (y + 1) <
      S.diamondTime hterm x y) :=
  S.diamond_grid_aux hterm (x + y) x y rfl hx hy

private theorem diamondTime_add_succ_left_lt (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) :
    ∀ d x y, x + d + 1 < k + 1 → y < k + 1 →
      S.diamondTime hterm (x + d + 1) y < S.diamondTime hterm x y := by
  intro d
  induction d with
  | zero =>
    intro x y hx hy
    exact (S.diamond_grid hterm (by omega) hy).2.1 (by omega)
  | succ d ih =>
    intro x y hx hy
    have h1 : S.diamondTime hterm (x + d + 1 + 1) y <
        S.diamondTime hterm (x + d + 1) y :=
      (S.diamond_grid hterm (x := x + d + 1) (y := y)
        (by omega) hy).2.1 (by omega)
    have h2 := ih x y (by omega) hy
    exact lt_trans h1 h2

private theorem diamondTime_add_succ_right_lt (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) :
    ∀ d x y, x < k + 1 → y + d + 1 < k + 1 →
      S.diamondTime hterm x (y + d + 1) < S.diamondTime hterm x y := by
  intro d
  induction d with
  | zero =>
    intro x y hx hy
    exact (S.diamond_grid hterm hx (by omega)).2.2 (by omega)
  | succ d ih =>
    intro x y hx hy
    have h1 : S.diamondTime hterm x (y + d + 1 + 1) <
        S.diamondTime hterm x (y + d + 1) :=
      (S.diamond_grid hterm (x := x) (y := y + d + 1)
        hx (by omega)).2.2 (by omega)
    have h2 := ih x y hx (by omega)
    exact lt_trans h1 h2

/-- `τ` is strictly antitone in the first coordinate. -/
theorem diamondTime_lt_of_lt_left (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x x' y : ℕ}
    (h : x < x') (hx' : x' < k + 1) (hy : y < k + 1) :
    S.diamondTime hterm x' y < S.diamondTime hterm x y := by
  obtain ⟨d, rfl⟩ : ∃ d, x' = x + d + 1 := ⟨x' - x - 1, by omega⟩
  exact S.diamondTime_add_succ_left_lt hterm d x y hx' hy

/-- `τ` is strictly antitone in the second coordinate. -/
theorem diamondTime_lt_of_lt_right (S : MoveSeq k)
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {x y y' : ℕ}
    (h : y < y') (hx : x < k + 1) (hy' : y' < k + 1) :
    S.diamondTime hterm x y' < S.diamondTime hterm x y := by
  obtain ⟨d, rfl⟩ : ∃ d, y' = y + d + 1 := ⟨y' - y - 1, by omega⟩
  exact S.diamondTime_add_succ_right_lt hterm d x y hx hy'

end MoveSeq

end ChipFiring
