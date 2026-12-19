module

public import ChipFiring.Basic

@[expose] public section

/-!
# OPAC-006: the threshold bound (Conjecture V) and the rank bound

For `K ≥ 1` and `h ≥ 1` with `K ≤ 4h - 2`, no chip among the `K` smallest
(labels `< K`) is ever at a site `≥ h`.  Equivalently, the chip with label
`x.val` (rank `x.val + 1`) always satisfies
`pos ≤ ⌊(x.val + 2) / 4⌋`, and dually
`-pos ≤ ⌊(4k + 2 - x.val + 2) / 4⌋`.

The proof is the dominance coupling plus odometer barrier of
`opac-006-proof-design-5.md` §§1–3, in a form chosen to minimise
bookkeeping: the auxiliary `S_K`-only process is recorded only through its
odometer `u : ℤ → ℤ`.  Its right tails are *defined* by the flux formula
`auxTail K u j = (K if j ≤ 0) + u (j - 1) - u j`, so no finite-support or
tail-sum lemmas are needed.  The invariant, for fixed `K, H` with
`K ≤ 4H - 2`, is

* `0 ≤ u i ≤ barrier H i` for all `i`, where
  `barrier H i = (H - |i|) (H - |i| - 1)` for `|i| < H` and `0` otherwise;
* `tailCount K (S.pos t) j ≤ auxTail K u j` for all `j`, where
  `tailCount K pos j` counts chips with label `< K` at sites `≥ j`.

A mixed move (not all of `a < b < c` below `K`) never increases any
`tailCount`, so `u` is kept.  An all-small move at site `i` increases only
`tailCount` at `j = i + 1`, by at most one: if the auxiliary tail there is
not tight, `u` is kept; if it is tight, we fire the auxiliary process at
`i` (`u` gains `δ_i`), which is legitimate because tightness forces the
auxiliary count `auxTail K u i - auxTail K u (i + 1)` to be at least `3`,
while the barrier inequality bounds it by `2` if `u i = barrier H i`.
Finally `auxTail K u H ≤ 0` since `barrier H (H - 1) = 0`, so
`tailCount K (S.pos t) H = 0`.
-/

namespace ChipFiring

/-- Indicator of the chip `x` contributing to the right tail: `x` is among
the `K` smallest chips and sits at a site `≥ j`. -/
def tailInd {k : ℕ} (K : ℕ) (pos : Label k → ℤ) (j : ℤ) (x : Label k) : ℤ :=
  if x.val < K ∧ j ≤ pos x then 1 else 0

/-- `tailCount K pos j = #{x : x.val < K ∧ j ≤ pos x}`, as an integer. -/
def tailCount {k : ℕ} (K : ℕ) (pos : Label k → ℤ) (j : ℤ) : ℤ :=
  ∑ x, tailInd K pos j x

theorem tailInd_nonneg {k K : ℕ} {pos : Label k → ℤ} {j : ℤ} {x : Label k} :
    0 ≤ tailInd K pos j x := by
  unfold tailInd
  split_ifs <;> norm_num

theorem tailInd_le_one {k K : ℕ} {pos : Label k → ℤ} {j : ℤ} {x : Label k} :
    tailInd K pos j x ≤ 1 := by
  unfold tailInd
  split_ifs <;> norm_num

theorem tailInd_eq_one {k K : ℕ} {pos : Label k → ℤ} {j : ℤ} {x : Label k}
    (h1 : x.val < K) (h2 : j ≤ pos x) : tailInd K pos j x = 1 :=
  ite_eq_left ⟨h1, h2⟩

theorem tailInd_eq_zero_of_not_lt {k K : ℕ} {pos : Label k → ℤ} {j : ℤ}
    {x : Label k} (h : ¬ x.val < K) : tailInd K pos j x = 0 :=
  ite_eq_right fun hc => h hc.1

theorem tailInd_eq_zero_of_lt {k K : ℕ} {pos : Label k → ℤ} {j : ℤ}
    {x : Label k} (h : pos x < j) : tailInd K pos j x = 0 :=
  ite_eq_right fun hc => absurd hc.2 (not_le.mpr h)

/-- Moving a chip left (or not at all) does not increase its tail
indicator. -/
theorem tailInd_mono_pos {k K : ℕ} {p q : Label k → ℤ} {j : ℤ} {x : Label k}
    (h : q x ≤ p x) : tailInd K q j x ≤ tailInd K p j x := by
  by_cases hv : x.val < K
  · unfold tailInd
    simp only [hv, true_and]
    split_ifs <;> omega
  · rw [tailInd_eq_zero_of_not_lt hv, tailInd_eq_zero_of_not_lt hv]

/-- Raising the threshold does not increase the tail indicator. -/
theorem tailInd_antitone_threshold {k K : ℕ} {pos : Label k → ℤ} {j j' : ℤ}
    {x : Label k} (h : j' ≤ j) :
    tailInd K pos j x ≤ tailInd K pos j' x := by
  by_cases hv : x.val < K
  · unfold tailInd
    simp only [hv, true_and]
    split_ifs <;> omega
  · rw [tailInd_eq_zero_of_not_lt hv, tailInd_eq_zero_of_not_lt hv]

theorem tailCount_nonneg {k K : ℕ} (pos : Label k → ℤ) (j : ℤ) :
    0 ≤ tailCount K pos j :=
  Finset.sum_nonneg fun _x _ => tailInd_nonneg

theorem tailCount_eq_card {k K : ℕ} (pos : Label k → ℤ) (j : ℤ) :
    tailCount K pos j =
      ((Finset.univ.filter (fun x => x.val < K ∧ j ≤ pos x)).card : ℤ) := by
  unfold tailCount tailInd
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all

theorem one_le_tailCount {k K : ℕ} {pos : Label k → ℤ} {j : ℤ} {x : Label k}
    (h1 : x.val < K) (h2 : j ≤ pos x) : 1 ≤ tailCount K pos j := by
  unfold tailCount
  calc (1 : ℤ) = tailInd K pos j x := (tailInd_eq_one h1 h2).symm
    _ ≤ ∑ y, tailInd K pos j y :=
        Finset.single_le_sum (fun y _ => tailInd_nonneg) (Finset.mem_univ x)

/-- Pointwise bound on tail indicators gives a bound on tail counts, with
an explicit error term.  This is the workhorse for the step analysis. -/
theorem tailCount_le_add_sum {k K : ℕ} {p q : Label k → ℤ} {j j' : ℤ}
    {e : Label k → ℤ}
    (h : ∀ x, tailInd K q j x ≤ tailInd K p j' x + e x) :
    tailCount K q j ≤ tailCount K p j' + ∑ x, e x := by
  unfold tailCount
  calc ∑ x, tailInd K q j x
      ≤ ∑ x, (tailInd K p j' x + e x) :=
        Finset.sum_le_sum fun x _ => h x
    _ = (∑ x, tailInd K p j' x) + ∑ x, e x := Finset.sum_add_distrib

/-- The odometer barrier: `U i = (H - |i|) (H - |i| - 1)` for `|i| < H`,
and `0` for `|i| ≥ H` (the formula also gives `0` at `|i| = H - 1`). -/
def barrier (H : ℕ) (i : ℤ) : ℤ :=
  if 0 < (H : ℤ) - |i| then ((H : ℤ) - |i|) * ((H : ℤ) - |i| - 1) else 0

theorem barrier_nonneg (H : ℕ) (i : ℤ) : 0 ≤ barrier H i := by
  unfold barrier
  split_ifs with hd
  · exact mul_nonneg (by omega) (by omega)
  · exact le_refl 0

theorem barrier_eq_zero_of_le_one {H : ℕ} {i : ℤ}
    (h : (H : ℤ) - |i| ≤ 1) : barrier H i = 0 := by
  unfold barrier
  split_ifs with hd
  · have hd1 : (H : ℤ) - |i| = 1 := by omega
    rw [hd1]
    norm_num
  · rfl

theorem barrier_of_nonneg {H : ℕ} {i : ℤ} (hi : 0 ≤ i)
    (hd : 0 < (H : ℤ) - i) :
    barrier H i = ((H : ℤ) - i) * ((H : ℤ) - i - 1) := by
  unfold barrier
  rw [abs_of_nonneg hi, ite_eq_left hd]

theorem barrier_eq_zero_of_nonneg {H : ℕ} {i : ℤ} (hi : 0 ≤ i)
    (h : (H : ℤ) - i ≤ 1) : barrier H i = 0 :=
  barrier_eq_zero_of_le_one (by rw [abs_of_nonneg hi]; exact h)

theorem barrier_neg (H : ℕ) (i : ℤ) : barrier H (-i) = barrier H i := by
  simp [barrier, abs_neg]

theorem barrier_nat_sub_one (H : ℕ) : barrier H ((H : ℤ) - 1) = 0 :=
  barrier_eq_zero_of_le_one (by
    have h := le_abs_self ((H : ℤ) - 1)
    omega)

/-- The barrier inequality for nonnegative sites: if `K ≤ 4H - 2` then
`K·δ_{i0} - 2 U i + U (i - 1) + U (i + 1) ≤ 2`. -/
theorem barrier_ineq_of_nonneg {K H : ℕ} (hH : 1 ≤ H)
    (hK : (K : ℤ) ≤ 4 * (H : ℤ) - 2) {i : ℤ} (hi : 0 ≤ i) :
    (if i = 0 then (K : ℤ) else 0)
      - 2 * barrier H i + barrier H (i - 1) + barrier H (i + 1) ≤ 2 := by
  by_cases hi0 : i = 0
  · subst hi0
    have hb0 : barrier H 0 = (H : ℤ) * ((H : ℤ) - 1) := by
      have h := barrier_of_nonneg (H := H) (i := 0) le_rfl (by
        have hH' : (1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
        omega)
      simpa using h
    have hb1 : barrier H 1 = ((H : ℤ) - 1) * ((H : ℤ) - 2) := by
      by_cases hH1 : H = 1
      · subst hH1
        norm_num [barrier]
      · have hH2 : (2 : ℤ) ≤ (H : ℤ) := by
          have : 2 ≤ H := by omega
          exact_mod_cast this
        have h := barrier_of_nonneg (H := H) (i := 1) (by norm_num) (by omega)
        have heq : ((H : ℤ) - 1) * ((H : ℤ) - 1 - 1)
            = ((H : ℤ) - 1) * ((H : ℤ) - 2) := by ring
        rwa [heq] at h
    have hbm1 : barrier H (0 - 1) = barrier H 1 := by
      simpa using barrier_neg H 1
    have hbp1 : barrier H (0 + 1) = barrier H 1 := by norm_num
    rw [ite_eq_left rfl, hb0, hbm1, hbp1, hb1]
    nlinarith [hK]
  · have hi1 : 1 ≤ i := by omega
    rw [ite_eq_right hi0]
    by_cases hHi : (H : ℤ) ≤ i
    · have e1 : barrier H i = 0 := barrier_eq_zero_of_nonneg hi (by omega)
      have e2 : barrier H (i + 1) = 0 :=
        barrier_eq_zero_of_nonneg (by omega) (by omega)
      have e3 : barrier H (i - 1) = 0 :=
        barrier_eq_zero_of_nonneg (by omega) (by omega)
      rw [e1, e2, e3]
      norm_num
    · by_cases heq : i = (H : ℤ) - 1
      · have e1 : barrier H i = 0 := barrier_eq_zero_of_nonneg hi (by omega)
        have e2 : barrier H (i + 1) = 0 :=
          barrier_eq_zero_of_nonneg (by omega) (by omega)
        have e3 : barrier H (i - 1) = 2 := by
          have h := barrier_of_nonneg (H := H) (i := i - 1) (by omega) (by omega)
          have hd : (H : ℤ) - (i - 1) = 2 := by omega
          rw [hd] at h
          norm_num at h
          exact h
        rw [e1, e2, e3]
        norm_num
      · have e1 := barrier_of_nonneg (H := H) (i := i) hi (by omega)
        have e2 := barrier_of_nonneg (H := H) (i := i - 1) (by omega) (by omega)
        have e3 := barrier_of_nonneg (H := H) (i := i + 1) (by omega) (by omega)
        rw [e1, e2, e3]
        nlinarith

/-- The barrier inequality at every site. -/
theorem barrier_ineq {K H : ℕ} (hH : 1 ≤ H)
    (hK : (K : ℤ) ≤ 4 * (H : ℤ) - 2) (i : ℤ) :
    (if i = 0 then (K : ℤ) else 0)
      - 2 * barrier H i + barrier H (i - 1) + barrier H (i + 1) ≤ 2 := by
  by_cases hi : 0 ≤ i
  · exact barrier_ineq_of_nonneg hH hK hi
  · have hi' : i < 0 := by omega
    have h := barrier_ineq_of_nonneg hH hK (i := -i) (by omega)
    have e1 : barrier H (-i) = barrier H i := barrier_neg H i
    have e2 : barrier H (-i - 1) = barrier H (i + 1) := by
      have : -i - 1 = -(i + 1) := by ring
      rw [this, barrier_neg]
    have e3 : barrier H (-i + 1) = barrier H (i - 1) := by
      have : -i + 1 = -(i - 1) := by ring
      rw [this, barrier_neg]
    rw [e1, e2, e3] at h
    have hne : i ≠ 0 := ne_of_lt hi'
    have hne' : -i ≠ 0 := by omega
    rw [ite_eq_right hne'] at h
    rw [ite_eq_right hne]
    linarith

/-- Right tail of the auxiliary process with odometer `u`, defined by the
flux formula: `K` chips start at the origin, so the tail at `j` is
`(K if j ≤ 0) + u (j - 1) - u j`. -/
def auxTail (K : ℕ) (u : ℤ → ℤ) (j : ℤ) : ℤ :=
  (if j ≤ 0 then (K : ℤ) else 0) + u (j - 1) - u j

theorem auxTail_zero (K : ℕ) (j : ℤ) :
    auxTail K 0 j = if j ≤ 0 then (K : ℤ) else 0 := by
  simp [auxTail]

/-- Firing the auxiliary process at site `i` decreases its tail at `i` by
one, increases its tail at `i + 1` by one, and leaves other tails alone. -/
theorem auxTail_update (K : ℕ) (u : ℤ → ℤ) (i j : ℤ) :
    auxTail K (fun x => u x + if x = i then 1 else 0) j
      = auxTail K u j + (if j = i + 1 then 1 else 0)
        - (if j = i then 1 else 0) := by
  by_cases hj : j = i + 1
  · subst hj
    unfold auxTail
    simp only [add_sub_cancel_right,
      show ¬ (i + 1 = i) by omega, ite_false]
    omega
  · by_cases hj2 : j = i
    · rw [hj2]
      unfold auxTail
      simp only [show ¬ (i - 1 = i) by omega, ite_false,
        show ¬ (i = i + 1) by omega]
      omega
    · have h1 : j - 1 ≠ i := by omega
      unfold auxTail
      simp [hj, hj2, h1]

/-- The auxiliary count at site `i` in terms of the odometer. -/
theorem auxTail_sub_auxTail_add_one (K : ℕ) (u : ℤ → ℤ) (i : ℤ) :
    auxTail K u i - auxTail K u (i + 1)
      = (if i = 0 then (K : ℤ) else 0) - 2 * u i + u (i - 1) + u (i + 1) := by
  unfold auxTail
  simp only [add_sub_cancel_right]
  by_cases hi : i = 0
  · subst hi
    norm_num
    ring
  · by_cases hi2 : i ≤ -1
    · have h1 : i ≤ 0 := by omega
      have h2 : i + 1 ≤ 0 := by omega
      simp [h1, h2, hi]
      ring
    · have h1 : ¬ i ≤ 0 := by omega
      have h2 : ¬ i + 1 ≤ 0 := by omega
      simp [h1, h2, hi]
      ring

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k)

/-- Initially every chip is at the origin, so the right tail is at most
`K` for `j ≤ 0` and `0` for `j > 0`. -/
theorem tailCount_zero_le (K : ℕ) (j : ℤ) :
    tailCount K (S.pos 0) j ≤ if j ≤ 0 then (K : ℤ) else 0 := by
  by_cases hj : j ≤ 0
  · rw [ite_eq_left hj, tailCount_eq_card]
    have hcard : (Finset.univ.filter
        (fun x : Label k => x.val < K ∧ j ≤ S.pos 0 x)).card ≤ K := by
      have h := Finset.card_le_card_of_injOn
        (fun x : Label k => x.val)
        (s := Finset.univ.filter
          (fun x : Label k => x.val < K ∧ j ≤ S.pos 0 x))
        (t := Finset.range K)
        (by
          intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_range.mpr hx.1)
        (by
          intro x _ y _ hxy
          exact Fin.ext hxy)
      exact le_trans h (le_of_eq (Finset.card_range K))
    exact_mod_cast hcard
  · rw [ite_eq_right hj]
    have h0 : tailCount K (S.pos 0) j = 0 := by
      unfold tailCount
      apply Finset.sum_eq_zero
      intro x _
      apply tailInd_eq_zero_of_lt
      rw [S.start x]
      omega
    omega

/-- A mixed move (the largest fired chip is not among the `K` smallest)
never increases any right tail of the `K` smallest chips: the only small
chip that can move is `a`, and it moves left. -/
theorem tailCount_succ_le_of_c_not_mem {t : ℕ} (ht : t < S.T) {K : ℕ}
    (hc : ¬ (S.c t).val < K) (j : ℤ) :
    tailCount K (S.pos (t + 1)) j ≤ tailCount K (S.pos t) j := by
  obtain ⟨h1, h2, ha, hb, hcpos, hstep⟩ := S.step t ht
  have h := tailCount_le_add_sum (K := K) (p := S.pos t) (q := S.pos (t + 1))
    (j := j) (j' := j) (e := fun _ => 0) (by
      intro x
      simp only [add_zero]
      by_cases hxc : x = S.c t
      · subst hxc
        rw [tailInd_eq_zero_of_not_lt hc, tailInd_eq_zero_of_not_lt hc]
      · by_cases hxa : x = S.a t
        · subst hxa
          apply tailInd_mono_pos
          rw [S.pos_succ_a ht, ha]
          omega
        · have : S.pos (t + 1) x = S.pos t x :=
            S.pos_succ_of_not_mem ht ⟨hxa, hxc⟩
          exact tailInd_mono_pos (le_of_eq this))
  simpa using h

/-- An all-small move at site `i` increases the right tail at threshold
`j` by at most one, and only when `j = i + 1` (the chip `c` crossing the
threshold). -/
theorem tailCount_succ_le {t : ℕ} (ht : t < S.T) {K : ℕ}
    (hc : (S.c t).val < K) (j : ℤ) :
    tailCount K (S.pos (t + 1)) j
      ≤ tailCount K (S.pos t) j + (if j = S.site t + 1 then 1 else 0) := by
  obtain ⟨h1, h2, ha, hb, hcpos, hstep⟩ := S.step t ht
  have hsum : ∑ x, (if x = S.c t ∧ j = S.site t + 1 then (1 : ℤ) else 0)
      = if j = S.site t + 1 then 1 else 0 := by
    by_cases hj : j = S.site t + 1 <;> simp [hj]
  rw [← hsum]
  apply tailCount_le_add_sum
  intro x
  by_cases hxc : x = S.c t
  · subst hxc
    by_cases hj : j = S.site t + 1
    · have he : (if S.c t = S.c t ∧ j = S.site t + 1 then (1 : ℤ) else 0) = 1 :=
        ite_eq_left ⟨rfl, hj⟩
      rw [he]
      have h1' := tailInd_le_one (K := K) (pos := S.pos (t + 1)) (j := j)
        (x := S.c t)
      have h2' := tailInd_nonneg (K := K) (pos := S.pos t) (j := j)
        (x := S.c t)
      omega
    · have he : (if S.c t = S.c t ∧ j = S.site t + 1 then (1 : ℤ) else 0) = 0 :=
        ite_eq_right fun hcon => hj hcon.2
      rw [he, add_zero]
      unfold tailInd
      rw [S.pos_succ_c ht, hcpos]
      split_ifs with hcon hcon' <;> omega
  · have he : (if x = S.c t ∧ j = S.site t + 1 then (1 : ℤ) else 0) = 0 :=
      ite_eq_right fun hcon => hxc hcon.1
    rw [he, add_zero]
    by_cases hxa : x = S.a t
    · subst hxa
      apply tailInd_mono_pos
      rw [S.pos_succ_a ht, ha]
      omega
    · have : S.pos (t + 1) x = S.pos t x :=
        S.pos_succ_of_not_mem ht ⟨hxa, hxc⟩
      exact tailInd_mono_pos (le_of_eq this)

/-- An all-small move at site `i` decreases the right tail at threshold
`i` by at least one (the chip `a` drops below the threshold, and no chip
crosses it upward). -/
theorem tailCount_succ_site_le {t : ℕ} (ht : t < S.T) {K : ℕ}
    (hc : (S.c t).val < K) :
    tailCount K (S.pos (t + 1)) (S.site t)
      ≤ tailCount K (S.pos t) (S.site t) - 1 := by
  obtain ⟨h1, h2, ha, hb, hcpos, hstep⟩ := S.step t ht
  have hav : (S.a t).val < K := lt_trans (lt_trans h1 h2) hc
  have hsum : ∑ x, (-(if x = S.a t then (1 : ℤ) else 0)) = -1 := by simp
  have h := tailCount_le_add_sum (K := K) (p := S.pos t) (q := S.pos (t + 1))
    (j := S.site t) (j' := S.site t)
    (e := fun x => -(if x = S.a t then (1 : ℤ) else 0)) (by
      intro x
      by_cases hxa : x = S.a t
      · subst hxa
        rw [ite_eq_left rfl]
        have e1 : tailInd K (S.pos (t + 1)) (S.site t) (S.a t) = 0 :=
          tailInd_eq_zero_of_lt (by rw [S.pos_succ_a ht]; omega)
        have e2 : tailInd K (S.pos t) (S.site t) (S.a t) = 1 :=
          tailInd_eq_one hav (by rw [ha])
        omega
      · simp only [hxa, ite_false, neg_zero, add_zero]
        by_cases hxc : x = S.c t
        · subst hxc
          have e1 : tailInd K (S.pos (t + 1)) (S.site t) (S.c t) = 1 :=
            tailInd_eq_one hc (by rw [S.pos_succ_c ht]; omega)
          have e2 : tailInd K (S.pos t) (S.site t) (S.c t) = 1 :=
            tailInd_eq_one hc (by rw [hcpos])
          omega
        · have : S.pos (t + 1) x = S.pos t x :=
            S.pos_succ_of_not_mem ht ⟨hxa, hxc⟩
          exact tailInd_mono_pos (le_of_eq this))
  omega

/-- Before an all-small move at site `i`, at least three of the `K`
smallest chips are exactly at `i`: the tail drops by at least three
between thresholds `i` and `i + 1`. -/
theorem three_le_tailCount_sub {t : ℕ} (ht : t < S.T) {K : ℕ}
    (hc : (S.c t).val < K) :
    3 ≤ tailCount K (S.pos t) (S.site t)
      - tailCount K (S.pos t) (S.site t + 1) := by
  obtain ⟨h1, h2, ha, hb, hcpos, hstep⟩ := S.step t ht
  have hav : (S.a t).val < K := lt_trans (lt_trans h1 h2) hc
  have hbv : (S.b t).val < K := lt_trans h2 hc
  have hcard : ({S.a t, S.b t, S.c t} : Finset (Label k)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [ne_of_lt h2]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
  have hsum : ∑ x, (-(if x ∈ ({S.a t, S.b t, S.c t} : Finset (Label k))
        then (1 : ℤ) else 0)) = -3 := by
    rw [Finset.sum_neg_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, hcard]
    norm_num
  have h := tailCount_le_add_sum (K := K) (p := S.pos t) (q := S.pos t)
    (j := S.site t + 1) (j' := S.site t)
    (e := fun x => -(if x ∈ ({S.a t, S.b t, S.c t} : Finset (Label k))
      then (1 : ℤ) else 0)) (by
      intro x
      by_cases hx : x ∈ ({S.a t, S.b t, S.c t} : Finset (Label k))
      · simp only [hx, ite_true]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have e1 : tailInd K (S.pos t) (S.site t + 1) x = 0 := by
          apply tailInd_eq_zero_of_lt
          rcases hx with rfl | rfl | rfl
          · rw [ha]; omega
          · rw [hb]; omega
          · rw [hcpos]; omega
        have e2 : tailInd K (S.pos t) (S.site t) x = 1 := by
          rcases hx with rfl | rfl | rfl
          · exact tailInd_eq_one hav (by rw [ha])
          · exact tailInd_eq_one hbv (by rw [hb])
          · exact tailInd_eq_one hc (by rw [hcpos])
        omega
      · simp only [hx, ite_false, neg_zero, add_zero]
        exact tailInd_antitone_threshold (by omega))
  omega

/-- The coupling invariant: for `K ≤ 4H - 2`, at every time there is an
auxiliary odometer `u` bounded by the barrier whose right tails dominate
those of the `K` smallest chips. -/
theorem exists_auxTail {K H : ℕ} (hH : 1 ≤ H)
    (hK : (K : ℤ) ≤ 4 * (H : ℤ) - 2) (t : ℕ) (ht : t ≤ S.T) :
    ∃ u : ℤ → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ barrier H i)
      ∧ ∀ j, tailCount K (S.pos t) j ≤ auxTail K u j := by
  induction t with
  | zero =>
    refine ⟨0, fun i => ⟨by simp, by simpa using barrier_nonneg H i⟩,
      fun j => ?_⟩
    rw [auxTail_zero]
    exact S.tailCount_zero_le K j
  | succ t ih =>
    have htT : t < S.T := by omega
    obtain ⟨u, hu, hd⟩ := ih (by omega)
    by_cases hc : (S.c t).val < K
    · by_cases htight :
          auxTail K u (S.site t + 1) ≤ tailCount K (S.pos t) (S.site t + 1)
      · -- Tight case: fire the auxiliary process at `S.site t`.
        refine ⟨fun x => u x + if x = S.site t then 1 else 0, ?_, ?_⟩
        · intro x
          by_cases hx : x = S.site t
          · subst hx
            simp only [ite_true]
            refine ⟨by have h0 := (hu (S.site t)).1; omega, ?_⟩
            by_contra hle
            push Not at hle
            have hub := (hu (S.site t)).2
            have hueq : u (S.site t) = barrier H (S.site t) := by omega
            have h3 := S.three_le_tailCount_sub htT hc
            have hdom := hd (S.site t)
            have hα := auxTail_sub_auxTail_add_one K u (S.site t)
            have hbar := barrier_ineq hH hK (S.site t)
            have hu1 := (hu (S.site t - 1)).2
            have hu2 := (hu (S.site t + 1)).2
            omega
          · simp only [hx, ite_false, add_zero]
            exact hu x
        · intro j
          rw [auxTail_update]
          have hstep := S.tailCount_succ_le htT hc j
          have hdom := hd j
          by_cases hj : j = S.site t
          · subst hj
            have hsite := S.tailCount_succ_site_le htT hc
            simp only [show ¬ (S.site t = S.site t + 1) by omega, ite_false,
              ite_true]
            omega
          · simp only [hj, ite_false, sub_zero]
            omega
      · -- Non-tight case: keep `u`; the slack absorbs the increase.
        refine ⟨u, hu, fun j => ?_⟩
        have hstep := S.tailCount_succ_le htT hc j
        have hdom := hd j
        by_cases hj : j = S.site t + 1
        · subst hj
          rw [ite_eq_left rfl] at hstep
          omega
        · simp only [hj, ite_false, add_zero] at hstep
          omega
    · -- Mixed move: no right tail increases, keep `u`.
      exact ⟨u, hu, fun j =>
        le_trans (S.tailCount_succ_le_of_c_not_mem htT hc j) (hd j)⟩

/-- **Conjecture V**: if `1 ≤ H` and `K ≤ 4H - 2`, then at any time no
chip among the `K` smallest is at a site `≥ H`. -/
theorem tailCount_eq_zero_of_le {K H : ℕ} (hH : 1 ≤ H) (hK : K ≤ 4 * H - 2)
    {t : ℕ} (ht : t ≤ S.T) :
    tailCount K (S.pos t) (H : ℤ) = 0 := by
  have hK' : (K : ℤ) ≤ 4 * (H : ℤ) - 2 := by omega
  obtain ⟨u, hu, hd⟩ := S.exists_auxTail hH hK' t ht
  have hle := hd (H : ℤ)
  have haux : auxTail K u (H : ℤ) ≤ 0 := by
    unfold auxTail
    have hH' : (1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
    rw [ite_eq_right (by omega)]
    have h1 : u ((H : ℤ) - 1) ≤ 0 :=
      le_trans (hu _).2 (le_of_eq (barrier_nat_sub_one H))
    have h2 : 0 ≤ u (H : ℤ) := (hu _).1
    omega
  have hnonneg := tailCount_nonneg (K := K) (S.pos t) (H : ℤ)
  omega

/-- Conjecture V in cardinality form:
`#{x : x.val < K ∧ H ≤ S.pos t x} = 0` whenever `1 ≤ H` and
`K ≤ 4H - 2`. -/
theorem card_filter_pos_ge_eq_zero {K H : ℕ} (hH : 1 ≤ H)
    (hK : K ≤ 4 * H - 2) {t : ℕ} (ht : t ≤ S.T) :
    (Finset.univ.filter
      (fun x : Label k => x.val < K ∧ (H : ℤ) ≤ S.pos t x)).card = 0 := by
  have h := S.tailCount_eq_zero_of_le hH hK ht
  rw [tailCount_eq_card] at h
  exact_mod_cast h

/-- **Rank bound**: the chip with label `x.val` (rank `x.val + 1`) is
always at a site `≤ ⌊(x.val + 2) / 4⌋ = ⌊(rank + 1) / 4⌋`. -/
theorem pos_le_div_four {t : ℕ} (ht : t ≤ S.T) (x : Label k) :
    S.pos t x ≤ (((x.val + 2) / 4 : ℕ) : ℤ) := by
  by_contra hlt
  push Not at hlt
  have hK : x.val + 1 ≤ 4 * ((x.val + 2) / 4 + 1) - 2 := by omega
  have h0 := S.tailCount_eq_zero_of_le (K := x.val + 1)
    (H := (x.val + 2) / 4 + 1) (by omega) hK ht
  have h1 : (1 : ℤ) ≤ tailCount (x.val + 1) (S.pos t)
      (((x.val + 2) / 4 + 1 : ℕ) : ℤ) := by
    apply one_le_tailCount (x := x) (by omega)
    push_cast
    omega
  omega

end MoveSeq

/-- Label reversal: `x ↦ 4k + 2 - x.val`. -/
def revLabel {k : ℕ} (x : Label k) : Label k :=
  ⟨4 * k + 2 - x.val, by have h := x.isLt; omega⟩

theorem revLabel_val {k : ℕ} (x : Label k) :
    (revLabel x).val = 4 * k + 2 - x.val := rfl

theorem revLabel_revLabel {k : ℕ} (x : Label k) :
    revLabel (revLabel x) = x := by
  apply Fin.ext
  show 4 * k + 2 - (4 * k + 2 - x.val) = x.val
  have h := x.isLt
  omega

theorem revLabel_lt_revLabel {k : ℕ} {x y : Label k} :
    revLabel x < revLabel y ↔ y < x := by
  show (revLabel x).val < (revLabel y).val ↔ y.val < x.val
  simp only [revLabel_val]
  have hx := x.isLt
  have hy := y.isLt
  omega

theorem revLabel_injective {k : ℕ} : Function.Injective (revLabel (k := k)) :=
  fun x y h => by
    have h' := congrArg revLabel h
    rwa [revLabel_revLabel, revLabel_revLabel] at h'

/-- The mirror image of a move sequence: negate positions and reverse
labels.  A move `a < b < c` at site `i` becomes the move
`revLabel c < revLabel b < revLabel a` at site `-i`. -/
def MoveSeq.reverse {k : ℕ} (S : MoveSeq k) : MoveSeq k where
  T := S.T
  pos := fun t y => -S.pos t (revLabel y)
  site := fun t => -S.site t
  a := fun t => revLabel (S.c t)
  b := fun t => revLabel (S.b t)
  c := fun t => revLabel (S.a t)
  start := by
    intro y
    simp [S.start]
  step := by
    intro t ht
    obtain ⟨h1, h2, ha, hb, hc, hstep⟩ := S.step t ht
    refine ⟨revLabel_lt_revLabel.mpr h2, revLabel_lt_revLabel.mpr h1,
      ?_, ?_, ?_, ?_⟩
    · show -S.pos t (revLabel (revLabel (S.c t))) = -S.site t
      rw [revLabel_revLabel, hc]
    · show -S.pos t (revLabel (revLabel (S.b t))) = -S.site t
      rw [revLabel_revLabel, hb]
    · show -S.pos t (revLabel (revLabel (S.a t))) = -S.site t
      rw [revLabel_revLabel, ha]
    · intro y
      show -S.pos (t + 1) (revLabel y)
          = if y = revLabel (S.c t) then -S.site t - 1
            else if y = revLabel (S.a t) then -S.site t + 1
            else -S.pos t (revLabel y)
      rw [hstep (revLabel y)]
      by_cases hy1 : y = revLabel (S.c t)
      · subst hy1
        rw [revLabel_revLabel]
        simp only [show ¬ (S.c t = S.a t) from
          ne_of_gt (h1.trans h2), ite_false, ite_true]
        ring
      · by_cases hy2 : y = revLabel (S.a t)
        · subst hy2
          rw [revLabel_revLabel]
          have hne : revLabel (S.a t) ≠ revLabel (S.c t) :=
            fun h => ne_of_lt (h1.trans h2) (revLabel_injective h)
          simp only [hne, ite_false, ite_true]
          ring
        · have hne1 : revLabel y ≠ S.a t := by
            intro h
            apply hy2
            calc y = revLabel (revLabel y) := (revLabel_revLabel y).symm
              _ = revLabel (S.a t) := by rw [h]
          have hne2 : revLabel y ≠ S.c t := by
            intro h
            apply hy1
            calc y = revLabel (revLabel y) := (revLabel_revLabel y).symm
              _ = revLabel (S.c t) := by rw [h]
          simp [hy1, hy2, hne1, hne2]

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k)

/-- **Dual rank bound**: the chip with label `x.val` is always at a site
`≥ -⌊(4k + 2 - x.val + 2) / 4⌋`, by applying the rank bound to the mirror
image sequence. -/
theorem neg_pos_le_div_four {t : ℕ} (ht : t ≤ S.T) (x : Label k) :
    -S.pos t x ≤ ((((4 * k + 2 - x.val) + 2) / 4 : ℕ) : ℤ) := by
  have h := S.reverse.pos_le_div_four ht (revLabel x)
  change -S.pos t (revLabel (revLabel x))
      ≤ ((((revLabel x).val + 2) / 4 : ℕ) : ℤ) at h
  rw [revLabel_revLabel, revLabel_val] at h
  exact h

end MoveSeq

end ChipFiring
