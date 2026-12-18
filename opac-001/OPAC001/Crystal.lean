/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Crystal strings: a second explicit rank cycle on the block rule's fixed partitions

A partition that the Durfee block rule (`OPAC001.DurfeeBlocks`) leaves fixed has, for every
`j < d`, its arm multiplicity `a j` in the last, incomplete block of the chain `[0, s j]`
(`s j = a j + b j`). Write `a j = base j + c j` with `base j = m ⌊(s j + 1)/m⌋` and
`0 ≤ c j ≤ r j = s j - base j`. The tuples `c` form a box: a tensor product of `sl₂` strings
of lengths `r j + 1`.

**Signature rule.** Read factor `j` as the word `-^(r j - c j) +^(c j)`, concatenate the
factors in order, and cancel `+ -` pairs. What is left is `-^E +^F`. The tuples with the same
cancelled pairs form a *string* of length `E + F + 1`, and `F` is the position along it.
`cmove r d c k` moves `c` to position `k` of its string: it refills the uncancelled letters
with `-^(E + F - k) +^k`. It is defined factor by factor (`cmove`), and the file proves:

* the string is kept and the position becomes `k` (`scan_cmove`);
* moving twice is the same as moving once to the second position (`cmove_cmove`);
* moving to the current position does nothing (`cmove_self`);
* the total `∑ c` changes by `k - F` (`sum_cmove`), so Dyson's rank changes by `2(k - F)`.

**Rule.** If the position `F` lies in a complete block of `m` positions of the string, rotate
it inside the block by `(m + 1)/2`. For odd `m` this raises the rank by exactly `1` modulo
`m`, and doing it `m` times gives back the partition.

This is the "along strings" part of the crystal stage of `research/RESEARCH.md`, section 8.
It does **not** solve OPAC-001: the partitions fixed by both rules still need a natural cycle.
-/
import OPAC001.DurfeeBlocks

namespace OPAC001

open Finset

/-! ### The signature rule on a tuple of strings -/

/-- One factor of the signature scan. The prefix has `p.1` uncancelled `-` and `p.2`
uncancelled `+`; the new factor is the word `-^x +^y`. -/
def sstep (p : ℕ × ℕ) (x y : ℕ) : ℕ × ℕ :=
  (p.1 + (x - min p.2 x), p.2 - min p.2 x + y)

/-- `(E, F)` after the first `i` factors: factor `j` is `-^(r j - c j) +^(c j)`. -/
def scan (r c : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 => sstep (scan r c i) (r i - c i) (c i)

/-- Move `c` to position `K` of its string, looking only at the first `i` factors. -/
def cmove (r : ℕ → ℕ) : ℕ → (ℕ → ℕ) → ℕ → (ℕ → ℕ)
  | 0, c, _ => c
  | i + 1, c, K =>
    Function.update
      (cmove r i c (min (scan r c i).2 (r i - c i) +
        (K - (r i - c i - min (scan r c i).2 (r i - c i) + c i))))
      i (min K (r i - c i - min (scan r c i).2 (r i - c i) + c i))

theorem cmove_succ (r c : ℕ → ℕ) (i K : ℕ) :
    cmove r (i + 1) c K =
      Function.update
        (cmove r i c (min (scan r c i).2 (r i - c i) +
          (K - (r i - c i - min (scan r c i).2 (r i - c i) + c i))))
        i (min K (r i - c i - min (scan r c i).2 (r i - c i) + c i)) := rfl

theorem scan_succ (r c : ℕ → ℕ) (i : ℕ) :
    scan r c (i + 1) = sstep (scan r c i) (r i - c i) (c i) := rfl

theorem scan_congr (r : ℕ → ℕ) {c c' : ℕ → ℕ} :
    ∀ {i : ℕ}, (∀ j < i, c j = c' j) → scan r c i = scan r c' i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [scan]
    rw [scan_congr r (fun j hj => h j (by omega)), h i (by omega)]

theorem cmove_ge (r : ℕ → ℕ) :
    ∀ (i : ℕ) (c : ℕ → ℕ) (K j : ℕ), i ≤ j → cmove r i c K j = c j
  | 0, _, _, _, _ => rfl
  | i + 1, c, K, j, h => by
    simp only [cmove]
    rw [Function.update_of_ne (by omega)]
    exact cmove_ge r i c _ j (by omega)

theorem cmove_congr (r : ℕ → ℕ) :
    ∀ {i : ℕ} {c c' : ℕ → ℕ} (K : ℕ), (∀ j < i, c j = c' j) →
      ∀ j < i, cmove r i c K j = cmove r i c' K j
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | i + 1, c, c', K, h, j, hj => by
    simp only [cmove]
    rw [scan_congr r (fun k hk => h k (by omega)), h i (by omega)]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact cmove_congr r _ (fun k hk => h k (by omega)) j (by omega)

theorem cmove_le (r : ℕ → ℕ) :
    ∀ {i : ℕ} {c : ℕ → ℕ} (K : ℕ), (∀ j < i, c j ≤ r j) → ∀ j < i, cmove r i c K j ≤ r j
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | i + 1, c, K, h, j, hj => by
    simp only [cmove]
    have hci := h i (by omega)
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hji]
      exact cmove_le r _ (fun k hk => h k (by omega)) j (by omega)

/-- The arithmetic of one factor. -/
theorem sstep_move (E F x y K : ℕ)
    (hK : K ≤ (sstep (E, F) x y).1 + (sstep (E, F) x y).2) :
    min F x + (K - (x - min F x + y)) ≤ E + F ∧
    sstep (E + F - (min F x + (K - (x - min F x + y))), min F x + (K - (x - min F x + y)))
        (x + y - min K (x - min F x + y)) (min K (x - min F x + y)) =
      ((sstep (E, F) x y).1 + (sstep (E, F) x y).2 - K, K) := by
  simp only [sstep] at hK ⊢
  refine ⟨by omega, ?_⟩
  ext <;> simp only <;> omega

/-- **The string is kept and the position becomes `K`.** -/
theorem scan_cmove (r : ℕ → ℕ) :
    ∀ {i : ℕ} {c : ℕ → ℕ} {K : ℕ}, (∀ j < i, c j ≤ r j) →
      K ≤ (scan r c i).1 + (scan r c i).2 →
      scan r (cmove r i c K) i = ((scan r c i).1 + (scan r c i).2 - K, K)
  | 0, c, K, _, hK => by
    have hK0 : K = 0 := by simp only [scan] at hK; omega
    subst hK0; rfl
  | i + 1, c, K, hc, hK => by
    have hci : c i ≤ r i := hc i (by omega)
    have hc' : ∀ j < i, c j ≤ r j := fun j hj => hc j (by omega)
    obtain ⟨hkp, hstep⟩ := sstep_move (scan r c i).1 (scan r c i).2 (r i - c i) (c i) K
      (by simpa only [scan] using hK)
    have ih := scan_cmove r hc' hkp
    rw [cmove_succ, scan_succ,
      scan_congr r (c' := cmove r i c _) (fun j hj => Function.update_of_ne (by omega) _ _),
      ih, Function.update_self]
    rw [show r i - min K (r i - c i - min (scan r c i).2 (r i - c i) + c i) =
        r i - c i + c i - min K (r i - c i - min (scan r c i).2 (r i - c i) + c i) by omega]
    exact hstep

/-- **Moving to the current position does nothing.** -/
theorem cmove_self (r : ℕ → ℕ) :
    ∀ {i : ℕ} {c : ℕ → ℕ}, (∀ j < i, c j ≤ r j) → cmove r i c (scan r c i).2 = c
  | 0, _, _ => rfl
  | i + 1, c, hc => by
    have hci : c i ≤ r i := hc i (by omega)
    have ih := cmove_self r (i := i) (c := c) (fun j hj => hc j (by omega))
    rw [cmove_succ, scan_succ]
    simp only [sstep]
    have e1 : min (scan r c i).2 (r i - c i) +
        ((scan r c i).2 - min (scan r c i).2 (r i - c i) + c i -
          (r i - c i - min (scan r c i).2 (r i - c i) + c i)) = (scan r c i).2 := by omega
    have e2 : min ((scan r c i).2 - min (scan r c i).2 (r i - c i) + c i)
        (r i - c i - min (scan r c i).2 (r i - c i) + c i) = c i := by omega
    rw [e1, e2, ih, Function.update_eq_self]

/-- **Moving twice is moving once.** -/
theorem cmove_cmove (r : ℕ → ℕ) :
    ∀ {i : ℕ} {c : ℕ → ℕ} {K K' : ℕ}, (∀ j < i, c j ≤ r j) →
      K ≤ (scan r c i).1 + (scan r c i).2 → K' ≤ (scan r c i).1 + (scan r c i).2 →
      cmove r i (cmove r i c K) K' = cmove r i c K'
  | 0, _, _, _, _, _, _ => rfl
  | i + 1, c, K, K', hc, hK, hK' => by
    have hci : c i ≤ r i := hc i (by omega)
    have hc' : ∀ j < i, c j ≤ r j := fun j hj => hc j (by omega)
    obtain ⟨hkp, -⟩ := sstep_move (scan r c i).1 (scan r c i).2 (r i - c i) (c i) K
      (by simpa only [scan] using hK)
    obtain ⟨hkp', -⟩ := sstep_move (scan r c i).1 (scan r c i).2 (r i - c i) (c i) K'
      (by simpa only [scan] using hK')
    set kp := min (scan r c i).2 (r i - c i) +
      (K - (r i - c i - min (scan r c i).2 (r i - c i) + c i)) with hkp_def
    set y' := min K (r i - c i - min (scan r c i).2 (r i - c i) + c i) with hy'
    -- the moved tuple
    have hmv : cmove r (i + 1) c K = Function.update (cmove r i c kp) i y' := rfl
    have hsc : scan r (cmove r (i + 1) c K) i = ((scan r c i).1 + (scan r c i).2 - kp, kp) := by
      rw [hmv, scan_congr r (c' := cmove r i c kp)
        (fun j hj => Function.update_of_ne (by omega) _ _)]
      exact scan_cmove r hc' hkp
    have hval : cmove r (i + 1) c K i = y' := by rw [hmv, Function.update_self]
    funext j
    rw [cmove_succ r (cmove r (i + 1) c K), cmove_succ r c i K', hsc, hval]
    simp only
    have e1 : min kp (r i - y') = min (scan r c i).2 (r i - c i) := by omega
    have e2 : r i - y' - min (scan r c i).2 (r i - c i) + y' =
        r i - c i - min (scan r c i).2 (r i - c i) + c i := by omega
    rw [e1, e2]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      rcases lt_or_ge j i with hj | hj
      · rw [cmove_congr r _ (c' := cmove r i c kp)
          (fun k hk => by rw [hmv, Function.update_of_ne (by omega)]) j hj]
        rw [cmove_cmove r hc' hkp hkp']
      · rw [cmove_ge r i _ _ j hj, cmove_ge r i _ _ j hj, hmv, Function.update_of_ne hji,
          cmove_ge r i _ _ j hj]

/-- **The total changes by `K - F`.** -/
theorem sum_cmove (r : ℕ → ℕ) :
    ∀ {i : ℕ} {c : ℕ → ℕ} {K : ℕ}, (∀ j < i, c j ≤ r j) →
      K ≤ (scan r c i).1 + (scan r c i).2 →
      (∑ j ∈ range i, (cmove r i c K j : ℤ)) =
        (∑ j ∈ range i, (c j : ℤ)) + K - (scan r c i).2
  | 0, c, K, _, hK => by
    have hK0 : K = 0 := by simp only [scan] at hK; omega
    subst hK0; simp [scan, cmove]
  | i + 1, c, K, hc, hK => by
    have hci : c i ≤ r i := hc i (by omega)
    have hc' : ∀ j < i, c j ≤ r j := fun j hj => hc j (by omega)
    obtain ⟨hkp, -⟩ := sstep_move (scan r c i).1 (scan r c i).2 (r i - c i) (c i) K
      (by simpa only [scan] using hK)
    have ih := sum_cmove r hc' hkp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, cmove_succ, Function.update_self]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [Function.update_of_ne (by simp at hj; omega)]), ih]
    rw [scan_succ]
    simp only [sstep]
    push_cast
    omega

theorem scan_congr₂ {r r' c c' : ℕ → ℕ} :
    ∀ {i : ℕ}, (∀ j < i, r j = r' j) → (∀ j < i, c j = c' j) → scan r c i = scan r' c' i
  | 0, _, _ => rfl
  | i + 1, hr, hc => by
    rw [scan_succ, scan_succ, scan_congr₂ (fun j hj => hr j (by omega))
      (fun j hj => hc j (by omega)), hr i (by omega), hc i (by omega)]

theorem cmove_congr₂ :
    ∀ {i : ℕ} {r r' c c' : ℕ → ℕ} (K : ℕ), (∀ j < i, r j = r' j) → (∀ j < i, c j = c' j) →
      ∀ j < i, cmove r i c K j = cmove r' i c' K j
  | 0, _, _, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | i + 1, r, r', c, c', K, hr, hc, j, hj => by
    rw [cmove_succ, cmove_succ, scan_congr₂ (fun k hk => hr k (by omega))
      (fun k hk => hc k (by omega)), hr i (by omega), hc i (by omega)]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact cmove_congr₂ _ (fun k hk => hr k (by omega)) (fun k hk => hc k (by omega)) j
        (by omega)

theorem le_of_inBlock {m s x : ℕ} (h : InBlock m s x) : x ≤ s := by
  unfold InBlock at h
  have : m * ((s + 1) / m) ≤ s + 1 := Nat.mul_div_le (s + 1) m
  omega

/-! ### The leftover box of a partition fixed by the block rule -/

/-- Bottom of the last block of the chain `[0, s]`. -/
def base (m s : ℕ) : ℕ := m * ((s + 1) / m)

/-- Length minus one of the leftover piece of chain `j`. -/
def rr (m : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ := a j + b j - base m (a j + b j)

/-- Position of `a j` on the leftover piece of chain `j`. -/
def cc (m : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ := a j - base m (a j + b j)

/-- `(E, F)`: the string through the leftover box element of `(d, a, b)`. -/
def sig (m d : ℕ) (a b : ℕ → ℕ) : ℕ × ℕ := scan (rr m a b) (cc m a b) d

/-- The crystal condition: the block rule does not apply, and the position on the string
lies in a complete block of `m` positions. -/
def CrystalAt (m d : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧
    InBlock m ((sig m d a b).1 + (sig m d a b).2) (sig m d a b).2

instance (m d : ℕ) (a b : ℕ → ℕ) : Decidable (CrystalAt m d a b) := by
  unfold CrystalAt InBlock; infer_instance

/-- The arm data at position `k` of the string. -/
def armAt (m d : ℕ) (a b : ℕ → ℕ) (k j : ℕ) : ℕ :=
  if j < d then base m (a j + b j) + cmove (rr m a b) d (cc m a b) k j else a j

/-- The leg data at position `k` of the string. -/
def legAt (m d : ℕ) (a b : ℕ → ℕ) (k j : ℕ) : ℕ :=
  if j < d then a j + b j - (base m (a j + b j) + cmove (rr m a b) d (cc m a b) k j) else b j

/-- **The crystal rule** on a weakly decreasing list. -/
def crystalMove (m : ℕ) (l : List ℕ) : List ℕ :=
  if CrystalAt m (durf l) (armOf l) (legOf l) then
    dlist (durf l)
      (armAt m (durf l) (armOf l) (legOf l) (rot m (sig m (durf l) (armOf l) (legOf l)).2))
      (legAt m (durf l) (armOf l) (legOf l) (rot m (sig m (durf l) (armOf l) (legOf l)).2))
  else l

section box

variable {m d : ℕ} {a b : ℕ → ℕ}

theorem rr_apply (j : ℕ) : rr m a b j = a j + b j - base m (a j + b j) := rfl

theorem cc_apply (j : ℕ) : cc m a b j = a j - base m (a j + b j) := rfl

theorem armAt_of_lt {k j : ℕ} (hj : j < d) :
    armAt m d a b k j = base m (a j + b j) + cmove (rr m a b) d (cc m a b) k j := by
  simp only [armAt, if_pos hj]

theorem legAt_of_lt {k j : ℕ} (hj : j < d) :
    legAt m d a b k j = a j + b j - (base m (a j + b j) + cmove (rr m a b) d (cc m a b) k j) := by
  simp only [legAt, if_pos hj]

theorem base_le_of_not {s x : ℕ} (h : ¬ InBlock m s x) : base m s ≤ x := by
  unfold InBlock at h; unfold base; omega

theorem cc_le_rr (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    ∀ j < d, cc m a b j ≤ rr m a b j := fun j hj => by
  have := base_le_of_not (hnb j hj); unfold cc rr; omega

theorem cmove_le_rr (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) {j : ℕ} (hj : j < d) :
    base m (a j + b j) + cmove (rr m a b) d (cc m a b) k j ≤ a j + b j := by
  have h1 := cmove_le (rr m a b) k (cc_le_rr hnb) j hj
  have h2 := base_le_of_not (hnb j hj)
  rw [rr_apply] at h1; omega

theorem armAt_add_legAt (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) {j : ℕ}
    (hj : j < d) : armAt m d a b k j + legAt m d a b k j = a j + b j := by
  have := cmove_le_rr hnb k hj
  simp only [armAt, legAt, if_pos hj]; omega

theorem supp_armAt (ha : Supp d a) (k : ℕ) : Supp d (armAt m d a b k) := fun j hj => by
  simp only [armAt, if_neg (show ¬ j < d by omega)]; exact ha j hj

theorem supp_legAt (hb : Supp d b) (k : ℕ) : Supp d (legAt m d a b k) := fun j hj => by
  simp only [legAt, if_neg (show ¬ j < d by omega)]; exact hb j hj

theorem armAt_self (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    armAt m d a b (sig m d a b).2 = a := by
  funext j
  unfold armAt sig
  rw [cmove_self _ (cc_le_rr hnb)]
  split_ifs with hj
  · have := base_le_of_not (hnb j hj); unfold cc; omega
  · rfl

theorem legAt_self (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    legAt m d a b (sig m d a b).2 = b := by
  funext j
  unfold legAt sig
  rw [cmove_self _ (cc_le_rr hnb)]
  split_ifs with hj
  · have := base_le_of_not (hnb j hj); unfold cc; omega
  · rfl

theorem notInBlock_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) :
    ∀ j < d, ¬ InBlock m (armAt m d a b k j + legAt m d a b k j) (armAt m d a b k j) := by
  intro j hj
  rw [armAt_add_legAt hnb k hj]
  unfold InBlock
  simp only [armAt, if_pos hj]
  unfold base; omega

theorem rr_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) :
    ∀ j < d, rr m (armAt m d a b k) (legAt m d a b k) j = rr m a b j := fun j hj => by
  unfold rr; rw [armAt_add_legAt hnb k hj]

theorem cc_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (k : ℕ) :
    ∀ j < d, cc m (armAt m d a b k) (legAt m d a b k) j = cmove (rr m a b) d (cc m a b) k j :=
  fun j hj => by
    rw [cc_apply, armAt_add_legAt hnb k hj, armAt_of_lt hj]; omega

theorem sig_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sig m d a b).1 + (sig m d a b).2) :
    sig m d (armAt m d a b k) (legAt m d a b k) =
      ((sig m d a b).1 + (sig m d a b).2 - k, k) := by
  unfold sig
  rw [scan_congr₂ (rr_at hnb k) (cc_at hnb k)]
  exact scan_cmove _ (cc_le_rr hnb) hk

theorem armAt_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k k' : ℕ}
    (hk : k ≤ (sig m d a b).1 + (sig m d a b).2) (hk' : k' ≤ (sig m d a b).1 + (sig m d a b).2) :
    armAt m d (armAt m d a b k) (legAt m d a b k) k' = armAt m d a b k' := by
  funext j
  by_cases hj : j < d
  · have e := cmove_congr₂ k' (rr_at hnb k) (cc_at hnb k) j hj
    rw [armAt_of_lt (a := armAt m d a b k) (b := legAt m d a b k) hj, armAt_add_legAt hnb k hj,
      e, cmove_cmove _ (cc_le_rr hnb) hk hk', armAt_of_lt hj]
  · simp only [armAt, if_neg hj]

theorem legAt_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k k' : ℕ}
    (hk : k ≤ (sig m d a b).1 + (sig m d a b).2) (hk' : k' ≤ (sig m d a b).1 + (sig m d a b).2) :
    legAt m d (armAt m d a b k) (legAt m d a b k) k' = legAt m d a b k' := by
  funext j
  by_cases hj : j < d
  · have e := cmove_congr₂ k' (rr_at hnb k) (cc_at hnb k) j hj
    rw [legAt_of_lt (a := armAt m d a b k) (b := legAt m d a b k) hj, armAt_add_legAt hnb k hj,
      e, cmove_cmove _ (cc_le_rr hnb) hk hk', legAt_of_lt hj]
  · simp only [legAt, if_neg hj]

/-- One step of the rule at position `k`. -/
theorem crystalMove_at (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hc : CrystalAt m d a b)
    {k : ℕ} (hk : InBlock m ((sig m d a b).1 + (sig m d a b).2) k) :
    crystalMove m (dlist d (armAt m d a b k) (legAt m d a b k)) =
      dlist d (armAt m d a b (rot m k)) (legAt m d a b (rot m k)) := by
  have hk0 := le_of_inBlock hk
  have hA := supp_armAt (b := b) (m := m) ha k
  have hB := supp_legAt (a := a) (m := m) hb k
  have hsig := sig_at hc.1 hk0
  have hc' : CrystalAt m d (armAt m d a b k) (legAt m d a b k) := by
    refine ⟨notInBlock_at hc.1 k, ?_⟩
    rw [hsig]; simp only
    rw [show (sig m d a b).1 + (sig m d a b).2 - k + k = (sig m d a b).1 + (sig m d a b).2 by
      omega]
    exact hk
  unfold crystalMove
  rw [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB, if_pos hc', hsig]
  simp only
  rw [armAt_at hc.1 hk0 (le_of_inBlock (inBlock_rot hm hk)),
    legAt_at hc.1 hk0 (le_of_inBlock (inBlock_rot hm hk))]

theorem crystalMove_iterate_dlist (hm : 0 < m) (ha : Supp d a) (hb : Supp d b)
    (hc : CrystalAt m d a b) (j : ℕ) :
    (crystalMove m)^[j] (dlist d a b) =
      dlist d (armAt m d a b ((rot m)^[j] (sig m d a b).2))
        (legAt m d a b ((rot m)^[j] (sig m d a b).2)) := by
  induction j with
  | zero => simp only [Function.iterate_zero, id, armAt_self hc.1, legAt_self hc.1]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, crystalMove_at hm ha hb hc (iterate_inBlock hm hc.2 j),
      Function.iterate_succ_apply']

/-- Rank at position `k`. -/
theorem lrank_at (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) {k : ℕ}
    (hk : k ≤ (sig m d a b).1 + (sig m d a b).2) :
    (lrank (dlist d (armAt m d a b k) (legAt m d a b k)) : ℤ) =
      ∑ j ∈ range d, (2 * (base m (a j + b j) : ℤ) - ((a j + b j : ℕ) : ℤ)) +
        2 * ((∑ j ∈ range d, (cc m a b j : ℤ)) + k - (sig m d a b).2) := by
  have hS : ∑ j ∈ range d, (cmove (rr m a b) d (cc m a b) k j : ℤ) =
      ∑ j ∈ range d, (cc m a b j : ℤ) + k - (sig m d a b).2 :=
    sum_cmove (rr m a b) (cc_le_rr hnb) hk
  have hA : ∑ j ∈ range d, (armAt m d a b k j : ℤ) =
      ∑ j ∈ range d, (base m (a j + b j) : ℤ) +
        ∑ j ∈ range d, (cmove (rr m a b) d (cc m a b) k j : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [armAt_of_lt (Finset.mem_range.1 hj)]; push_cast; ring
  have hB : ∑ j ∈ range d, (legAt m d a b k j : ℤ) =
      ∑ j ∈ range d, ((a j + b j : ℕ) : ℤ) - ∑ j ∈ range d, (base m (a j + b j) : ℤ) -
        ∑ j ∈ range d, (cmove (rr m a b) d (cc m a b) k j : ℤ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := cmove_le_rr hnb k (Finset.mem_range.1 hj)
    rw [legAt_of_lt (Finset.mem_range.1 hj), Nat.cast_sub this]; push_cast; ring
  rw [lrank_dlist, Nat.cast_sum, Nat.cast_sum, hA, hB, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hS]
  ring

end box

/-- **Order `m`.** On every partition, applying the crystal rule `m` times is the identity. -/
theorem crystalMove_iterate_self {m : ℕ} (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : (crystalMove m)^[m] l = l := by
  by_cases h : CrystalAt m (durf l) (armOf l) (legOf l)
  · conv_lhs => rw [← dlist_data hs hpos]
    rw [crystalMove_iterate_dlist hm (armOf_supp l) (legOf_supp l) h m, rot_iterate_self hm,
      armAt_self h.1, legAt_self h.1, dlist_data hs hpos]
  · have : ∀ j, (crystalMove m)^[j] l = l := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]; unfold crystalMove; rw [if_neg h]
    exact this m

/-- The crystal rule keeps partitions of `n` as partitions of `n`. -/
theorem crystalMove_valid {m : ℕ} {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    (crystalMove m l).Sorted (· ≥ ·) ∧ (∀ x ∈ crystalMove m l, 0 < x) ∧
      (crystalMove m l).sum = l.sum := by
  unfold crystalMove
  split_ifs with h
  · refine ⟨dlist_sorted _ _ _, fun x hx => dlist_pos hx, ?_⟩
    conv_rhs => rw [← dlist_data hs hpos]
    rw [dlist_sum, dlist_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [armAt_add_legAt h.1 _ (Finset.mem_range.1 hk)]
  · exact ⟨hs, hpos, rfl⟩

/-- **Rank.** On its domain the crystal rule raises Dyson's rank by `1` modulo `m`. -/
theorem lrank_crystalMove {m : ℕ} (hm : Odd m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (h : CrystalAt m (durf l) (armOf l) (legOf l)) :
    ((lrank (crystalMove m l) : ℤ) : ZMod m) = ((lrank l : ℤ) : ZMod m) + 1 := by
  have hm0 : 0 < m := hm.pos
  set d := durf l
  set F := (sig m d (armOf l) (legOf l)).2
  have hF : F ≤ (sig m d (armOf l) (legOf l)).1 + F := Nat.le_add_left _ _
  have hR : rot m F ≤ (sig m d (armOf l) (legOf l)).1 + F := le_of_inBlock (inBlock_rot hm0 h.2)
  have e1 : crystalMove m l = dlist d (armAt m d (armOf l) (legOf l) (rot m F))
      (legAt m d (armOf l) (legOf l) (rot m F)) := by
    unfold crystalMove; rw [if_pos h]
  have e0 : l = dlist d (armAt m d (armOf l) (legOf l) F) (legAt m d (armOf l) (legOf l) F) := by
    rw [armAt_self h.1, legAt_self h.1, dlist_data hs hpos]
  have r1 := lrank_at h.1 hR
  have r0 := lrank_at h.1 hF
  rw [e1]
  conv_rhs => rw [e0]
  rw [r1, r0]
  push_cast
  linear_combination two_rot hm F

/-! ### The crystal permutation of `Nat.Partition n` -/

/-- The crystal rule on partitions of `n`. -/
def crystalFun (m n : ℕ) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (crystalMove m (sortedParts p))
    (crystalMove_valid (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(crystalMove_valid (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_crystalFun (m : ℕ) {n : ℕ} (p : Nat.Partition n) :
    sortedParts (crystalFun m n p) = crystalMove m (sortedParts p) :=
  sortedParts_toPartition (crystalMove_valid (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem sortedParts_crystalFun_iterate (m : ℕ) {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    sortedParts ((crystalFun m n)^[j] p) = (crystalMove m)^[j] (sortedParts p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sortedParts_crystalFun, ih]

theorem crystalFun_iterate_self {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) :
    (crystalFun m n)^[m] p = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_crystalFun_iterate,
    crystalMove_iterate_self hm (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

/-- **The crystal permutation** of the partitions of `n`. -/
def crystalPerm (m n : ℕ) (hm : 0 < m) : Equiv.Perm (Nat.Partition n) where
  toFun := crystalFun m n
  invFun := (crystalFun m n)^[m - 1]
  left_inv p := by
    show (crystalFun m n)^[m - 1] (crystalFun m n p) = p
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
      crystalFun_iterate_self hm]
  right_inv p := by
    show crystalFun m n ((crystalFun m n)^[m - 1] p) = p
    rw [← Function.iterate_succ_apply' (crystalFun m n) (m - 1) p, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, crystalFun_iterate_self hm]

/-- The partitions the crystal rule moves. -/
def CrystalDomain (m : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  CrystalAt m (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p))

instance (m : ℕ) {n : ℕ} : DecidablePred (CrystalDomain m (n := n)) := fun _ =>
  inferInstanceAs (Decidable (CrystalAt _ _ _ _))

/-- **Order `m`.** -/
theorem crystalPerm_pow (m n : ℕ) (hm : 0 < m) : crystalPerm m n hm ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  exact crystalFun_iterate_self hm p

/-- **Rank.** For odd `m`, on its domain the crystal permutation raises rank by `1` mod `m`. -/
theorem rank_crystalPerm {m n : ℕ} (hm : Odd m) {p : Nat.Partition n} (h : CrystalDomain m p) :
    ((rank (crystalPerm m n hm.pos p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  show ((rank (crystalFun m n p) : ℤ) : ZMod m) = _
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_crystalFun]
  exact lrank_crystalMove hm (sortedParts_sorted p) (sortedParts_pos p) h

theorem crystalPerm_of_not {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n}
    (h : ¬ CrystalDomain m p) : crystalPerm m n hm p = p := by
  show crystalFun m n p = p
  have h' : ¬ CrystalAt m (durf (sortedParts p)) (armOf (sortedParts p))
      (legOf (sortedParts p)) := h
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_crystalFun]
  unfold crystalMove; rw [if_neg h', coe_sortedParts]

/-- The crystal rule maps its domain into itself. -/
theorem crystalDomain_crystalPerm {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n}
    (h : CrystalDomain m p) : CrystalDomain m (crystalPerm m n hm p) := by
  show CrystalDomain m (crystalFun m n p)
  unfold CrystalDomain at h ⊢
  rw [sortedParts_crystalFun]
  set l := sortedParts p
  have e1 := crystalMove_iterate_dlist hm (armOf_supp l) (legOf_supp l) h 1
  rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p)] at e1
  have hk := inBlock_rot hm h.2
  have hA := supp_armAt (m := m) (b := legOf l) (armOf_supp l) (rot m (sig m (durf l) (armOf l) (legOf l)).2)
  have hB := supp_legAt (m := m) (a := armOf l) (legOf_supp l) (rot m (sig m (durf l) (armOf l) (legOf l)).2)
  rw [e1, Function.iterate_one, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
  refine ⟨notInBlock_at h.1 _, ?_⟩
  rw [sig_at h.1 (le_of_inBlock hk)]
  simp only
  rw [show (sig m (durf l) (armOf l) (legOf l)).1 + (sig m (durf l) (armOf l) (legOf l)).2 -
      rot m (sig m (durf l) (armOf l) (legOf l)).2 + rot m (sig m (durf l) (armOf l) (legOf l)).2 =
      (sig m (durf l) (armOf l) (legOf l)).1 + (sig m (durf l) (armOf l) (legOf l)).2 by
    have := le_of_inBlock hk; omega]
  exact hk

theorem crystalDomain_crystalPerm_iff {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) :
    CrystalDomain m p ↔ CrystalDomain m (crystalPerm m n hm p) := by
  refine ⟨crystalDomain_crystalPerm hm, fun h => ?_⟩
  by_contra hp
  rw [crystalPerm_of_not hm hp] at h
  exact hp h

/-- The two domains are disjoint. -/
theorem not_blockDomain_of_crystalDomain {m n : ℕ} {p : Nat.Partition n}
    (h : CrystalDomain m p) : ¬ BlockDomain m p := fun ⟨i, hi, hb⟩ => h.1 i hi hb

/-- **Equidistribution on the crystal domain, for every `n`.** -/
theorem crystalDomain_equidistributed {m : ℕ} (hm : Odd m) (n : ℕ) (a b : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // CrystalDomain m p} =>
        ((rank p.1 : ℤ) : ZMod m) = a).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // CrystalDomain m p} =>
        ((rank p.1 : ℤ) : ZMod m) = b).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  let σ : Equiv.Perm {p : Nat.Partition n // CrystalDomain m p} :=
    (crystalPerm m n hm.pos).subtypePerm (crystalDomain_crystalPerm_iff hm.pos)
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ
    (fun p => rank_crystalPerm hm p.2) a b

/-! ### The two rules together -/

/-- Block rule, then crystal rule: an explicit rank cycle on the union of the two domains. -/
def stage2Perm (m n : ℕ) (hm : 0 < m) : Equiv.Perm (Nat.Partition n) :=
  (blockPerm m n hm).trans (crystalPerm m n hm)

/-- Where `stage2Perm` acts. -/
def Stage2Domain (m : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  BlockDomain m p ∨ CrystalDomain m p

instance (m : ℕ) {n : ℕ} : DecidablePred (Stage2Domain m (n := n)) := fun _ =>
  inferInstanceAs (Decidable (_ ∨ _))

theorem stage2Perm_of_block {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n} (h : BlockDomain m p) :
    stage2Perm m n hm p = blockPerm m n hm p := by
  show crystalPerm m n hm (blockPerm m n hm p) = _
  exact crystalPerm_of_not hm fun hc =>
    not_blockDomain_of_crystalDomain hc (blockDomain_blockPerm hm h)

theorem stage2Perm_of_crystal {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n}
    (h : CrystalDomain m p) : stage2Perm m n hm p = crystalPerm m n hm p := by
  show crystalPerm m n hm (blockPerm m n hm p) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_crystalDomain h)]

theorem stage2Perm_of_not {m n : ℕ} (hm : 0 < m) {p : Nat.Partition n}
    (h : ¬ Stage2Domain m p) : stage2Perm m n hm p = p := by
  show crystalPerm m n hm (blockPerm m n hm p) = _
  rw [blockPerm_of_not hm (fun hb => h (Or.inl hb)), crystalPerm_of_not hm (fun hc => h (Or.inr hc))]

theorem stage2Domain_iff {m n : ℕ} (hm : 0 < m) (p : Nat.Partition n) :
    Stage2Domain m p ↔ Stage2Domain m (stage2Perm m n hm p) := by
  constructor
  · rintro (h | h)
    · rw [stage2Perm_of_block hm h]; exact Or.inl (blockDomain_blockPerm hm h)
    · rw [stage2Perm_of_crystal hm h]; exact Or.inr (crystalDomain_crystalPerm hm h)
  · intro h
    by_contra hp
    rw [stage2Perm_of_not hm hp] at h
    exact hp h

/-- **Order `m`.** -/
theorem stage2Perm_pow (m n : ℕ) (hm : 0 < m) : stage2Perm m n hm ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  have key : ∀ j, (stage2Perm m n hm)^[j] p =
      if BlockDomain m p then (blockPerm m n hm)^[j] p else (crystalPerm m n hm)^[j] p := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      split_ifs with hb
      · apply stage2Perm_of_block
        have : ∀ k, BlockDomain m ((blockPerm m n hm)^[k] p) := by
          intro k; induction k with
          | zero => exact hb
          | succ k ihk => rw [Function.iterate_succ_apply']; exact blockDomain_blockPerm hm ihk
        exact this j
      · by_cases hc : CrystalDomain m p
        · apply stage2Perm_of_crystal
          have : ∀ k, CrystalDomain m ((crystalPerm m n hm)^[k] p) := by
            intro k; induction k with
            | zero => exact hc
            | succ k ihk =>
              rw [Function.iterate_succ_apply']; exact crystalDomain_crystalPerm hm ihk
          exact this j
        · have : ∀ k, (crystalPerm m n hm)^[k] p = p := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply', ihk, crystalPerm_of_not hm hc]
          rw [this j, crystalPerm_of_not hm hc]
          exact stage2Perm_of_not hm (by rintro (h | h) <;> contradiction)
  rw [key]
  split_ifs
  · rw [Equiv.Perm.iterate_eq_pow, blockPerm_pow, Equiv.Perm.one_apply]
  · rw [Equiv.Perm.iterate_eq_pow, crystalPerm_pow, Equiv.Perm.one_apply]

/-- **Rank.** -/
theorem rank_stage2Perm {m n : ℕ} (hm : Odd m) {p : Nat.Partition n} (h : Stage2Domain m p) :
    ((rank (stage2Perm m n hm.pos p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  rcases h with h | h
  · rw [stage2Perm_of_block hm.pos h]; exact rank_blockPerm hm h
  · rw [stage2Perm_of_crystal hm.pos h]; exact rank_crystalPerm hm h

/-- **Equidistribution on the union of the two domains, for every `n`.** -/
theorem stage2Domain_equidistributed {m : ℕ} (hm : Odd m) (n : ℕ) (a b : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // Stage2Domain m p} =>
        ((rank p.1 : ℤ) : ZMod m) = a).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // Stage2Domain m p} =>
        ((rank p.1 : ℤ) : ZMod m) = b).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  classical
  let σ : Equiv.Perm {p : Nat.Partition n // Stage2Domain m p} :=
    (stage2Perm m n hm.pos).subtypePerm (stage2Domain_iff hm.pos)
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ
    (fun p => rank_stage2Perm hm p.2) a b

end OPAC001
