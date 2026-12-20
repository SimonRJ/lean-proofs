module

public import ChipFiring.Grid
public import ChipFiring.Threshold

@[expose] public section

/-!
# OPAC-006: the Base Lemma (averaging certificate)

This is the Base Lemma of design-10 §3 (cross-checked against design-9
§§1–2): just before the first diamond move at a site `σ ≤ 0`, the number
of complement chips strictly left of `σ` is at most `2d - P + 1`, where
`d = σ + m - 1`.  Equivalently at least `P - 1` of the small chips are
already strictly left of `σ`.

## Parameter translation

The design notes use `m` with `4m - 1` chips; the Lean parameter is
`k` with `m = k + 1` and labels `Fin (4k + 3)` (see `Basic.lean`).
The translation used here is:

* `σ ≤ 0` is written `σ = d - k` for a natural `d ≤ k`, so
  `d = σ + k = σ + m - 1` is the design notes' `d`;
* the first (`j = 1`) diamond move at `σ` is `τ(x, y)` with
  `x = d`, `y = m - 1 = k` (so `x - y = σ` and `max x y = m - 1`),
  i.e. the snapshot time is `S.diamondTime hterm d k`;
* `1 ≤ P ≤ σ + m` becomes `1 ≤ P ≤ d + 1`;
* `S_P`, the smallest `2P - 1` chips, is `{x | x.val < 2P - 1}`, which
  for `P ≤ m` is also `{x | groupIndex x < P}` (proved below as
  `groupIndex_lt_iff_val_lt`); its complement `comp` has
  `K' = 4m - 2P = 4k + 4 - 2P` chips;
* `h = 1 - σ = k - d + 1`, the averaging length is
  `ℓ = d - ⌊(P + 1) / 2⌋ + 1` (the design notes' `k`, renamed to avoid
  clashing with the Lean parameter), the absolute barrier radius is
  `r₀ = m - ⌊(P + 1) / 2⌋ = k + 1 - ⌊(P + 1) / 2⌋ = h + ℓ - 1`, and
  the barrier slope is `τ = 2⌊(P + 1) / 2⌋ + 1 - P ∈ {1, 2}`
  (`τ = 2` for `P` odd, `τ = 1` for `P` even), with
  `2ℓ - 2 + τ = 2d - P + 1`.

## Proof outline

The dominance coupling of `Threshold.lean` is generalised to a barrier
with slope `τ ∈ {1, 2}` (`barrierTau`), which is what allows the
absolute barrier at the single radius `r₀` with
`K' ≤ 4r₀ - 2 + 2τ`.  It is run on the mirrored sequence
`S.reverse` for the largest `K'` chips.  Summing the `ℓ` slack cuts at
thresholds `h, …, h + ℓ - 1` telescopes; each complement chip left of
`σ` is either left of `σ - s` or in the west interval `[σ - s, σ)`,
whose total chip count is bounded by the flux identity
`total_{<s} = f_s - f_{s-1}` (`s ≤ 0`), the exact values
`f_σ = d(d + 1)`, `f_{σ-1} = d(d - 1)` at base time, and the west
stage bound `f_{σ-ℓ} ≤ (d - ℓ + 1)(d - ℓ)` from diamond antitonicity.
Combining gives `ℓ · comp_left ≤ ℓ(2ℓ - 2 + τ) = ℓ(2d - P + 1)`.
-/

namespace ChipFiring

/-! ## The slope-`τ` barrier -/

/-- The odometer barrier with slope `τ`:
`U i = (H - |i|) (H - |i| - 1) + τ (H - |i|)` for `|i| < H`, and `0`
for `|i| ≥ H` (the formula also gives `0` at `|i| = H`).
`Threshold.barrier` is the case `τ = 0`. -/
def barrierTau (τ H : ℕ) (i : ℤ) : ℤ :=
  if 0 < (H : ℤ) - |i| then
    ((H : ℤ) - |i|) * ((H : ℤ) - |i| - 1) + (τ : ℤ) * ((H : ℤ) - |i|)
  else 0

theorem barrierTau_nonneg (τ H : ℕ) (i : ℤ) : 0 ≤ barrierTau τ H i := by
  unfold barrierTau
  split_ifs with hd
  · have hτ : (0 : ℤ) ≤ (τ : ℤ) := by exact_mod_cast Nat.zero_le τ
    have hd1 : (1 : ℤ) ≤ (H : ℤ) - |i| := hd
    nlinarith [mul_nonneg hτ (le_of_lt hd)]
  · exact le_refl 0

/-- Explicit formula at nonnegative sites `i ≤ H`. -/
theorem barrierTau_of_nonneg_le {τ H : ℕ} {i : ℤ} (hi : 0 ≤ i)
    (hHi : i ≤ (H : ℤ)) :
    barrierTau τ H i
      = ((H : ℤ) - i) * ((H : ℤ) - i - 1) + (τ : ℤ) * ((H : ℤ) - i) := by
  unfold barrierTau
  rw [abs_of_nonneg hi]
  split_ifs with hd
  · rfl
  · have : (H : ℤ) - i = 0 := by omega
    rw [this]
    norm_num

theorem barrierTau_eq_zero_of_le {τ H : ℕ} {i : ℤ} (hi : 0 ≤ i)
    (hHi : (H : ℤ) ≤ i) : barrierTau τ H i = 0 := by
  unfold barrierTau
  rw [abs_of_nonneg hi, ite_eq_right (by omega)]

theorem barrierTau_neg (τ H : ℕ) (i : ℤ) :
    barrierTau τ H (-i) = barrierTau τ H i := by
  simp [barrierTau, abs_neg]

/-- The slope-`τ` barrier inequality at nonnegative sites: if
`τ ≤ 2` and `K ≤ 4H - 2 + 2τ` then
`K·δ_{i0} - 2 U i + U (i - 1) + U (i + 1) ≤ 2`.
The hypothesis `τ ≤ 2` is used exactly at the boundary `i = H`, where
the left side equals `τ`; the bound on `K` is used at `i = 0`. -/
theorem barrierTau_ineq_of_nonneg {K τ H : ℕ} (hH : 1 ≤ H) (hτ : τ ≤ 2)
    (hK : (K : ℤ) ≤ 4 * (H : ℤ) - 2 + 2 * (τ : ℤ)) {i : ℤ} (hi : 0 ≤ i) :
    (if i = 0 then (K : ℤ) else 0)
      - 2 * barrierTau τ H i + barrierTau τ H (i - 1)
      + barrierTau τ H (i + 1) ≤ 2 := by
  have hτ' : (τ : ℤ) ≤ 2 := by exact_mod_cast hτ
  have hH' : (1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
  by_cases hi0 : i = 0
  · subst hi0
    have hb0 := barrierTau_of_nonneg_le (τ := τ) (H := H) (i := 0)
      le_rfl (by omega)
    have hb1 := barrierTau_of_nonneg_le (τ := τ) (H := H) (i := 1)
      (by norm_num) (by omega)
    have hbm1 : barrierTau τ H (0 - 1) = barrierTau τ H 1 := by
      simpa using barrierTau_neg τ H 1
    have hbp1 : barrierTau τ H (0 + 1) = barrierTau τ H 1 := by norm_num
    rw [ite_eq_left rfl, hb0, hbm1, hbp1, hb1]
    nlinarith [hK]
  · have hi1 : 1 ≤ i := by omega
    rw [ite_eq_right hi0]
    by_cases hHi : i ≤ (H : ℤ) - 1
    · -- Interior (including `i = H - 1`): the formula applies at all
      -- three sites and the second difference is exactly `2`.
      have e1 := barrierTau_of_nonneg_le (τ := τ) (H := H) (i := i)
        hi (by omega)
      have e2 := barrierTau_of_nonneg_le (τ := τ) (H := H) (i := i - 1)
        (by omega) (by omega)
      have e3 := barrierTau_of_nonneg_le (τ := τ) (H := H) (i := i + 1)
        (by omega) (by omega)
      rw [e1, e2, e3]
      nlinarith
    · by_cases hiH : i = (H : ℤ)
      · -- Boundary: the left side is `τ ≤ 2`.
        have e1 : barrierTau τ H i = 0 :=
          barrierTau_eq_zero_of_le hi (by omega)
        have e2 : barrierTau τ H (i + 1) = 0 :=
          barrierTau_eq_zero_of_le (by omega) (by omega)
        have e3 : barrierTau τ H (i - 1) = (τ : ℤ) := by
          have h := barrierTau_of_nonneg_le (τ := τ) (H := H) (i := i - 1)
            (by omega) (by omega)
          have hd : (H : ℤ) - (i - 1) = 1 := by omega
          rw [hd] at h
          simpa using h
        rw [e1, e2, e3]
        linarith [hτ']
      · -- Outside: all three values vanish.
        have e1 : barrierTau τ H i = 0 :=
          barrierTau_eq_zero_of_le hi (by omega)
        have e2 : barrierTau τ H (i + 1) = 0 :=
          barrierTau_eq_zero_of_le (by omega) (by omega)
        have e3 : barrierTau τ H (i - 1) = 0 :=
          barrierTau_eq_zero_of_le (by omega) (by omega)
        rw [e1, e2, e3]
        norm_num

/-- The slope-`τ` barrier inequality at every site. -/
theorem barrierTau_ineq {K τ H : ℕ} (hH : 1 ≤ H) (hτ : τ ≤ 2)
    (hK : (K : ℤ) ≤ 4 * (H : ℤ) - 2 + 2 * (τ : ℤ)) (i : ℤ) :
    (if i = 0 then (K : ℤ) else 0)
      - 2 * barrierTau τ H i + barrierTau τ H (i - 1)
      + barrierTau τ H (i + 1) ≤ 2 := by
  by_cases hi : 0 ≤ i
  · exact barrierTau_ineq_of_nonneg hH hτ hK hi
  · have hi' : i < 0 := by omega
    have h := barrierTau_ineq_of_nonneg hH hτ hK (i := -i) (by omega)
    have e1 : barrierTau τ H (-i) = barrierTau τ H i :=
      barrierTau_neg τ H i
    have e2 : barrierTau τ H (-i - 1) = barrierTau τ H (i + 1) := by
      have : -i - 1 = -(i + 1) := by ring
      rw [this, barrierTau_neg]
    have e3 : barrierTau τ H (-i + 1) = barrierTau τ H (i - 1) := by
      have : -i + 1 = -(i - 1) := by ring
      rw [this, barrierTau_neg]
    rw [e1, e2, e3] at h
    have hne : i ≠ 0 := ne_of_lt hi'
    have hne' : -i ≠ 0 := by omega
    rw [ite_eq_right hne'] at h
    rw [ite_eq_right hne]
    linarith

/-! ## The dominance coupling for a general barrier -/

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k)

/-- The coupling invariant of `Threshold.lean` (`exists_auxTail`),
generalised to any nonnegative barrier `B` satisfying the barrier
inequality: at every time there is an auxiliary odometer `u` bounded
by `B` whose right tails dominate those of the `K` smallest chips.
The proof is the same tight/non-tight/mixed case analysis. -/
theorem exists_auxTail_of_barrier {K : ℕ} {B : ℤ → ℤ}
    (hBnn : ∀ i, 0 ≤ B i)
    (hBineq : ∀ i, (if i = 0 then (K : ℤ) else 0)
      - 2 * B i + B (i - 1) + B (i + 1) ≤ 2)
    (t : ℕ) (ht : t ≤ S.T) :
    ∃ u : ℤ → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ B i)
      ∧ ∀ j, tailCount K (S.pos t) j ≤ auxTail K u j := by
  induction t with
  | zero =>
    refine ⟨0, fun i => ⟨by simp, by simpa using hBnn i⟩, fun j => ?_⟩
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
            have hueq : u (S.site t) = B (S.site t) := by omega
            have h3 := S.three_le_tailCount_sub htT hc
            have hdom := hd (S.site t)
            have hα := auxTail_sub_auxTail_add_one K u (S.site t)
            have hbar := hBineq (S.site t)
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

/-- The coupling with the slope-`τ` absolute barrier: for `τ ≤ 2` and
`K ≤ 4H - 2 + 2τ`, the auxiliary odometer is bounded by
`barrierTau τ H`.  This is design-5 §5's absolute barrier; unlike
`exists_auxTail` it does not force the tail at `H` to vanish when
`τ > 0`, which is exactly the slack the Base Lemma needs. -/
theorem exists_auxTail_barrierTau {K τ H : ℕ} (hH : 1 ≤ H) (hτ : τ ≤ 2)
    (hK : (K : ℤ) ≤ 4 * (H : ℤ) - 2 + 2 * (τ : ℤ))
    (t : ℕ) (ht : t ≤ S.T) :
    ∃ u : ℤ → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ barrierTau τ H i)
      ∧ ∀ j, tailCount K (S.pos t) j ≤ auxTail K u j :=
  S.exists_auxTail_of_barrier (fun i => barrierTau_nonneg τ H i)
    (fun i => barrierTau_ineq hH hτ hK i) t ht

end MoveSeq

/-! ## Left counts and the total-flux identity -/

/-- Indicator of a chip sitting strictly left of `s`. -/
def leftInd {k : ℕ} (pos : Label k → ℤ) (s : ℤ) (x : Label k) : ℤ :=
  if pos x < s then 1 else 0

/-- `totalLeftCount pos s = #{x : pos x < s}`, as an integer. -/
def totalLeftCount {k : ℕ} (pos : Label k → ℤ) (s : ℤ) : ℤ :=
  ∑ x, leftInd pos s x

/-- Indicator of a complement chip (label `≥ 2P - 1`, i.e. outside the
smallest `2P - 1` chips) sitting strictly left of `s`. -/
def compInd {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (s : ℤ) (x : Label k) : ℤ :=
  if 2 * P - 1 ≤ x.val ∧ pos x < s then 1 else 0

/-- `compLeftCount P pos s = #{x : 2P - 1 ≤ x.val ∧ pos x < s}`:
complement chips strictly left of `s`. -/
def compLeftCount {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (s : ℤ) : ℤ :=
  ∑ x, compInd P pos s x

/-- Indicator of a small chip (label `< 2P - 1`) sitting strictly left
of `s`. -/
def smallInd {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (s : ℤ) (x : Label k) : ℤ :=
  if x.val < 2 * P - 1 ∧ pos x < s then 1 else 0

/-- `smallLeftCount P pos s = #{x : x.val < 2P - 1 ∧ pos x < s}`:
small chips strictly left of `s`. -/
def smallLeftCount {k : ℕ} (P : ℕ) (pos : Label k → ℤ) (s : ℤ) : ℤ :=
  ∑ x, smallInd P pos s x

/-- Indicator of a chip in the half-open interval `[a, b)`. -/
def intervalInd {k : ℕ} (pos : Label k → ℤ) (a b : ℤ) (x : Label k) : ℤ :=
  if a ≤ pos x ∧ pos x < b then 1 else 0

/-- `intervalCount pos a b = #{x : a ≤ pos x ∧ pos x < b}`. -/
def intervalCount {k : ℕ} (pos : Label k → ℤ) (a b : ℤ) : ℤ :=
  ∑ x, intervalInd pos a b x

theorem totalLeftCount_nonneg {k : ℕ} (pos : Label k → ℤ) (s : ℤ) :
    0 ≤ totalLeftCount pos s := by
  unfold totalLeftCount leftInd
  exact Finset.sum_nonneg fun x _ => by split <;> norm_num

theorem compLeftCount_nonneg {k P : ℕ} (pos : Label k → ℤ) (s : ℤ) :
    0 ≤ compLeftCount P pos s := by
  unfold compLeftCount compInd
  exact Finset.sum_nonneg fun x _ => by split <;> norm_num

theorem compLeftCount_le_totalLeftCount {k P : ℕ} (pos : Label k → ℤ)
    (s : ℤ) : compLeftCount P pos s ≤ totalLeftCount pos s := by
  unfold compLeftCount totalLeftCount
  apply Finset.sum_le_sum
  intro x _
  unfold compInd leftInd
  split_ifs <;> omega

/-- Small plus complement left counts give the total left count. -/
theorem smallLeftCount_add_compLeftCount {k P : ℕ} (pos : Label k → ℤ)
    (s : ℤ) :
    smallLeftCount P pos s + compLeftCount P pos s
      = totalLeftCount pos s := by
  unfold smallLeftCount compLeftCount totalLeftCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold smallInd compInd leftInd
  split_ifs <;> omega

/-- A complement chip left of `σ` is either left of `σ - s` or in the
west interval `[σ - s, σ)` (where it is counted among all chips). -/
theorem compLeftCount_le_add_intervalCount {k P : ℕ} (pos : Label k → ℤ)
    (σ s : ℤ) :
    compLeftCount P pos σ
      ≤ compLeftCount P pos (σ - s) + intervalCount pos (σ - s) σ := by
  unfold compLeftCount intervalCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  unfold compInd intervalInd
  split_ifs <;> omega

theorem intervalCount_eq_totalLeftCount_sub {k : ℕ} (pos : Label k → ℤ)
    {a b : ℤ} (hab : a ≤ b) :
    intervalCount pos a b = totalLeftCount pos b - totalLeftCount pos a := by
  unfold intervalCount totalLeftCount
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold intervalInd leftInd
  split_ifs <;> omega

/-- For `P ≤ m = k + 1`, the smallest `2P - 1` chips are exactly the
chips in groups `< P`. -/
theorem groupIndex_lt_iff_val_lt {k P : ℕ} (hP : P ≤ k + 1) (x : Label k) :
    groupIndex x < P ↔ x.val < 2 * P - 1 := by
  have hx := x.isLt
  unfold groupIndex
  split_ifs <;> omega

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k)

/-- How the total left count changes in one move: a firing at `s`
sends its `a`-chip into `{< s}`, a firing at `s - 1` sends its
`c`-chip out of `{< s}`, and no other firing crosses the cut. -/
theorem totalLeftCount_succ {t : ℕ} (ht : t < S.T) (s : ℤ) :
    totalLeftCount (S.pos (t + 1)) s
      = totalLeftCount (S.pos t) s
        + (if S.site t = s then 1 else 0)
        - (if S.site t = s - 1 then 1 else 0) := by
  obtain ⟨h1, h2, ha, _hb, hc, _hstep⟩ := S.step t ht
  have hdiff : ∀ x : Label k,
      leftInd (S.pos (t + 1)) s x - leftInd (S.pos t) s x
        = if x ∈ ({S.a t, S.c t} : Finset (Label k)) then
            leftInd (S.pos (t + 1)) s x - leftInd (S.pos t) s x
          else 0 := by
    intro x
    by_cases hx : x ∈ ({S.a t, S.c t} : Finset (Label k))
    · simp [hx]
    · simp only [hx, ite_false]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      unfold leftInd
      rw [S.pos_succ_of_not_mem ht hx]
      simp
  have hsum : totalLeftCount (S.pos (t + 1)) s - totalLeftCount (S.pos t) s
      = ∑ x ∈ ({S.a t, S.c t} : Finset (Label k)),
          (leftInd (S.pos (t + 1)) s x - leftInd (S.pos t) s x) := by
    unfold totalLeftCount
    rw [← Finset.sum_sub_distrib]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      simp [hdiff x, hx]
  have hpair : ∑ x ∈ ({S.a t, S.c t} : Finset (Label k)),
        (leftInd (S.pos (t + 1)) s x - leftInd (S.pos t) s x)
      = (leftInd (S.pos (t + 1)) s (S.a t) - leftInd (S.pos t) s (S.a t))
        + (leftInd (S.pos (t + 1)) s (S.c t)
          - leftInd (S.pos t) s (S.c t)) :=
    Finset.sum_pair (ne_of_lt (h1.trans h2))
  have hda : leftInd (S.pos (t + 1)) s (S.a t) - leftInd (S.pos t) s (S.a t)
      = if S.site t = s then 1 else 0 := by
    unfold leftInd
    rw [S.pos_succ_a ht, ha]
    split_ifs <;> omega
  have hdc : leftInd (S.pos (t + 1)) s (S.c t) - leftInd (S.pos t) s (S.c t)
      = -(if S.site t = s - 1 then 1 else 0) := by
    unfold leftInd
    rw [S.pos_succ_c ht, hc]
    split_ifs <;> omega
  omega

/-- **Total-flux identity**: for `s ≤ 0`, the number of chips strictly
left of `s` after `t` moves is `f_s - f_{s-1}`, the difference of the
firing counts at `s` and `s - 1` (initially no chip is left of `s`). -/
theorem totalLeftCount_eq_firings_sub {t : ℕ} (ht : t ≤ S.T) {s : ℤ}
    (hs : s ≤ 0) :
    totalLeftCount (S.pos t) s
      = (S.firings t s : ℤ) - (S.firings t (s - 1) : ℤ) := by
  induction t with
  | zero =>
    have h0 : totalLeftCount (S.pos 0) s = 0 := by
      unfold totalLeftCount
      apply Finset.sum_eq_zero
      intro x _
      unfold leftInd
      rw [S.start x]
      simp [show ¬ (0 : ℤ) < s by omega]
    rw [h0, S.firings_zero, S.firings_zero]
    norm_num
  | succ t ih =>
    have htT : t < S.T := by omega
    rw [S.totalLeftCount_succ htT s, ih (by omega),
      S.firings_succ t s, S.firings_succ t (s - 1)]
    by_cases h1 : S.site t = s <;> by_cases h2 : S.site t = s - 1 <;>
      simp [h1, h2] <;> omega

end MoveSeq

/-! ## Firing counts at base time -/

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k)

private theorem min_add_one_le_odometer' {x y : ℕ} (hx : x < k + 1)
    (hy : y < k + 1) :
    min x y + 1 ≤ odometer k ((x : ℤ) - y) := by
  have hbase : min x y + 1 ≤ k + 1 - ((x : ℤ) - y).natAbs := by
    have hcast : (((x : ℤ) - y).natAbs : ℤ) = |(x : ℤ) - y| :=
      Int.natCast_natAbs _
    omega
  unfold odometer
  calc min x y + 1 ≤ (min x y + 1) ^ 2 :=
        Nat.le_self_pow (by norm_num) _
    _ ≤ (k + 1 - ((x : ℤ) - y).natAbs) ^ 2 :=
        Nat.pow_le_pow_left hbase 2

/-- Remaining firings at the site of a diamond node that has not yet
occurred: if `t ≤ τ(x, y)` then at least `min x y + 1` firings at site
`x - y` remain at time `t`. -/
theorem odometer_sub_firings_ge_of_le_diamondTime
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {t x y : ℕ}
    (hx : x < k + 1) (hy : y < k + 1)
    (ht : t ≤ S.diamondTime hterm x y) :
    ((min x y + 1 : ℕ) : ℤ)
      ≤ (odometer k ((x : ℤ) - y) : ℤ) - (S.firings t ((x : ℤ) - y) : ℤ) := by
  have hmono := S.firings_mono ht ((x : ℤ) - y)
  have hfir := S.diamondTime_firings hterm hx hy
  have hbound := min_add_one_le_odometer' (k := k) hx hy
  have hle := S.firings_le_odometer
    (le_trans ht (le_of_lt (S.diamondTime_lt hterm hx hy))) ((x : ℤ) - y)
  omega

private theorem odometer_base_site {d : ℕ} (hd : d ≤ k) :
    odometer k ((d : ℤ) - k) = (d + 1) ^ 2 := by
  have hnat : ((d : ℤ) - k).natAbs = k - d := by
    have heq : (d : ℤ) - (k : ℤ) = -((k - d : ℕ) : ℤ) := by
      rw [Nat.cast_sub hd]
      ring
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
  unfold odometer
  rw [hnat]
  congr 1
  omega

private theorem odometer_base_site_sub_one {d : ℕ} (hd : d ≤ k) :
    odometer k (((d : ℤ) - k) - 1) = d ^ 2 := by
  have hnat : (((d : ℤ) - k) - 1).natAbs = k - d + 1 := by
    have heq : ((d : ℤ) - (k : ℤ)) - 1 = -((k - d + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hd]
      push_cast
      ring
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
  unfold odometer
  rw [hnat]
  congr 1
  omega

private theorem odometer_base_site_sub {d ℓ : ℕ} (hd : d ≤ k) (hℓ : ℓ ≤ d) :
    odometer k (((d : ℤ) - k) - (ℓ : ℤ)) = (d - ℓ + 1) ^ 2 := by
  have hnat : (((d : ℤ) - k) - (ℓ : ℤ)).natAbs = k - d + ℓ := by
    have heq : ((d : ℤ) - (k : ℤ)) - (ℓ : ℤ) = -((k - d + ℓ : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hd]
      ring
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
  unfold odometer
  rw [hnat]
  congr 1
  omega

/-- Exact firing count at `σ = d - k` at base time `τ(d, k)`:
`f_σ = d(d + 1)`. -/
theorem firings_diamondTime_base (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {d : ℕ} (hd : d ≤ k) :
    (S.firings (S.diamondTime hterm d k) ((d : ℤ) - k) : ℤ)
      = (d : ℤ) * ((d : ℤ) + 1) := by
  have hfir := S.diamondTime_firings hterm (x := d) (y := k)
    (by omega) (by omega)
  rw [odometer_base_site hd, min_eq_left hd] at hfir
  have hexp : (d + 1) ^ 2 = d * (d + 1) + (d + 1) := by ring
  have hnat : S.firings (S.diamondTime hterm d k) ((d : ℤ) - k)
      = d * (d + 1) := by omega
  rw [hnat]
  push_cast
  ring

/-- Exact firing count at `σ - 1` at base time `τ(d, k)` (for
`d ≥ 1`): `f_{σ-1} = d(d - 1)`.  The count equation at `σ`, where
exactly three chips sit, together with the remaining-firing lower
bounds at `σ - 1` and `σ + 1` coming from the future diamond nodes
`(d - 1, k)` and `(d, k - 1)`, pins the remaining count at `σ - 1`
to exactly `d`. -/
theorem firings_diamondTime_base_sub_one
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ k) :
    (S.firings (S.diamondTime hterm d k) (((d : ℤ) - k) - 1) : ℤ)
      = (d : ℤ) * ((d : ℤ) - 1) := by
  have htT : S.diamondTime hterm d k < S.T :=
    S.diamondTime_lt hterm (by omega) (by omega)
  have ht : S.diamondTime hterm d k ≤ S.T := le_of_lt htT
  have hcount3 : count (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k) = 3 :=
    (S.diamond_grid hterm (x := d) (y := k) (by omega) (by omega)).1
  have hcountEq := S.count_eq_final_add ht ((d : ℤ) - k)
  have hRσ : (odometer k ((d : ℤ) - k) : ℤ)
        - (S.firings (S.diamondTime hterm d k) ((d : ℤ) - k) : ℤ)
      = (d : ℤ) + 1 := by
    have ho : (odometer k ((d : ℤ) - k) : ℤ) = ((d : ℤ) + 1) ^ 2 := by
      rw [odometer_base_site hd]
      push_cast
      ring
    rw [ho, S.firings_diamondTime_base hterm hd]
    ring
  -- Remaining firings at `σ - 1`: future node `(d - 1, k)`.
  have hRminus : (d : ℤ) ≤ (odometer k (((d : ℤ) - k) - 1) : ℤ)
      - (S.firings (S.diamondTime hterm d k) (((d : ℤ) - k) - 1) : ℤ) := by
    have hnode := S.odometer_sub_firings_ge_of_le_diamondTime hterm
      (x := d - 1) (y := k) (by omega) (by omega)
      (le_of_lt (S.diamondTime_lt_of_lt_left hterm (x := d - 1) (x' := d)
        (y := k) (by omega) (by omega) (by omega)))
    have hsite : (((d - 1 : ℕ) : ℤ) - (k : ℤ)) = ((d : ℤ) - k) - 1 := by
      rw [Nat.cast_sub hd1]
      push_cast
      ring
    have hmin : min (d - 1) k + 1 = d := by omega
    rw [hsite, hmin] at hnode
    exact hnode
  -- Remaining firings at `σ + 1`: future node `(d, k - 1)`.
  have hRplus : ((min d (k - 1) + 1 : ℕ) : ℤ)
      ≤ (odometer k (((d : ℤ) - k) + 1) : ℤ)
        - (S.firings (S.diamondTime hterm d k) (((d : ℤ) - k) + 1) : ℤ) := by
    have hnode := S.odometer_sub_firings_ge_of_le_diamondTime hterm
      (x := d) (y := k - 1) (by omega) (by omega)
      (le_of_lt (S.diamondTime_lt_of_lt_right hterm (x := d) (y := k - 1)
        (y' := k) (by omega) (by omega) (by omega)))
    have hsite : ((d : ℤ) - ((k - 1 : ℕ) : ℤ)) = ((d : ℤ) - k) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      ring
    rw [hsite] at hnode
    exact hnode
  have hminplus : min d (k - 1) + 1 = if d < k then d + 1 else k := by
    by_cases hdk : d < k <;> simp [hdk] <;> omega
  have hfinal : finalCount k ((d : ℤ) - k) = if d < k then 2 else 1 := by
    by_cases hdk : d < k
    · rw [ite_eq_left hdk]
      have hnat : ((d : ℤ) - k).natAbs = k - d := by
        have heq : (d : ℤ) - (k : ℤ) = -((k - d : ℕ) : ℤ) := by
          rw [Nat.cast_sub hd]
          ring
        rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
      unfold finalCount
      simp [hnat, show (d : ℤ) - k ≠ 0 by
          have hdk' : (d : ℤ) < (k : ℤ) := by exact_mod_cast hdk
          omega,
        show k - d ≠ k + 1 by omega, show k - d ≤ k + 1 by omega]
    · rw [ite_eq_right hdk]
      have hd_eq : d = k := by omega
      subst hd_eq
      simp [finalCount]
  have hRminus_eq : (odometer k (((d : ℤ) - k) - 1) : ℤ)
        - (S.firings (S.diamondTime hterm d k) (((d : ℤ) - k) - 1) : ℤ)
      = (d : ℤ) := by
    by_cases hdk : d < k <;> simp [hdk] at hminplus hfinal <;> omega
  have ho1 : (odometer k (((d : ℤ) - k) - 1) : ℤ) = (d : ℤ) ^ 2 := by
    rw [odometer_base_site_sub_one hd]
    push_cast
    ring
  have hf : (S.firings (S.diamondTime hterm d k) (((d : ℤ) - k) - 1) : ℤ)
      = (d : ℤ) ^ 2 - (d : ℤ) := by omega
  rw [hf]
  ring

/-- West stage bound at base time `τ(d, k)`: for `1 ≤ ℓ ≤ d`,
`f_{σ-ℓ} ≤ (d - ℓ + 1)(d - ℓ)`, since the diamond node `(d - ℓ, k)`
at site `σ - ℓ` is still in the future, so at least `d - ℓ + 1`
firings remain there. -/
theorem firings_diamondTime_base_sub_le
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {d ℓ : ℕ}
    (hd : d ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ d) :
    (S.firings (S.diamondTime hterm d k) (((d : ℤ) - k) - (ℓ : ℤ)) : ℤ)
      ≤ ((d : ℤ) - (ℓ : ℤ) + 1) * ((d : ℤ) - (ℓ : ℤ)) := by
  have hnode := S.odometer_sub_firings_ge_of_le_diamondTime hterm
    (x := d - ℓ) (y := k) (by omega) (by omega)
    (le_of_lt (S.diamondTime_lt_of_lt_left hterm (x := d - ℓ) (x' := d)
      (y := k) (by omega) (by omega) (by omega)))
  have hsite : (((d - ℓ : ℕ) : ℤ) - (k : ℤ)) = ((d : ℤ) - k) - (ℓ : ℤ) := by
    rw [Nat.cast_sub hℓ]
    ring
  have hmin : min (d - ℓ) k + 1 = d - ℓ + 1 := by omega
  rw [hsite, hmin] at hnode
  have ho : (odometer k (((d : ℤ) - k) - (ℓ : ℤ)) : ℤ)
      = ((d : ℤ) - (ℓ : ℤ) + 1) ^ 2 := by
    rw [odometer_base_site_sub hd hℓ, Nat.cast_pow, Nat.cast_add,
      Nat.cast_sub hℓ]
    push_cast
    ring
  have hcast : ((d - ℓ + 1 : ℕ) : ℤ) = (d : ℤ) - (ℓ : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hℓ]
    push_cast
    ring
  rw [hcast, ho] at hnode
  nlinarith [hnode]

/-- Total chips strictly left of `σ = d - k` at base time is `2d`
(for `d ≥ 1`), by the flux identity and the exact firing counts. -/
theorem totalLeftCount_diamondTime_base
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ k) :
    totalLeftCount (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k)
      = 2 * (d : ℤ) := by
  have ht : S.diamondTime hterm d k ≤ S.T :=
    le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))
  have hσ : (d : ℤ) - k ≤ 0 := by
    have hd' : (d : ℤ) ≤ (k : ℤ) := by exact_mod_cast hd
    omega
  rw [S.totalLeftCount_eq_firings_sub ht hσ,
    S.firings_diamondTime_base hterm hd,
    S.firings_diamondTime_base_sub_one hterm hd1 hd]
  ring

/-- Mirrored slack identification: the right tail of the `K' = 4k + 4
- 2P` smallest chips of the reversed sequence at threshold `s` counts
the complement chips of the original sequence strictly left of
`1 - s`. -/
theorem tailCount_reverse_eq_compLeftCount {P t : ℕ} (s : ℤ) :
    tailCount (4 * k + 4 - 2 * P) (S.reverse.pos t) s
      = compLeftCount P (S.pos t) (1 - s) := by
  unfold tailCount compLeftCount
  rw [← Equiv.sum_comp
    (Function.Involutive.toPerm (revLabel (k := k)) revLabel_revLabel)
    (fun y => tailInd (4 * k + 4 - 2 * P) (S.reverse.pos t) s y)]
  apply Finset.sum_congr rfl
  intro x _
  have hx := x.isLt
  show tailInd (4 * k + 4 - 2 * P) (S.reverse.pos t) s (revLabel x)
      = compInd P (S.pos t) (1 - s) x
  unfold tailInd compInd
  have hpos : S.reverse.pos t (revLabel x) = -S.pos t x := by
    show -S.pos t (revLabel (revLabel x)) = -S.pos t x
    rw [revLabel_revLabel]
  rw [hpos, revLabel_val]
  split_ifs <;> omega

end MoveSeq

/-- Telescoping sum, in the form `∑ (g s - g (s+1)) = g 0 - g ℓ`. -/
private theorem sum_range_sub_eq {ℓ : ℕ} (g : ℕ → ℤ) :
    ∑ s ∈ Finset.range ℓ, (g s - g (s + 1)) = g 0 - g ℓ :=
  Finset.sum_range_sub' g ℓ

/-! ## The Base Lemma -/

namespace MoveSeq

variable {k : ℕ} (S : MoveSeq k)

/-- **Base Lemma** (design-10 §3): just before the first diamond move
at `σ = d - k ≤ 0` (time `τ(d, k)`), the number of complement chips
strictly left of `σ` is at most `2d - P + 1`, for `1 ≤ P ≤ d + 1`
(i.e. `1 ≤ P ≤ σ + m`).  See the file header for the parameter
translation. -/
theorem baseLemma_compLeftCount_le (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {d P : ℕ} (hd : d ≤ k) (hP1 : 1 ≤ P) (hP : P ≤ d + 1) :
    compLeftCount P (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k)
      ≤ 2 * (d : ℤ) - (P : ℤ) + 1 := by
  have ht : S.diamondTime hterm d k ≤ S.T :=
    le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))
  by_cases hd0 : d = 0
  · -- Degenerate case `d = 0`, `P = 1`: no chip is left of `σ = -k`.
    subst hd0
    have hP_eq : P = 1 := by omega
    subst hP_eq
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
    have hσ : ((0 : ℕ) : ℤ) - (k : ℤ) ≤ 0 := by
      simp only [Nat.cast_zero]
      omega
    have htotal : totalLeftCount (S.pos (S.diamondTime hterm 0 k))
        (((0 : ℕ) : ℤ) - (k : ℤ)) ≤ 0 := by
      rw [S.totalLeftCount_eq_firings_sub ht hσ,
        S.firings_diamondTime_base hterm hd]
      have hf : (0 : ℤ) ≤ (S.firings (S.diamondTime hterm 0 k)
          ((((0 : ℕ) : ℤ) - (k : ℤ)) - 1) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      simp only [Nat.cast_zero]
      omega
    calc compLeftCount 1 (S.pos (S.diamondTime hterm 0 k))
          (((0 : ℕ) : ℤ) - (k : ℤ))
        ≤ totalLeftCount (S.pos (S.diamondTime hterm 0 k))
            (((0 : ℕ) : ℤ) - (k : ℤ)) :=
          compLeftCount_le_totalLeftCount _ _
      _ ≤ 0 := htotal
      _ = 2 * ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + 1 := by norm_num
  · have hd1 : 1 ≤ d := by omega
    -- Averaging parameters: `q = ⌊(P+1)/2⌋`, `ℓ = d - q + 1`,
    -- `τ = 2q + 1 - P ∈ {1, 2}`, `r₀ = k + 1 - q`.
    set q := (P + 1) / 2 with hq_def
    set ℓ := d - q + 1 with hℓ_def
    set τ := 2 * q + 1 - P with hτ_def
    set r₀ := k + 1 - q with hr₀_def
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓ_le : ℓ ≤ d := by omega
    have hτ_le : τ ≤ 2 := by omega
    have hr₀1 : 1 ≤ r₀ := by omega
    have hK' : ((4 * k + 4 - 2 * P : ℕ) : ℤ)
        ≤ 4 * (r₀ : ℤ) - 2 + 2 * (τ : ℤ) := by omega
    have hid : 2 * (ℓ : ℤ) - 2 + (τ : ℤ) = 2 * (d : ℤ) - (P : ℤ) + 1 := by
      omega
    -- Mirrored complement coupling with the slope-`τ` barrier at `r₀`.
    obtain ⟨u, hu, hdom⟩ := S.reverse.exists_auxTail_barrierTau
      (K := 4 * k + 4 - 2 * P) (τ := τ) (H := r₀) hr₀1 hτ_le hK'
      (S.diamondTime hterm d k) ht
    -- Slack cuts: `comp_{<σ-s} ≤ u_{k-d+s} - u_{k-d+s+1}` for `s < ℓ`,
    -- telescoping to `u_{k-d} - u_{r₀}`.
    have hSlack : ∑ s ∈ Finset.range ℓ,
          compLeftCount P (S.pos (S.diamondTime hterm d k))
            (((d : ℤ) - k) - (s : ℤ))
        ≤ u ((k : ℤ) - (d : ℤ)) - u (r₀ : ℤ) := by
      have hcut : ∀ s ∈ Finset.range ℓ,
          compLeftCount P (S.pos (S.diamondTime hterm d k))
              (((d : ℤ) - k) - (s : ℤ))
            ≤ u ((k : ℤ) - (d : ℤ) + (s : ℤ))
              - u ((k : ℤ) - (d : ℤ) + ((s : ℤ) + 1)) := by
        intro s _hs
        have hs0 : (0 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.zero_le s
        have hkd : (d : ℤ) ≤ (k : ℤ) := by exact_mod_cast hd
        have hcomp_eq : compLeftCount P (S.pos (S.diamondTime hterm d k))
              (((d : ℤ) - k) - (s : ℤ))
            = tailCount (4 * k + 4 - 2 * P)
                (S.reverse.pos (S.diamondTime hterm d k))
                ((k : ℤ) - (d : ℤ) + 1 + (s : ℤ)) := by
          rw [S.tailCount_reverse_eq_compLeftCount
            ((k : ℤ) - (d : ℤ) + 1 + (s : ℤ))]
          have heq : (1 : ℤ) - ((k : ℤ) - (d : ℤ) + 1 + (s : ℤ))
              = ((d : ℤ) - k) - (s : ℤ) := by ring
          rw [heq]
        have haux : auxTail (4 * k + 4 - 2 * P) u
              ((k : ℤ) - (d : ℤ) + 1 + (s : ℤ))
            = u ((k : ℤ) - (d : ℤ) + (s : ℤ))
              - u ((k : ℤ) - (d : ℤ) + ((s : ℤ) + 1)) := by
          unfold auxTail
          rw [ite_eq_right (by omega)]
          have e1 : (k : ℤ) - (d : ℤ) + 1 + (s : ℤ) - 1
              = (k : ℤ) - (d : ℤ) + (s : ℤ) := by ring
          have e2 : (k : ℤ) - (d : ℤ) + 1 + (s : ℤ)
              = (k : ℤ) - (d : ℤ) + ((s : ℤ) + 1) := by ring
          rw [e1, e2]
          ring
        rw [hcomp_eq, ← haux]
        exact hdom _
      calc ∑ s ∈ Finset.range ℓ,
            compLeftCount P (S.pos (S.diamondTime hterm d k))
              (((d : ℤ) - k) - (s : ℤ))
          ≤ ∑ s ∈ Finset.range ℓ,
              (u ((k : ℤ) - (d : ℤ) + (s : ℤ))
                - u ((k : ℤ) - (d : ℤ) + ((s : ℤ) + 1))) :=
            Finset.sum_le_sum hcut
        _ = u ((k : ℤ) - (d : ℤ)) - u (r₀ : ℤ) := by
            have htele := sum_range_sub_eq
              (fun s : ℕ => u ((k : ℤ) - (d : ℤ) + (s : ℤ))) (ℓ := ℓ)
            have hsum_eq : ∑ s ∈ Finset.range ℓ,
                  (u ((k : ℤ) - (d : ℤ) + (s : ℤ))
                    - u ((k : ℤ) - (d : ℤ) + ((s : ℤ) + 1)))
                = u ((k : ℤ) - (d : ℤ) + ((0 : ℕ) : ℤ))
                  - u ((k : ℤ) - (d : ℤ) + (ℓ : ℤ)) := by
              rw [← htele]
              apply Finset.sum_congr rfl
              intro s _
              push_cast
              ring_nf
            rw [hsum_eq]
            have e0 : (k : ℤ) - (d : ℤ) + ((0 : ℕ) : ℤ)
                = (k : ℤ) - (d : ℤ) := by simp
            have eℓ : (k : ℤ) - (d : ℤ) + (ℓ : ℤ) = (r₀ : ℤ) := by omega
            rw [e0, eℓ]
    -- West interval totals, via flux, exact `f_σ`, and the stage bound.
    have hWest : ∑ s ∈ Finset.range ℓ,
          intervalCount (S.pos (S.diamondTime hterm d k))
            (((d : ℤ) - k) - (s : ℤ)) ((d : ℤ) - k)
        ≤ (ℓ : ℤ) * ((ℓ : ℤ) - 1) := by
      have hsum_eq : ∑ s ∈ Finset.range ℓ,
            intervalCount (S.pos (S.diamondTime hterm d k))
              (((d : ℤ) - k) - (s : ℤ)) ((d : ℤ) - k)
          = (ℓ : ℤ) * (2 * (d : ℤ))
            - ((S.firings (S.diamondTime hterm d k) ((d : ℤ) - k) : ℤ)
              - (S.firings (S.diamondTime hterm d k)
                  (((d : ℤ) - k) - (ℓ : ℤ)) : ℤ)) := by
        have hterm_eq : ∀ s ∈ Finset.range ℓ,
            intervalCount (S.pos (S.diamondTime hterm d k))
                (((d : ℤ) - k) - (s : ℤ)) ((d : ℤ) - k)
              = 2 * (d : ℤ)
                - ((S.firings (S.diamondTime hterm d k)
                      (((d : ℤ) - k) - (s : ℤ)) : ℤ)
                  - (S.firings (S.diamondTime hterm d k)
                      (((d : ℤ) - k) - ((s + 1 : ℕ) : ℤ)) : ℤ)) := by
          intro s _hs
          have hs0 : (0 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.zero_le s
          have hkd : (d : ℤ) ≤ (k : ℤ) := by exact_mod_cast hd
          rw [intervalCount_eq_totalLeftCount_sub _ (by omega),
            S.totalLeftCount_diamondTime_base hterm hd1 hd,
            S.totalLeftCount_eq_firings_sub ht (s := ((d : ℤ) - k) - (s : ℤ))
              (by omega)]
          have heq : (((d : ℤ) - k) - (s : ℤ)) - 1
              = ((d : ℤ) - k) - ((s + 1 : ℕ) : ℤ) := by
            push_cast
            ring
          rw [heq]
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have htele := sum_range_sub_eq
          (fun s : ℕ => (S.firings (S.diamondTime hterm d k)
            (((d : ℤ) - k) - (s : ℤ)) : ℤ)) (ℓ := ℓ)
        rw [htele]
        simp
      rw [hsum_eq, S.firings_diamondTime_base hterm hd]
      have hstage := S.firings_diamondTime_base_sub_le hterm hd hℓ1 hℓ_le
      nlinarith [hstage]
    -- Averaging: each complement chip left of `σ` is counted in the
    -- slack cut or the west interval, for every `s < ℓ`.
    have hAvg : (ℓ : ℤ)
          * compLeftCount P (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k)
        ≤ (∑ s ∈ Finset.range ℓ,
            compLeftCount P (S.pos (S.diamondTime hterm d k))
              (((d : ℤ) - k) - (s : ℤ)))
          + ∑ s ∈ Finset.range ℓ,
              intervalCount (S.pos (S.diamondTime hterm d k))
                (((d : ℤ) - k) - (s : ℤ)) ((d : ℤ) - k) := by
      calc (ℓ : ℤ)
            * compLeftCount P (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k)
          = ∑ _s ∈ Finset.range ℓ,
              compLeftCount P (S.pos (S.diamondTime hterm d k))
                ((d : ℤ) - k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Finset.range ℓ,
              (compLeftCount P (S.pos (S.diamondTime hterm d k))
                  (((d : ℤ) - k) - (s : ℤ))
                + intervalCount (S.pos (S.diamondTime hterm d k))
                    (((d : ℤ) - k) - (s : ℤ)) ((d : ℤ) - k)) :=
            Finset.sum_le_sum fun s _ =>
              compLeftCount_le_add_intervalCount _ _ _
        _ = (∑ s ∈ Finset.range ℓ,
              compLeftCount P (S.pos (S.diamondTime hterm d k))
                (((d : ℤ) - k) - (s : ℤ)))
            + ∑ s ∈ Finset.range ℓ,
                intervalCount (S.pos (S.diamondTime hterm d k))
                  (((d : ℤ) - k) - (s : ℤ)) ((d : ℤ) - k) :=
            Finset.sum_add_distrib
    -- Absolute barrier bound at `k - d = h - 1`.
    have hu_bar : u ((k : ℤ) - (d : ℤ))
        ≤ (ℓ : ℤ) * ((ℓ : ℤ) - 1) + (τ : ℤ) * (ℓ : ℤ) := by
      have h := (hu ((k : ℤ) - (d : ℤ))).2
      have hkd : (d : ℤ) ≤ (k : ℤ) := by exact_mod_cast hd
      rw [barrierTau_of_nonneg_le (τ := τ) (H := r₀)
        (i := (k : ℤ) - (d : ℤ)) (by omega) (by omega)] at h
      have hdiff : (r₀ : ℤ) - ((k : ℤ) - (d : ℤ)) = (ℓ : ℤ) := by omega
      rw [hdiff] at h
      exact h
    have hu_r₀ : 0 ≤ u (r₀ : ℤ) := (hu (r₀ : ℤ)).1
    -- Combine: `ℓ · comp_left ≤ ℓ(2ℓ - 2 + τ) = ℓ(2d - P + 1)`.
    have hmul : (ℓ : ℤ)
          * compLeftCount P (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k)
        ≤ (ℓ : ℤ) * (2 * (d : ℤ) - (P : ℤ) + 1) := by
      have hid2 : (ℓ : ℤ) * (2 * (ℓ : ℤ) - 2 + (τ : ℤ))
          = (ℓ : ℤ) * (2 * (d : ℤ) - (P : ℤ) + 1) := by rw [hid]
      have hexp : (ℓ : ℤ) * (2 * (ℓ : ℤ) - 2 + (τ : ℤ))
          = ((ℓ : ℤ) * ((ℓ : ℤ) - 1) + (τ : ℤ) * (ℓ : ℤ))
            + (ℓ : ℤ) * ((ℓ : ℤ) - 1) := by ring
      linarith [hAvg, hSlack, hWest, hu_bar, hu_r₀, hid2, hexp]
    exact le_of_mul_le_mul_left hmul (by exact_mod_cast hℓ1)

/-- Base Lemma, small-chip form: at least `P - 1` of the smallest
`2P - 1` chips are strictly left of `σ = d - k` just before the first
diamond move at `σ`. -/
theorem baseLemma_smallLeftCount_ge (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {d P : ℕ} (hd : d ≤ k) (hP1 : 1 ≤ P) (hP : P ≤ d + 1) :
    (P : ℤ) - 1
      ≤ smallLeftCount P (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hP_eq : P = 1 := by omega
    subst hP_eq
    have hnn : 0 ≤ smallLeftCount 1 (S.pos (S.diamondTime hterm 0 k))
        (((0 : ℕ) : ℤ) - (k : ℤ)) := by
      unfold smallLeftCount smallInd
      exact Finset.sum_nonneg fun x _ => by split <;> norm_num
    simp only [Nat.cast_one]
    omega
  · have hd1 : 1 ≤ d := by omega
    have hcomp := S.baseLemma_compLeftCount_le hterm hd hP1 hP
    have htotal := S.totalLeftCount_diamondTime_base hterm hd1 hd
    have hsplit := smallLeftCount_add_compLeftCount
      (S.pos (S.diamondTime hterm d k)) ((d : ℤ) - k) (P := P)
    omega

/-- Base Lemma, group form: at least `P - 1` chips from groups `< P`
are strictly left of `σ = d - k` just before the first diamond move
at `σ`. -/
theorem baseLemma_card_groupIndex_lt_ge
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {d P : ℕ} (hd : d ≤ k) (hP1 : 1 ≤ P) (hP : P ≤ d + 1) :
    P - 1 ≤ (Finset.univ.filter (fun x : Label k =>
      groupIndex x < P
        ∧ S.pos (S.diamondTime hterm d k) x < (d : ℤ) - k)).card := by
  have hsmall := S.baseLemma_smallLeftCount_ge hterm hd hP1 hP
  have hcard : smallLeftCount P (S.pos (S.diamondTime hterm d k))
        ((d : ℤ) - k)
      = ((Finset.univ.filter (fun x : Label k =>
          groupIndex x < P
            ∧ S.pos (S.diamondTime hterm d k) x < (d : ℤ) - k)).card : ℤ) := by
    unfold smallLeftCount smallInd
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    have hiff := groupIndex_lt_iff_val_lt (show P ≤ k + 1 by omega) x
    split_ifs <;> omega
  omega

/-- Base Lemma in the design notes' `σ` parameterisation: for
`σ ≤ 0` and `1 ≤ P ≤ σ + m` (`m = k + 1`), just before the first
diamond move at `σ` — which is `τ(d, k)` for `d = σ + k` — the
complement chips strictly left of `σ` number at most `2d - P + 1`
where `d = σ + k = σ + m - 1`. -/
theorem baseLemma_compLeftCount_le_of_sigma
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {σ : ℤ} {P : ℕ} (hσ : σ ≤ 0) (hP1 : 1 ≤ P)
    (hP : (P : ℤ) ≤ σ + ((k : ℤ) + 1)) :
    compLeftCount P
        (S.pos (S.diamondTime hterm (σ + (k : ℤ)).toNat k)) σ
      ≤ 2 * (σ + (k : ℤ)) - (P : ℤ) + 1 := by
  set d := (σ + (k : ℤ)).toNat with hd_def
  have hd_eq : (d : ℤ) = σ + (k : ℤ) := by
    rw [hd_def]
    exact Int.toNat_of_nonneg (by
      have hP1' : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP1
      omega)
  have hd : d ≤ k := by
    have hd' : (d : ℤ) ≤ (k : ℤ) := by omega
    exact_mod_cast hd'
  have hPd : P ≤ d + 1 := by
    have hPd' : (P : ℤ) ≤ (d : ℤ) + 1 := by omega
    exact_mod_cast hPd'
  have h := S.baseLemma_compLeftCount_le hterm hd hP1 hPd
  have e1 : (d : ℤ) - (k : ℤ) = σ := by omega
  rw [e1, hd_eq] at h
  exact h

/-- Base Lemma, group form, in the `σ` parameterisation: at least
`P - 1` chips from groups `< P` are strictly left of `σ` just before
the first diamond move at `σ`. -/
theorem baseLemma_card_groupIndex_lt_ge_of_sigma
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {σ : ℤ} {P : ℕ} (hσ : σ ≤ 0) (hP1 : 1 ≤ P)
    (hP : (P : ℤ) ≤ σ + ((k : ℤ) + 1)) :
    P - 1 ≤ (Finset.univ.filter (fun x : Label k =>
      groupIndex x < P
        ∧ S.pos (S.diamondTime hterm (σ + (k : ℤ)).toNat k) x < σ)).card := by
  set d := (σ + (k : ℤ)).toNat with hd_def
  have hd_eq : (d : ℤ) = σ + (k : ℤ) := by
    rw [hd_def]
    exact Int.toNat_of_nonneg (by
      have hP1' : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP1
      omega)
  have hd : d ≤ k := by
    have hd' : (d : ℤ) ≤ (k : ℤ) := by omega
    exact_mod_cast hd'
  have hPd : P ≤ d + 1 := by
    have hPd' : (P : ℤ) ≤ (d : ℤ) + 1 := by omega
    exact_mod_cast hPd'
  have h := S.baseLemma_card_groupIndex_lt_ge hterm hd hP1 hPd
  have e1 : (d : ℤ) - (k : ℤ) = σ := by omega
  rw [e1] at h
  exact h

end MoveSeq

end ChipFiring
