module

public import Mathlib.Tactic

@[expose] public section

/-!
# The abstract grid / move-list lemma (proof design §5.8)

Standalone combinatorics: no dependence on the rest of the project.

A trajectory is a list of moves `Move.R` / `Move.D`.  Starting from a
grid point `(v, q)`, an `R` move increments `v` (and records the
current height `q`), a `D` move decrements `q`.  The intended use is
a trajectory from `(0, n + 1)` to `(n, 0)` (the caller appends a
virtual final `D` if the real trajectory stops at height `1`), where

* `lamOf n ms i` is the height at which the `(i+1)`-st `R` move
  occurs (`0` if there is no such move), and
* `muOf n ms k` is the `v`-coordinate at which the `D` move from
  height `k + 1` occurs, i.e. the number of `R` moves before that
  `D` move.

## Interface for the caller

Given `ms : List Grid.Move` and the end condition
`h : Grid.endState ms 0 (n + 1) = (n, 0)`:

* `Grid.countR_eq_of_endState h : Grid.countR ms = n`
  (exactly `n` `R` moves) and
  `Grid.le_countD_of_endState h : n + 1 ≤ Grid.countD ms`;
* `Grid.lamOf_antitone : Antitone (Grid.lamOf n ms)` and
  `Grid.muOf_antitone : Antitone (Grid.muOf n ms)`
  (both unconditional, no end condition needed);
* `Grid.lamOf_le : Grid.lamOf n ms i ≤ n + 1` (unconditional);
* `Grid.lamOf_eq_zero_of_le h (hi : n ≤ i) : Grid.lamOf n ms i = 0`;
* `Grid.muOf_eq_zero_of_le (hk : n + 1 ≤ k) : Grid.muOf n ms k = 0`
  (unconditional) and `Grid.muOf_le_of_endState h : Grid.muOf n ms k ≤ n`;
* conjugacy, in the exact shape of `GreeneKleitman.IsConjugate`:
  `Grid.muOf_eq_card_filter h k :
     Grid.muOf n ms k = ((Finset.range n).filter fun i => k < Grid.lamOf n ms i).card`,
  equivalently `Grid.muOf_pred_eq_card_filter h (hq : 1 ≤ q) :
     Grid.muOf n ms (q - 1) =
       ((Finset.range n).filter fun i => q ≤ Grid.lamOf n ms i).card`;
* area identity `Grid.sum_lamOf_eq_sum_muOf h :
     ∑ i ∈ Finset.range n, Grid.lamOf n ms i =
       ∑ k ∈ Finset.range (n + 1), Grid.muOf n ms k`;
* increment characterisations.  For `i < n`,
  `Grid.exists_R_decomp_of_endState h hi` gives
  `ms = pre ++ .R :: post` with `Grid.countR pre = i` and
  `Grid.lamOf n ms i = (Grid.endState pre 0 (n + 1)).2`
  (the height of the `(i+1)`-st `R`); conversely
  `Grid.lamOf_eq_height_of_decomp` computes `lamOf` from any such
  decomposition.  For `k ≤ n`,
  `Grid.exists_D_decomp_of_endState h hk` gives
  `ms = pre ++ .D :: post` with
  `Grid.endState pre 0 (n + 1) = (Grid.muOf n ms k, k + 1)` and
  `Grid.muOf n ms k = Grid.countR pre`
  (the number of `R` moves before the `D` move from height `k + 1`);
  conversely `Grid.muOf_eq_countR_of_decomp` computes `muOf` from any
  such decomposition.
* One-step recursion equations for simultaneous induction on the move
  list: `Grid.lamAt_R_zero`, `Grid.lamAt_R_succ`, `Grid.lamAt_D`,
  `Grid.muAt_R`, `Grid.muAt_D`, `Grid.endState_R`, `Grid.endState_D`,
  `Grid.heights_R`, `Grid.heights_D` (all `@[simp]`), where the
  general-start versions are `Grid.lamAt ms q i` (height of the
  `(i+1)`-st `R` starting at height `q`) and
  `Grid.muAt ms v q t` (`v`-coordinate of the `D` move from height
  `t`, starting at `(v, q)`; frozen at `v` if already below `t`,
  and equal to the final `v` if height `t` is never dropped from).

The general conjugacy identity behind the specialisation is
`Grid.muAt_eq_v_add_countP_heights`: starting at `(v, q)` with
`t ≤ q` and ending below height `t`,
`muAt ms v q t = v + (heights ms q).countP (fun h => decide (t ≤ h))`,
where `heights ms q` is the list of `R`-heights in order.
-/

namespace GreeneKleitman

namespace Grid

/-- A grid move: `R` increments `v` at the current height `q`;
`D` decrements `q`. -/
inductive Move where
  | R : Move
  | D : Move
deriving DecidableEq, Repr

/-- Number of `R` moves in a move list. -/
def countR : List Move → ℕ
  | [] => 0
  | .R :: ms => countR ms + 1
  | .D :: ms => countR ms

/-- Number of `D` moves in a move list. -/
def countD : List Move → ℕ
  | [] => 0
  | .R :: ms => countD ms
  | .D :: ms => countD ms + 1

/-- The grid point reached by following `ms` from `(v, q)`:
`R` increments the first coordinate, `D` decrements the second
(truncated at `0`). -/
def endState : List Move → ℕ → ℕ → ℕ × ℕ
  | [], v, q => (v, q)
  | .R :: ms, v, q => endState ms (v + 1) q
  | .D :: ms, v, q => endState ms v (q - 1)

/-- The heights at which the `R` moves of `ms` occur, in order,
starting at height `q`. -/
def heights : List Move → ℕ → List ℕ
  | [], _ => []
  | .R :: ms, q => q :: heights ms q
  | .D :: ms, q => heights ms (q - 1)

/-- Height of the `(i+1)`-st `R` move of `ms` starting at height `q`;
`0` if `ms` has at most `i` `R` moves. -/
def lamAt : List Move → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | .R :: _, q, 0 => q
  | .R :: ms, q, i + 1 => lamAt ms q i
  | .D :: ms, q, i => lamAt ms (q - 1) i

/-- `v`-coordinate of the `D` move from height `t` in `ms`, starting
at `(v, q)`: scan the moves, counting `R` moves, until the `D` move
from height `t` is reached.  If the scan starts (or ends up) below
height `t` the value is frozen at the then-current `v`; if height
`t` is never dropped from, the value is the final `v`. -/
def muAt : List Move → ℕ → ℕ → ℕ → ℕ
  | [], v, _, _ => v
  | .R :: ms, v, q, t => if q < t then v else muAt ms (v + 1) q t
  | .D :: ms, v, q, t => if q ≤ t then v else muAt ms v (q - 1) t

/-- `lamOf n ms i`: height of the `(i+1)`-st `R` move of a trajectory
starting at `(0, n + 1)`; `0` if there is no such move. -/
def lamOf (n : ℕ) (ms : List Move) (i : ℕ) : ℕ :=
  lamAt ms (n + 1) i

/-- `muOf n ms k`: `v`-coordinate of the `D` move from height
`k + 1` in a trajectory starting at `(0, n + 1)`, i.e. the number of
`R` moves before that `D` move. -/
def muOf (n : ℕ) (ms : List Move) (k : ℕ) : ℕ :=
  muAt ms 0 (n + 1) (k + 1)

/-! ### One-step equations -/

@[simp] theorem countR_nil : countR [] = 0 := rfl
@[simp] theorem countR_R (ms : List Move) : countR (.R :: ms) = countR ms + 1 := rfl
@[simp] theorem countR_D (ms : List Move) : countR (.D :: ms) = countR ms := rfl
@[simp] theorem countD_nil : countD [] = 0 := rfl
@[simp] theorem countD_R (ms : List Move) : countD (.R :: ms) = countD ms := rfl
@[simp] theorem countD_D (ms : List Move) : countD (.D :: ms) = countD ms + 1 := rfl

@[simp] theorem endState_nil (v q : ℕ) : endState [] v q = (v, q) := rfl
@[simp] theorem endState_R (ms : List Move) (v q : ℕ) :
    endState (.R :: ms) v q = endState ms (v + 1) q := rfl
@[simp] theorem endState_D (ms : List Move) (v q : ℕ) :
    endState (.D :: ms) v q = endState ms v (q - 1) := rfl

@[simp] theorem heights_nil (q : ℕ) : heights [] q = [] := rfl
@[simp] theorem heights_R (ms : List Move) (q : ℕ) :
    heights (.R :: ms) q = q :: heights ms q := rfl
@[simp] theorem heights_D (ms : List Move) (q : ℕ) :
    heights (.D :: ms) q = heights ms (q - 1) := rfl

@[simp] theorem lamAt_nil (q i : ℕ) : lamAt [] q i = 0 := rfl
@[simp] theorem lamAt_R_zero (ms : List Move) (q : ℕ) :
    lamAt (.R :: ms) q 0 = q := rfl
@[simp] theorem lamAt_R_succ (ms : List Move) (q i : ℕ) :
    lamAt (.R :: ms) q (i + 1) = lamAt ms q i := rfl
@[simp] theorem lamAt_D (ms : List Move) (q i : ℕ) :
    lamAt (.D :: ms) q i = lamAt ms (q - 1) i := rfl

@[simp] theorem muAt_nil (v q t : ℕ) : muAt [] v q t = v := rfl
@[simp] theorem muAt_R (ms : List Move) (v q t : ℕ) :
    muAt (.R :: ms) v q t = if q < t then v else muAt ms (v + 1) q t := rfl
@[simp] theorem muAt_D (ms : List Move) (v q t : ℕ) :
    muAt (.D :: ms) v q t = if q ≤ t then v else muAt ms v (q - 1) t := rfl

/-! ### The end state in terms of move counts -/

/-- The final `v`-coordinate is the initial one plus the number of
`R` moves. -/
theorem endState_fst (ms : List Move) (v q : ℕ) :
    (endState ms v q).1 = v + countR ms := by
  induction ms generalizing v q with
  | nil => simp
  | cons m ms ih =>
    cases m with
    | R => simp only [endState_R, countR_R, ih]; omega
    | D => simp only [endState_D, countR_D, ih]

/-- The final height is the initial height minus the number of `D`
moves (truncated subtraction makes this unconditional). -/
theorem endState_snd (ms : List Move) (v q : ℕ) :
    (endState ms v q).2 = q - countD ms := by
  induction ms generalizing v q with
  | nil => simp
  | cons m ms ih =>
    cases m with
    | R => simp only [endState_R, countD_R, ih]
    | D => simp only [endState_D, countD_D, ih]; omega

/-- A trajectory from `(0, n + 1)` to `(n, 0)` has exactly `n`
`R` moves. -/
theorem countR_eq_of_endState {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) : countR ms = n := by
  have := congrArg Prod.fst h
  simp [endState_fst] at this
  omega

/-- A trajectory from `(0, n + 1)` to `(n, 0)` has at least `n + 1`
`D` moves (extra `D` moves at height `0` are permitted). -/
theorem le_countD_of_endState {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) : n + 1 ≤ countD ms := by
  have := congrArg Prod.snd h
  simp [endState_snd] at this
  omega

/-! ### Heights and `lamAt` -/

theorem heights_length (ms : List Move) (q : ℕ) :
    (heights ms q).length = countR ms := by
  induction ms generalizing q with
  | nil => rfl
  | cons m ms ih => cases m <;> simp [ih]

/-- Every recorded height is at most the starting height. -/
theorem heights_mem_le {ms : List Move} {q h : ℕ} (hh : h ∈ heights ms q) :
    h ≤ q := by
  induction ms generalizing q with
  | nil => simp at hh
  | cons m ms ih =>
    cases m with
    | R =>
      simp only [heights_R, List.mem_cons] at hh
      rcases hh with rfl | hh
      · exact le_rfl
      · exact ih hh
    | D =>
      simp only [heights_D] at hh
      exact le_trans (ih hh) (Nat.sub_le q 1)

/-- `lamAt` is the `i`-th entry of the heights list (default `0`). -/
theorem lamAt_eq_getD (ms : List Move) (q i : ℕ) :
    lamAt ms q i = (heights ms q).getD i 0 := by
  induction ms generalizing q i with
  | nil => cases i <;> rfl
  | cons m ms ih =>
    cases m with
    | R =>
      cases i with
      | zero => rfl
      | succ i => exact ih q i
    | D => exact ih (q - 1) i

/-- The height of any `R` move is at most the starting height. -/
theorem lamAt_le (ms : List Move) (q i : ℕ) : lamAt ms q i ≤ q := by
  induction ms generalizing q i with
  | nil => simp
  | cons m ms ih =>
    cases m with
    | R =>
      cases i with
      | zero => simp
      | succ i => exact ih q i
    | D => exact le_trans (ih (q - 1) i) (Nat.sub_le q 1)

/-- `R`-heights are antitone in the index of the `R` move
(unconditionally; indices beyond the last `R` give `0`). -/
theorem lamAt_antitone (ms : List Move) (q : ℕ) : Antitone (lamAt ms q) := by
  intro i j hij
  induction ms generalizing q i j with
  | nil => simp
  | cons m ms ih =>
    cases m with
    | R =>
      cases i with
      | zero =>
        simp only [lamAt_R_zero]
        cases j with
        | zero => exact le_rfl
        | succ j => simp only [lamAt_R_succ]; exact lamAt_le ms q j
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simp only [lamAt_R_succ]
          exact ih q (by omega : i ≤ j)
    | D =>
      simp only [lamAt_D]
      exact ih (q - 1) hij

/-- Beyond the last `R` move, `lamAt` is `0`. -/
theorem lamAt_eq_zero_of_countR_le {ms : List Move} {q i : ℕ}
    (hi : countR ms ≤ i) : lamAt ms q i = 0 := by
  induction ms generalizing q i with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | R =>
      cases i with
      | zero => simp at hi
      | succ i =>
        simp only [lamAt_R_succ]
        exact ih (by simpa using hi)
    | D =>
      simp only [lamAt_D]
      exact ih (by simpa using hi)

/-! ### Bounds and monotonicity for `muAt` -/

/-- `muAt` is at least the starting `v`. -/
theorem le_muAt (ms : List Move) (v q t : ℕ) : v ≤ muAt ms v q t := by
  induction ms generalizing v q with
  | nil => simp
  | cons m ms ih =>
    cases m with
    | R =>
      simp only [muAt_R]
      split
      · exact le_rfl
      · exact le_trans (Nat.le_succ v) (ih (v + 1) q)
    | D =>
      simp only [muAt_D]
      split
      · exact le_rfl
      · exact ih v (q - 1)

/-- `muAt` is at most the starting `v` plus the total number of
`R` moves. -/
theorem muAt_le (ms : List Move) (v q t : ℕ) :
    muAt ms v q t ≤ v + countR ms := by
  induction ms generalizing v q with
  | nil => simp
  | cons m ms ih =>
    cases m with
    | R =>
      simp only [muAt_R, countR_R]
      split
      · omega
      · have := ih (v + 1) q; omega
    | D =>
      simp only [muAt_D, countR_D]
      split
      · omega
      · exact ih v (q - 1)

/-- Starting below height `t`, `muAt` is frozen at `v`. -/
theorem muAt_eq_of_lt {ms : List Move} {v q t : ℕ} (h : q < t) :
    muAt ms v q t = v := by
  cases ms with
  | nil => rfl
  | cons m ms =>
    cases m with
    | R => simp [h]
    | D => simp [le_of_lt h]

/-- `muAt` is antitone in the target height `t`: dropping from a
higher height happens no later, so counts no more `R` moves. -/
theorem muAt_antitone (ms : List Move) (v q : ℕ) :
    Antitone (muAt ms v q) := by
  intro t₁ t₂ ht
  induction ms generalizing v q with
  | nil => simp
  | cons m ms ih =>
    cases m with
    | R =>
      simp only [muAt_R]
      by_cases h₂ : q < t₂
      · rw [ite_eq_left h₂]
        by_cases h₁ : q < t₁
        · rw [ite_eq_left h₁]
        · rw [ite_eq_right h₁]
          exact le_trans (Nat.le_succ v) (le_muAt ms (v + 1) q t₁)
      · rw [ite_eq_right h₂, ite_eq_right (fun h₁ => h₂ (lt_of_lt_of_le h₁ ht))]
        exact ih (v + 1) q
    | D =>
      simp only [muAt_D]
      by_cases h₂ : q ≤ t₂
      · rw [ite_eq_left h₂]
        by_cases h₁ : q ≤ t₁
        · rw [ite_eq_left h₁]
        · rw [ite_eq_right h₁]
          exact le_muAt ms v (q - 1) t₁
      · rw [ite_eq_right h₂, ite_eq_right (fun h₁ => h₂ (le_trans h₁ ht))]
        exact ih v (q - 1)

/-! ### The general conjugacy identity -/

/-- Auxiliary: a list all of whose entries fail `p` has `countP` zero. -/
private theorem countP_eq_zero_of_forall_not {p : ℕ → Prop} [DecidablePred p]
    {L : List ℕ} (hL : ∀ h ∈ L, ¬ p h) :
    L.countP (fun h => decide (p h)) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.countP_cons, ih (fun h hh => hL h (List.mem_cons_of_mem a hh))]
    simp [hL a (by simp)]

/-- **General conjugacy identity.**  Starting at `(v, q)` with
`t ≤ q` and ending below height `t` (so the `D` move from height `t`
does occur), the `v`-coordinate of that `D` move is `v` plus the
number of `R` moves at height at least `t`. -/
theorem muAt_eq_v_add_countP_heights (ms : List Move) (v q t : ℕ)
    (ht : t ≤ q) (hend : (endState ms v q).2 < t) :
    muAt ms v q t =
      v + (heights ms q).countP (fun h => decide (t ≤ h)) := by
  induction ms generalizing v q with
  | nil =>
    simp at hend
    omega
  | cons m ms ih =>
    cases m with
    | R =>
      have hqt : ¬ q < t := not_lt.mpr ht
      simp only [muAt_R, ite_eq_right hqt, heights_R, List.countP_cons]
      rw [ih (v + 1) q ht hend]
      simp [ht]
      omega
    | D =>
      by_cases hq : q ≤ t
      · have hqt : q = t := le_antisymm hq ht
        simp only [muAt_D, ite_eq_left hq, heights_D]
        rw [countP_eq_zero_of_forall_not (p := fun h => t ≤ h)]
        · simp
        · intro h hh
          have := heights_mem_le hh
          omega
      · have ht' : t ≤ q - 1 := by omega
        simp only [muAt_D, ite_eq_right hq, heights_D]
        exact ih v (q - 1) ht' hend

/-- Converting `List.countP` over a list to a `Finset.filter` card
over indices, via `getD`. -/
theorem countP_eq_card_filter_range (L : List ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    L.countP (fun h => decide (p h)) =
      ((Finset.range L.length).filter (fun i => p (L.getD i 0))).card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons, ih, Finset.card_filter, Finset.card_filter]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    by_cases ha : p a <;> simp [ha]

/-! ### Decomposition characterisations (increment facts) -/

/-- The `(i+1)`-st `R` move can be split out of the list. -/
theorem exists_R_decomp_of_lt_countR {ms : List Move} {i : ℕ}
    (hi : i < countR ms) :
    ∃ pre post, ms = pre ++ .R :: post ∧ countR pre = i := by
  induction ms generalizing i with
  | nil => simp at hi
  | cons m ms ih =>
    cases m with
    | R =>
      cases i with
      | zero => exact ⟨[], ms, rfl, rfl⟩
      | succ i =>
        obtain ⟨pre, post, hms, hpre⟩ := ih (by simpa using hi)
        exact ⟨.R :: pre, post, by simp [hms], by simp [hpre]⟩
    | D =>
      obtain ⟨pre, post, hms, hpre⟩ := ih (by simpa using hi)
      exact ⟨.D :: pre, post, by simp [hms], by simp [hpre]⟩

/-- `lamAt` from a decomposition at the `(i+1)`-st `R` move: it is
the height reached after the prefix `pre`. -/
theorem lamAt_eq_height_of_decomp {pre post : List Move} {q i : ℕ}
    (hpre : countR pre = i) :
    lamAt (pre ++ .R :: post) q i = (endState pre 0 q).2 := by
  have key : lamAt (pre ++ .R :: post) q i = q - countD pre := by
    induction pre generalizing q i with
    | nil =>
      obtain rfl : i = 0 := hpre.symm
      rfl
    | cons m pre ih =>
      cases m with
      | R =>
        cases i with
        | zero => simp at hpre
        | succ i =>
          have hpre' : countR pre = i := by simpa using hpre
          simp only [List.cons_append, lamAt_R_succ, countD_R]
          exact ih hpre'
      | D =>
        have hpre' : countR pre = i := by simpa using hpre
        simp only [List.cons_append, lamAt_D, countD_D]
        rw [ih hpre']
        omega
  rw [key, endState_snd]

/-- The `D` move from height `t` can be split out of the list, and
`muAt` is the `v`-coordinate reached after the prefix.  Hypotheses:
start at height `q ≥ t` and end below height `t`. -/
theorem exists_D_decomp (ms : List Move) (v q t : ℕ)
    (ht : t ≤ q) (hend : (endState ms v q).2 < t) :
    ∃ pre post, ms = pre ++ .D :: post ∧
      (endState pre v q).2 = t ∧ muAt ms v q t = (endState pre v q).1 := by
  induction ms generalizing v q with
  | nil =>
    simp at hend
    omega
  | cons m ms ih =>
    cases m with
    | R =>
      obtain ⟨pre, post, hms, hpre, hmu⟩ := ih (v + 1) q ht hend
      refine ⟨.R :: pre, post, by simp [hms], hpre, ?_⟩
      simp only [muAt_R, ite_eq_right (not_lt.mpr ht), endState_R]
      exact hmu
    | D =>
      by_cases hq : q = t
      · refine ⟨[], ms, rfl, hq, ?_⟩
        simp [hq]
      · have ht' : t ≤ q - 1 := by omega
        obtain ⟨pre, post, hms, hpre, hmu⟩ := ih v (q - 1) ht' hend
        refine ⟨.D :: pre, post, by simp [hms], hpre, ?_⟩
        simp only [muAt_D, ite_eq_right (by omega : ¬ q ≤ t), endState_D]
        exact hmu

/-- `muAt` from a decomposition at the `D` move from height `t`
(requires `1 ≤ t`, so no earlier `D` move can have crossed `t`):
it is the `v`-coordinate reached after the prefix `pre`. -/
theorem muAt_eq_fst_of_decomp {pre post : List Move} {v q t : ℕ}
    (ht : 1 ≤ t) (hpre : (endState pre v q).2 = t) :
    muAt (pre ++ .D :: post) v q t = (endState pre v q).1 := by
  induction pre generalizing v q with
  | nil =>
    simp at hpre
    simp [hpre]
  | cons m pre ih =>
    cases m with
    | R =>
      have htq : t ≤ q := by
        have := hpre
        simp [endState_snd] at this
        omega
      simp only [List.cons_append, muAt_R, ite_eq_right (not_lt.mpr htq),
        endState_R]
      exact ih hpre
    | D =>
      have hq : ¬ q ≤ t := by
        intro hle
        have := hpre
        simp [endState_snd] at this
        omega
      simp only [List.cons_append, muAt_D, ite_eq_right hq, endState_D]
      exact ih hpre

/-! ### Specialisation to trajectories from `(0, n + 1)` to `(n, 0)` -/

/-- `lamOf n ms` is antitone (unconditionally). -/
theorem lamOf_antitone (n : ℕ) (ms : List Move) : Antitone (lamOf n ms) :=
  lamAt_antitone ms (n + 1)

/-- `muOf n ms` is antitone (unconditionally). -/
theorem muOf_antitone (n : ℕ) (ms : List Move) : Antitone (muOf n ms) :=
  fun _ _ h => muAt_antitone ms 0 (n + 1) (by omega)

/-- Every `lamOf` value is at most `n + 1` (unconditionally). -/
theorem lamOf_le (n : ℕ) (ms : List Move) (i : ℕ) : lamOf n ms i ≤ n + 1 :=
  lamAt_le ms (n + 1) i

/-- For a trajectory ending at `(n, 0)`, `lamOf` vanishes from
index `n` on. -/
theorem lamOf_eq_zero_of_le {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) {i : ℕ} (hi : n ≤ i) :
    lamOf n ms i = 0 :=
  lamAt_eq_zero_of_countR_le (by rw [countR_eq_of_endState h]; exact hi)

/-- `muOf` vanishes from index `n + 1` on (unconditionally: the
starting height `n + 1` is already below `k + 1`). -/
theorem muOf_eq_zero_of_le {n : ℕ} {ms : List Move} {k : ℕ}
    (hk : n + 1 ≤ k) : muOf n ms k = 0 :=
  muAt_eq_of_lt (by omega)

/-- For a trajectory ending at `(n, 0)`, every `muOf` value is at
most `n`. -/
theorem muOf_le_of_endState {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) (k : ℕ) : muOf n ms k ≤ n := by
  have := muAt_le ms 0 (n + 1) (k + 1)
  rw [countR_eq_of_endState h] at this
  simpa [muOf] using this

/-- **Conjugacy.**  For a trajectory from `(0, n + 1)` to `(n, 0)`,
`muOf n ms k` counts the indices `i < n` with `k < lamOf n ms i`.
This is the exact shape of `GreeneKleitman.IsConjugate`. -/
theorem muOf_eq_card_filter {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) (k : ℕ) :
    muOf n ms k =
      ((Finset.range n).filter (fun i => k < lamOf n ms i)).card := by
  by_cases hk : k ≤ n
  · have hend : (endState ms 0 (n + 1)).2 < k + 1 := by simp [h]
    have hmu := muAt_eq_v_add_countP_heights ms 0 (n + 1) (k + 1)
      (by omega) hend
    rw [countP_eq_card_filter_range, heights_length,
      countR_eq_of_endState h] at hmu
    rw [muOf, hmu]
    simp only [zero_add]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [← lamAt_eq_getD]
    exact Nat.lt_iff_add_one_le.symm
  · have hk' : n + 1 ≤ k := by omega
    rw [muOf_eq_zero_of_le hk']
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have := lamOf_le n ms i
    omega

/-- Conjugacy in the form `muOf (q - 1) = #{i < n | q ≤ lamOf i}`
for `q ≥ 1`. -/
theorem muOf_pred_eq_card_filter {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) {q : ℕ} (hq : 1 ≤ q) :
    muOf n ms (q - 1) =
      ((Finset.range n).filter (fun i => q ≤ lamOf n ms i)).card := by
  have h1 : q - 1 + 1 = q := by omega
  rw [muOf_eq_card_filter h (q - 1)]
  congr 1
  apply Finset.filter_congr
  intro i _
  omega

/-- **Area identity.**  For a trajectory from `(0, n + 1)` to
`(n, 0)`, the `lamOf` parts and the `muOf` parts have the same sum
(both equal the area under the trajectory). -/
theorem sum_lamOf_eq_sum_muOf {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) :
    ∑ i ∈ Finset.range n, lamOf n ms i =
      ∑ k ∈ Finset.range (n + 1), muOf n ms k := by
  have step1 : ∀ k : ℕ, muOf n ms k =
      ∑ i ∈ Finset.range n, (if k < lamOf n ms i then 1 else 0) := by
    intro k
    rw [muOf_eq_card_filter h k, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun k _ => step1 k), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  have hle := lamOf_le n ms i
  have hfilter : (Finset.range (n + 1)).filter (· < lamOf n ms i) =
      Finset.range (lamOf n ms i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.card_range]

/-- Increment characterisation for `lamOf`: for `i < n` in a
trajectory ending at `(n, 0)`, `lamOf n ms i` is the height at
which the `(i+1)`-st `R` move occurs, witnessed by a decomposition
`ms = pre ++ .R :: post` with `countR pre = i`. -/
theorem exists_R_decomp_of_endState {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) {i : ℕ} (hi : i < n) :
    ∃ pre post, ms = pre ++ .R :: post ∧ countR pre = i ∧
      lamOf n ms i = (endState pre 0 (n + 1)).2 := by
  obtain ⟨pre, post, hms, hpre⟩ :=
    exists_R_decomp_of_lt_countR (ms := ms) (i := i)
      (by rw [countR_eq_of_endState h]; exact hi)
  refine ⟨pre, post, hms, hpre, ?_⟩
  rw [hms]
  exact lamAt_eq_height_of_decomp hpre

/-- Converse: any decomposition `ms = pre ++ .R :: post` with
`countR pre = i` computes `lamOf n ms i` as the height after `pre`
(no end condition needed). -/
theorem lamOf_eq_height_of_decomp {n i : ℕ} {pre post : List Move}
    (hpre : countR pre = i) :
    lamOf n (pre ++ .R :: post) i = (endState pre 0 (n + 1)).2 :=
  lamAt_eq_height_of_decomp hpre

/-- Increment characterisation for `muOf`: for `k ≤ n` in a
trajectory ending at `(n, 0)`, the `D` move from height `k + 1`
occurs after a prefix `pre` with
`endState pre 0 (n + 1) = (muOf n ms k, k + 1)`, and
`muOf n ms k = countR pre` is the number of `R` moves before it. -/
theorem exists_D_decomp_of_endState {n : ℕ} {ms : List Move}
    (h : endState ms 0 (n + 1) = (n, 0)) {k : ℕ} (hk : k ≤ n) :
    ∃ pre post, ms = pre ++ .D :: post ∧
      endState pre 0 (n + 1) = (muOf n ms k, k + 1) ∧
      muOf n ms k = countR pre := by
  have hend : (endState ms 0 (n + 1)).2 < k + 1 := by simp [h]
  obtain ⟨pre, post, hms, hsnd, hmu⟩ :=
    exists_D_decomp ms 0 (n + 1) (k + 1) (by omega) hend
  have hfst : (endState pre 0 (n + 1)).1 = countR pre := by
    simp [endState_fst]
  refine ⟨pre, post, hms, ?_, ?_⟩
  · apply Prod.ext
    · simp only []
      rw [← hmu]
      rfl
    · exact hsnd
  · rw [muOf, hmu, hfst]

/-- Converse: any decomposition `ms = pre ++ .D :: post` where `pre`
ends at height `k + 1` computes `muOf n ms k` as `countR pre`, the
number of `R` moves before that `D` move (no end condition needed). -/
theorem muOf_eq_countR_of_decomp {n k : ℕ} {pre post : List Move}
    (hpre : (endState pre 0 (n + 1)).2 = k + 1) :
    muOf n (pre ++ .D :: post) k = countR pre := by
  have h := muAt_eq_fst_of_decomp (pre := pre) (post := post)
    (v := 0) (q := n + 1) (t := k + 1) (by omega) hpre
  rw [muOf, h]
  simp [endState_fst]

end Grid

end GreeneKleitman
