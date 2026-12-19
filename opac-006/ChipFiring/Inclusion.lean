module

public import ChipFiring.GInvariant

@[expose] public section

/-!
# OPAC-006: `SigmaZeroHypothesis` via inclusion + tail

This file proves `SigmaZeroHypothesis S hterm` (see `GInvariant.lean`)
for every terminal sequence, following design-3 §2 (activated chips,
boundary entry, occupancy, token routing), design-6 §2–§3 (corrected
inclusion, specialised to `σ = 0`), design-5 (Conjecture V in the form
`Threshold.lean`'s rank bound `pos_le_div_four`, giving the naive entry
bound) and design-7 §1–§2.1 (tail bound, Lemma 3.11 extended form).

Notation: `m = k + 1`, diamond nodes `τ(u, v) = S.diamondTime hterm u v`
for `u, v ≤ k`, at site `σ = u - v`.  A firing is a *diamond firing* if
it is one of the last `D_i = m - |i|` firings at its site `i`, i.e. the
number of firings remaining at `i` just before it is at most `D_i`.
Every diamond firing is a diamond node `τ(u, v)`, and conversely.
A chip is *activated* once it has taken part in a diamond firing; its
*entry time* is its first diamond involvement and `entrySite` (`s(c)`
in the design notes) is the site of that firing.

The argument, specialised to `σ = 0`, `v = τ(x, x)`, `j = m - x`:
if no chip of `S_P` (groups `< P`) is at `0` just before `v`, then
every `S_P`-chip at a position `> 0` has `s(c) ≥ j` (inclusion:
unactivated chips by the crossing/antitonicity argument, activated
chips by token row-crossing in row `x` plus westward propagation of
`a`-outputs along that row), and `#{c ∈ S_P : s(c) ≥ j} ≤ P - j`
(tail bound: occupancy `#{s = i} ≤ 2` for `i > 0` plus the naive
bound `s(c) ≤ (c.val + 2) / 4`).  Hence `R ≤ P - j`, which is
`SigmaZeroHypothesis`.
-/

namespace ChipFiring

variable {k : ℕ}

/-- Diamond capacity `D_i = m - |i|` (`m = k + 1`), truncated. -/
def diamondCap (k : ℕ) (i : ℤ) : ℕ := k + 1 - i.natAbs

namespace MoveSeq

variable (S : MoveSeq k)

/-- Number of firings remaining at site `i` after `t` moves, measured
against the odometer. -/
def remaining (t : ℕ) (i : ℤ) : ℕ := odometer k i - S.firings t i

/-- A firing is a *diamond firing* if it is one of the last
`D_i = m - |i|` firings at its site `i`. -/
def IsDiamond (t : ℕ) : Prop :=
  t < S.T ∧ S.remaining t (S.site t) ≤ diamondCap k (S.site t)

/-- Chip `c` takes part in the firing at time `t`. -/
def Involved (t : ℕ) (c : Label k) : Prop :=
  c = S.a t ∨ c = S.b t ∨ c = S.c t

theorem remaining_antitone {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : ℤ) :
    S.remaining t₂ i ≤ S.remaining t₁ i := by
  unfold remaining
  have := S.firings_mono h i
  omega

theorem remaining_pos_of_site_eq {t : ℕ} (ht : t < S.T) {i : ℤ}
    (hi : S.site t = i) : 0 < S.remaining t i := by
  unfold remaining
  have h1 : S.firings t i < S.firings S.T i :=
    S.firings_lt_of_site_eq hi ht
  have h2 := S.firings_le_odometer (le_refl S.T) i
  omega

/-- Once the remaining count at `i` is at most `D_i`, every later
firing at `i` is a diamond firing. -/
theorem isDiamond_of_remaining_le {t s : ℕ} (hs : s < S.T) (h : t ≤ s)
    (hrem : S.remaining t (S.site s) ≤ diamondCap k (S.site s)) :
    S.IsDiamond s :=
  ⟨hs, le_trans (S.remaining_antitone h _) hrem⟩

/-- The remaining count at a diamond node `τ(u, v)` at its own site. -/
theorem remaining_diamondTime (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k + 1) :
    S.remaining (S.diamondTime hterm u v) ((u : ℤ) - v) = min u v + 1 := by
  unfold remaining
  rw [S.diamondTime_firings hterm hu hv]
  have hbound : min u v + 1 ≤ odometer k ((u : ℤ) - v) := by
    have hbase : min u v + 1 ≤ k + 1 - ((u : ℤ) - v).natAbs := by
      have hcast : (((u : ℤ) - v).natAbs : ℤ) = |(u : ℤ) - v| :=
        Int.natCast_natAbs _
      omega
    unfold odometer
    calc min u v + 1 ≤ (min u v + 1) ^ 2 :=
          Nat.le_self_pow (by norm_num) _
      _ ≤ (k + 1 - ((u : ℤ) - v).natAbs) ^ 2 :=
          Nat.pow_le_pow_left hbase 2
  omega

/-- Arithmetic: `min u v + 1 ≤ D_{u-v}` and the neighbour versions. -/
theorem min_add_one_le_diamondCap {u v : ℕ} (hu : u ≤ k) (hv : v ≤ k) :
    min u v + 1 ≤ diamondCap k ((u : ℤ) - v) ∧
    min u (v + 1) ≤ diamondCap k (((u : ℤ) - v) - 1) ∧
    min (u + 1) v ≤ diamondCap k (((u : ℤ) - v) + 1) := by
  unfold diamondCap
  have h1 : (((u : ℤ) - v).natAbs : ℤ) = |(u : ℤ) - v| :=
    Int.natCast_natAbs _
  have h2 : ((((u : ℤ) - v) - 1).natAbs : ℤ) = |(u : ℤ) - v - 1| :=
    Int.natCast_natAbs _
  have h3 : ((((u : ℤ) - v) + 1).natAbs : ℤ) = |(u : ℤ) - v + 1| :=
    Int.natCast_natAbs _
  constructor
  · omega
  constructor <;> omega

/-- Diamond nodes are diamond firings. -/
theorem isDiamond_diamondTime (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k + 1) :
    S.IsDiamond (S.diamondTime hterm u v) := by
  refine ⟨S.diamondTime_lt hterm hu hv, ?_⟩
  rw [S.diamondTime_site hterm hu hv,
    S.remaining_diamondTime hterm hu hv]
  exact (min_add_one_le_diamondCap (k := k) (u := u) (v := v) (by omega) (by omega)).1

/-- **Exact neighbour remaining counts at a diamond node** (general
`u, v`, extending `remaining_diamondTime_of_le` in `GInvariant.lean`):
at time `τ(u, v)`, `σ = u - v`, the remaining counts at `σ - 1, σ, σ + 1`
are `min u (v + 1)`, `min u v + 1`, `min (u + 1) v`.  Lower bounds come
from the future nodes `(u - 1, v)` and `(u, v - 1)`; the count equation
at `σ` (exactly three chips) pins the sum. -/
theorem remaining_diamondTime_neighbours
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k + 1) :
    S.remaining (S.diamondTime hterm u v) (((u : ℤ) - v) - 1)
        = min u (v + 1) ∧
    S.remaining (S.diamondTime hterm u v) ((u : ℤ) - v)
        = min u v + 1 ∧
    S.remaining (S.diamondTime hterm u v) (((u : ℤ) - v) + 1)
        = min (u + 1) v := by
  set t := S.diamondTime hterm u v with ht_def
  set σ : ℤ := (u : ℤ) - v with hσ_def
  have htT : t < S.T := S.diamondTime_lt hterm hu hv
  have hremσ : S.remaining t σ = min u v + 1 :=
    S.remaining_diamondTime hterm hu hv
  -- Lower bound at `σ - 1` from the future node `(u - 1, v)`.
  have hgeMinus : min u (v + 1) ≤ S.remaining t (σ - 1) := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · simp [hu0]
    · have hlt : t < S.diamondTime hterm (u - 1) v :=
        S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) hv
      have hsite : (((u - 1 : ℕ) : ℤ) - (v : ℤ)) = σ - 1 := by
        have hcast : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
        rw [hcast]; ring
      have hrem := S.remaining_diamondTime hterm (u := u - 1) (v := v)
        (by omega) hv
      rw [hsite] at hrem
      have hanti := S.remaining_antitone (le_of_lt hlt) (σ - 1)
      omega
  -- Lower bound at `σ + 1` from the future node `(u, v - 1)`.
  have hgePlus : min (u + 1) v ≤ S.remaining t (σ + 1) := by
    rcases Nat.eq_zero_or_pos v with hv0 | hv0
    · simp [hv0]
    · have hlt : t < S.diamondTime hterm u (v - 1) :=
        S.diamondTime_lt_of_lt_right hterm (by omega) hu (by omega)
      have hsite : ((u : ℤ) - ((v - 1 : ℕ) : ℤ)) = σ + 1 := by
        have hcast : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
        rw [hcast]; ring
      have hrem := S.remaining_diamondTime hterm (u := u) (v := v - 1)
        hu (by omega)
      rw [hsite] at hrem
      have hanti := S.remaining_antitone (le_of_lt hlt) (σ + 1)
      omega
  -- The count equation at `σ`.
  have hcount3 : count (S.pos t) σ = 3 := (S.diamond_grid hterm hu hv).1
  have hfinal : finalCount k σ = if u = v then 1 else 2 := by
    have hnat : σ.natAbs ≤ k := by
      have hcast : (σ.natAbs : ℤ) = |σ| := Int.natCast_natAbs _
      omega
    by_cases huv : u = v
    · subst huv
      simp [hσ_def, finalCount]
    · rw [ite_eq_right huv]
      unfold finalCount
      simp [show σ.natAbs ≤ k + 1 by omega,
        show σ ≠ 0 by
          intro hσ0
          apply huv
          have h' : (u : ℤ) = (v : ℤ) := by omega
          exact_mod_cast h',
        show σ.natAbs ≠ k + 1 by omega]
  have hcountEq := S.count_eq_final_add (le_of_lt htT) σ
  rw [hcount3, hfinal] at hcountEq
  -- Convert remaining counts to integers in the count equation.
  have hcast : ∀ i : ℤ, (odometer k i : ℤ) - S.firings t i
      = (S.remaining t i : ℤ) := by
    intro i
    unfold remaining
    rw [Nat.cast_sub (S.firings_le_odometer (le_of_lt htT) i)]
  rw [hcast σ, hcast (σ - 1), hcast (σ + 1), hremσ] at hcountEq
  have hsum : S.remaining t (σ - 1) + S.remaining t (σ + 1)
      = min u (v + 1) + min (u + 1) v := by
    by_cases huv : u = v <;> simp [huv] at hcountEq <;> omega
  exact ⟨by omega, hremσ, by omega⟩

/-- No firing at `i` in `[t₁, t₂)` if the remaining count at `i` is the
same at both ends. -/
theorem site_ne_of_remaining_eq {t₁ t₂ s : ℕ} {i : ℤ}
    (hT : t₂ ≤ S.T)
    (h : S.remaining t₂ i = S.remaining t₁ i)
    (hs₁ : t₁ ≤ s) (hs₂ : s < t₂) : S.site s ≠ i := by
  apply S.site_ne_of_firings_eq _ hs₁ hs₂
  have h1 := S.firings_le_odometer (le_trans (le_trans hs₁ (le_of_lt hs₂)) hT) i
  have h2 := S.firings_le_odometer hT i
  unfold remaining at h
  omega

/-- If the remaining count at `i` drops by exactly one over `[t₁, t₂)`
and the firing at `w ∈ [t₁, t₂)` is at `i`, no other step in the
interval fires at `i`. -/
theorem site_ne_of_remaining_eq_add_one {t₁ t₂ w s : ℕ} {i : ℤ}
    (hT : t₂ ≤ S.T)
    (h : S.remaining t₁ i = S.remaining t₂ i + 1)
    (hw₁ : t₁ ≤ w) (hw₂ : w < t₂) (hwsite : S.site w = i)
    (hs₁ : t₁ ≤ s) (hs₂ : s < t₂) (hsw : s ≠ w) :
    S.site s ≠ i := by
  apply S.site_ne_of_firings_le_add_one _ hw₁ hw₂ hwsite hs₁ hs₂ hsw
  have h1 := S.firings_le_odometer (le_trans (le_trans hw₁ (le_of_lt hw₂)) hT) i
  have h2 := S.firings_le_odometer hT i
  unfold remaining at h
  omega

/-! ## Position staying, movement, crossing -/

/-- A chip at site `p` stays there over an interval with no firing
at `p`. -/
theorem pos_eq_of_no_firing {t₁ t₂ : ℕ} {c : Label k} {p : ℤ}
    (h : t₁ ≤ t₂) (hT : t₂ ≤ S.T) (hpos : S.pos t₁ c = p)
    (hno : ∀ s, t₁ ≤ s → s < t₂ → S.site s ≠ p) :
    S.pos t₂ c = p := by
  induction h with
  | refl => exact hpos
  | @step t₂ h ih =>
    have ht₂ : t₂ < S.T := by omega
    have ih' := ih (by omega) (fun s hs₁ hs₂ => hno s hs₁ (by omega))
    by_cases hc : c = S.a t₂ ∨ c = S.c t₂
    · obtain ⟨-, -, ha, -, hc', -⟩ := S.step t₂ ht₂
      exfalso
      apply hno t₂ h (by omega)
      rcases hc with rfl | rfl
      · rw [← ha, ih']
      · rw [← hc', ih']
    · push Not at hc
      rw [S.pos_succ_of_not_mem ht₂ hc, ih']

/-- A chip's position is constant over an interval in which it is
never the left- or right-moving fired chip. -/
theorem pos_eq_of_no_involvement {t₁ t₂ : ℕ} {c : Label k}
    (h : t₁ ≤ t₂) (hT : t₂ ≤ S.T)
    (hno : ∀ s, t₁ ≤ s → s < t₂ → c ≠ S.a s ∧ c ≠ S.c s) :
    S.pos t₂ c = S.pos t₁ c := by
  induction h with
  | refl => rfl
  | @step t₂ h ih =>
    have ht₂ : t₂ < S.T := by omega
    rw [S.pos_succ_of_not_mem ht₂ (hno t₂ h (by omega)),
      ih (by omega) (fun s hs₁ hs₂ => hno s hs₁ (by omega))]

/-- If a chip leaves site `p` over `[t₁, t₂]`, some step in between
fires at `p` with the chip as `a`- or `c`-chip. -/
theorem exists_firing_of_pos_ne {t₁ t₂ : ℕ} {c : Label k} {p : ℤ}
    (h : t₁ < t₂) (hT : t₂ ≤ S.T) (hpos : S.pos t₁ c = p)
    (hne : S.pos t₂ c ≠ p) :
    ∃ s, t₁ ≤ s ∧ s < t₂ ∧ S.site s = p ∧ (c = S.a s ∨ c = S.c s) := by
  have hex : ∃ t, t₁ < t ∧ t ≤ t₂ ∧ S.pos t c ≠ p := ⟨t₂, h, le_refl _, hne⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (t₁ < m ∧ m ≤ t₂ ∧ S.pos m c ≠ p) :=
    fun m hm => Nat.find_min hex hm
  set t := Nat.find hex with ht_def
  obtain ⟨ht₁, ht₂, htne⟩ := hspec
  have htmin : ∀ t', t' < t → ¬ (t₁ < t' ∧ t' ≤ t₂ ∧ S.pos t' c ≠ p) :=
    fun t' ht' => hmin t' ht'
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hspos : S.pos s c = p := by
    by_contra hne'
    rcases eq_or_lt_of_le (show t₁ ≤ s by omega) with h' | h'
    · exact hne' (by rw [← h']; exact hpos)
    · exact htmin s (by omega) ⟨h', by omega, hne'⟩
  have hsT : s < S.T := by omega
  obtain ⟨-, -, ha, -, hc, hstep⟩ := S.step s hsT
  have hmem : c = S.a s ∨ c = S.c s := by
    by_contra hcon
    push Not at hcon
    apply htne
    rw [hs, S.pos_succ_of_not_mem hsT hcon, hspos]
  refine ⟨s, by omega, by omega, ?_, hmem⟩
  rcases hmem with rfl | rfl
  · rw [← ha, hspos]
  · rw [← hc, hspos]

/-- Leftward edge crossing: a chip that goes from `> h` to `≤ h`
crosses via a firing at `h + 1` as the `a`-chip. -/
theorem exists_crossing_left {t₁ t₂ : ℕ} {c : Label k} {h : ℤ}
    (hle : t₁ ≤ t₂) (hT : t₂ ≤ S.T)
    (hpos : h < S.pos t₁ c) (hne : S.pos t₂ c ≤ h) :
    ∃ s, t₁ ≤ s ∧ s < t₂ ∧ S.site s = h + 1 ∧ c = S.a s ∧
      S.pos s c = h + 1 := by
  have hex : ∃ t, t₁ < t ∧ t ≤ t₂ ∧ S.pos t c ≤ h := by
    rcases eq_or_lt_of_le hle with h' | h'
    · rw [h'] at hpos; omega
    · exact ⟨t₂, h', le_refl _, hne⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (t₁ < m ∧ m ≤ t₂ ∧ S.pos m c ≤ h) :=
    fun m hm => Nat.find_min hex hm
  set t := Nat.find hex with ht_def
  obtain ⟨ht₁, ht₂, htle⟩ := hspec
  have htmin : ∀ t', t' < t → ¬ (t₁ < t' ∧ t' ≤ t₂ ∧ S.pos t' c ≤ h) :=
    fun t' ht' => hmin t' ht'
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hspos : h < S.pos s c := by
    by_contra hle'
    push Not at hle'
    rcases eq_or_lt_of_le (show t₁ ≤ s by omega) with h' | h'
    · rw [h'] at hpos; omega
    · exact htmin s (by omega) ⟨h', by omega, hle'⟩
  have hsT : s < S.T := by omega
  have hcases := S.pos_succ_cases hsT c
  rw [← hs] at hcases
  have hspos_eq : S.pos s c = h + 1 ∧ S.pos t c = h := by
    rcases hcases with h' | h' | h' <;> omega
  obtain ⟨-, -, ha, -, hcpos, -⟩ := S.step s hsT
  have hca : c = S.a s := by
    by_contra hcon
    by_cases hc : c = S.c s
    · rw [hs, hc, S.pos_succ_c hsT] at hspos_eq
      omega
    · rw [hs, S.pos_succ_of_not_mem hsT ⟨hcon, hc⟩] at hspos_eq
      omega
  exact ⟨s, by omega, by omega, by rw [← ha, ← hca]; exact hspos_eq.1, hca,
    hspos_eq.1⟩

/-- The triple fired at a diamond node is exactly the set of chips at
its site just before the move: any chip there is in the triple. -/
theorem involved_of_pos_eq_diamondTime
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k + 1) {c : Label k}
    (hpos : S.pos (S.diamondTime hterm u v) c = (u : ℤ) - v) :
    S.Involved (S.diamondTime hterm u v) c := by
  set t := S.diamondTime hterm u v with ht_def
  have htT : t < S.T := S.diamondTime_lt hterm hu hv
  have hsite : S.site t = (u : ℤ) - v := S.diamondTime_site hterm hu hv
  have hcount3 : count (S.pos t) (S.site t) = 3 := by
    have h := (S.diamond_grid hterm hu hv).1
    rwa [← hsite] at h
  obtain ⟨h1, h2, ha, hb, hc, -⟩ := S.step t htT
  have hsub : ({S.a t, S.b t, S.c t} : Finset (Label k)) ⊆
      Finset.univ.filter (fun w => S.pos t w = S.site t) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({S.a t, S.b t, S.c t} : Finset (Label k)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [ne_of_lt h2]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
  have hfilter : (Finset.univ.filter
      (fun w => S.pos t w = S.site t)).card = 3 := by
    have h := hcount3
    rw [count_eq_card] at h
    exact_mod_cast h
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hfilter])
  have hmem : c ∈ Finset.univ.filter (fun w => S.pos t w = S.site t) := by
    simp [hpos, hsite]
  rw [← heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem

/-! ## Diamond firings are diamond nodes; antitonicity -/

/-- Antitonicity of `τ` in both coordinates (weak form). -/
theorem diamondTime_le_of_le (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v u' v' : ℕ} (hu : u ≤ u') (hv : v ≤ v')
    (hu' : u' < k + 1) (hv' : v' < k + 1) :
    S.diamondTime hterm u' v' ≤ S.diamondTime hterm u v := by
  have step1 : S.diamondTime hterm u' v' ≤ S.diamondTime hterm u v' := by
    rcases eq_or_lt_of_le hu with rfl | hu_lt
    · exact le_refl _
    · exact le_of_lt (S.diamondTime_lt_of_lt_left hterm hu_lt hu' hv')
  have step2 : S.diamondTime hterm u v' ≤ S.diamondTime hterm u v := by
    rcases eq_or_lt_of_le hv with rfl | hv_lt
    · exact le_refl _
    · exact le_of_lt (S.diamondTime_lt_of_lt_right hterm hv_lt
        (by omega) hv')
  exact le_trans step1 step2

/-- Two firings at the same site with the same remaining count are
the same firing. -/
theorem eq_of_site_eq_remaining_eq {t₁ t₂ : ℕ} {i : ℤ}
    (h₁ : t₁ < S.T) (h₂ : t₂ < S.T)
    (hs₁ : S.site t₁ = i) (hs₂ : S.site t₂ = i)
    (hrem : S.remaining t₁ i = S.remaining t₂ i) : t₁ = t₂ := by
  have hf : S.firings t₁ i = S.firings t₂ i := by
    have hle₁ := S.firings_le_odometer (le_of_lt h₁) i
    have hle₂ := S.firings_le_odometer (le_of_lt h₂) i
    unfold remaining at hrem
    omega
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · have := S.firings_lt_of_site_eq hs₁ h
    omega
  · exact h
  · have := S.firings_lt_of_site_eq hs₂ h
    omega

/-- Every diamond firing is a diamond node `τ(u, v)`: its coordinates
are recovered from its site and remaining count. -/
theorem exists_node_of_isDiamond (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {t : ℕ} (ht : S.IsDiamond t) :
    ∃ u v : ℕ, u < k + 1 ∧ v < k + 1 ∧ t = S.diamondTime hterm u v := by
  obtain ⟨htT, hrem_le⟩ := ht
  set i := S.site t with hi_def
  set r := S.remaining t i with hr_def
  have hr_pos : 0 < r := S.remaining_pos_of_site_eq htT rfl
  have hn : i.natAbs ≤ k := by
    unfold diamondCap at hrem_le
    omega
  have hcap : r ≤ k + 1 - i.natAbs := hrem_le
  by_cases hi : 0 ≤ i
  · refine ⟨i.natAbs + (r - 1), r - 1, by omega, by omega, ?_⟩
    apply S.eq_of_site_eq_remaining_eq htT
      (S.diamondTime_lt hterm (by omega) (by omega)) rfl
    · rw [← hi_def, S.diamondTime_site hterm (by omega) (by omega)]
      have hcast : ((i.natAbs + (r - 1) : ℕ) : ℤ) - ((r - 1 : ℕ) : ℤ)
          = (i.natAbs : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast
        ring
      rw [hcast, Int.natAbs_of_nonneg hi]
    · rw [← hi_def]
      have hsite : ((i.natAbs + (r - 1) : ℕ) : ℤ) - ((r - 1 : ℕ) : ℤ)
          = i := by
        have hcast : ((i.natAbs + (r - 1) : ℕ) : ℤ) - ((r - 1 : ℕ) : ℤ)
            = (i.natAbs : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ r)]
          push_cast
          ring
        rw [hcast, Int.natAbs_of_nonneg hi]
      have hrem_node := S.remaining_diamondTime hterm
        (u := i.natAbs + (r - 1)) (v := r - 1) (by omega) (by omega)
      rw [hsite] at hrem_node
      rw [hrem_node, ← hr_def,
        Nat.min_eq_right (by omega : r - 1 ≤ i.natAbs + (r - 1))]
      omega
  · push Not at hi
    refine ⟨r - 1, i.natAbs + (r - 1), by omega, by omega, ?_⟩
    apply S.eq_of_site_eq_remaining_eq htT
      (S.diamondTime_lt hterm (by omega) (by omega)) rfl
    · rw [← hi_def, S.diamondTime_site hterm (by omega) (by omega)]
      have hcast : ((r - 1 : ℕ) : ℤ) - ((i.natAbs + (r - 1) : ℕ) : ℤ)
          = -((i.natAbs : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast
        ring
      rw [hcast]
      have hcast2 : (i.natAbs : ℤ) = -i := by
        rw [Int.natCast_natAbs, abs_of_neg hi]
      omega
    · rw [← hi_def]
      have hsite : ((r - 1 : ℕ) : ℤ) - ((i.natAbs + (r - 1) : ℕ) : ℤ)
          = i := by
        have hcast : ((r - 1 : ℕ) : ℤ) - ((i.natAbs + (r - 1) : ℕ) : ℤ)
            = -((i.natAbs : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ r)]
          push_cast
          ring
        rw [hcast]
        have hcast2 : (i.natAbs : ℤ) = -i := by
          rw [Int.natCast_natAbs, abs_of_neg hi]
        omega
      have hrem_node := S.remaining_diamondTime hterm
        (u := r - 1) (v := i.natAbs + (r - 1)) (by omega) (by omega)
      rw [hsite] at hrem_node
      rw [hrem_node, ← hr_def,
        Nat.min_eq_left (by omega : r - 1 ≤ i.natAbs + (r - 1))]
      omega

/-- The first diamond firing at a site `i ≥ 0` is the east boundary
node `τ(k, k - |i|)`; every diamond firing at `i` is at or after it. -/
theorem diamondTime_le_of_isDiamond_nonneg
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {t : ℕ} (ht : S.IsDiamond t) (hi : 0 ≤ S.site t) :
    S.diamondTime hterm k (k - (S.site t).natAbs) ≤ t := by
  obtain ⟨htT, hrem_le⟩ := ht
  set i := S.site t with hi_def
  have hr_pos : 0 < S.remaining t i := S.remaining_pos_of_site_eq htT rfl
  have hn : i.natAbs ≤ k := by
    unfold diamondCap at hrem_le
    omega
  by_contra hlt
  push Not at hlt
  have hfir := S.firings_add_one_le_of_site_mem (t₁ := t)
    (t₂ := S.diamondTime hterm k (k - i.natAbs)) (s := t) (i := i)
    (le_refl t) hlt rfl
  have hrem_node : S.remaining (S.diamondTime hterm k (k - i.natAbs)) i
      = diamondCap k i := by
    have hsite : ((k : ℕ) : ℤ) - ((k - i.natAbs : ℕ) : ℤ) = i := by
      rw [Nat.cast_sub hn]
      have hcast : (i.natAbs : ℤ) = i := Int.natAbs_of_nonneg hi
      push_cast
      rw [abs_of_nonneg hi]
      ring
    have h := S.remaining_diamondTime hterm (u := k) (v := k - i.natAbs)
      (by omega) (by omega)
    rw [hsite] at h
    rw [h]
    unfold diamondCap
    omega
  have hle₁ := S.firings_le_odometer (le_of_lt htT) i
  have hle₂ := S.firings_le_odometer
    (t := S.diamondTime hterm k (k - i.natAbs))
    (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))) i
  have hrem_le' : odometer k i - S.firings t i ≤ k + 1 - i.natAbs :=
    hrem_le
  have hrem_node' : odometer k i
      - S.firings (S.diamondTime hterm k (k - i.natAbs)) i
      = k + 1 - i.natAbs := hrem_node
  omega

/-- The first diamond firing at a site `i ≤ 0` is the north boundary
node `τ(k - |i|, k)`. -/
theorem diamondTime_le_of_isDiamond_nonpos
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {t : ℕ} (ht : S.IsDiamond t) (hi : S.site t ≤ 0) :
    S.diamondTime hterm (k - (S.site t).natAbs) k ≤ t := by
  obtain ⟨htT, hrem_le⟩ := ht
  set i := S.site t with hi_def
  have hr_pos : 0 < S.remaining t i := S.remaining_pos_of_site_eq htT rfl
  have hn : i.natAbs ≤ k := by
    unfold diamondCap at hrem_le
    omega
  by_contra hlt
  push Not at hlt
  have hfir := S.firings_add_one_le_of_site_mem (t₁ := t)
    (t₂ := S.diamondTime hterm (k - i.natAbs) k) (s := t) (i := i)
    (le_refl t) hlt rfl
  have hrem_node : S.remaining (S.diamondTime hterm (k - i.natAbs) k) i
      = diamondCap k i := by
    have hsite : ((k - i.natAbs : ℕ) : ℤ) - ((k : ℕ) : ℤ) = i := by
      rw [Nat.cast_sub hn]
      have hcast : (i.natAbs : ℤ) = -i := by
        rw [Int.natCast_natAbs, abs_of_nonpos hi]
      push_cast
      rw [abs_of_nonpos hi]
      ring
    have h := S.remaining_diamondTime hterm (u := k - i.natAbs) (v := k)
      (by omega) (by omega)
    rw [hsite] at h
    rw [h]
    unfold diamondCap
    omega
  have hle₁ := S.firings_le_odometer (le_of_lt htT) i
  have hle₂ := S.firings_le_odometer
    (t := S.diamondTime hterm (k - i.natAbs) k)
    (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))) i
  have hrem_le' : odometer k i - S.firings t i ≤ k + 1 - i.natAbs :=
    hrem_le
  have hrem_node' : odometer k i
      - S.firings (S.diamondTime hterm (k - i.natAbs) k) i
      = k + 1 - i.natAbs := hrem_node
  omega

/-- Once the remaining count at `i` is `0`, site `i` never fires again. -/
theorem site_ne_of_remaining_eq_zero {t s : ℕ} {i : ℤ}
    (ht : t ≤ S.T) (hrem : S.remaining t i = 0)
    (hs₁ : t ≤ s) (hs₂ : s < S.T) : S.site s ≠ i := by
  apply S.site_ne_of_firings_eq_odometer _ hs₁ hs₂
  have hle := S.firings_le_odometer ht i
  unfold remaining at hrem
  omega

/-! ## No firing between predecessor nodes and a node -/

/-- No firing at `σ = u - v` strictly between the diagonal predecessor
`τ(u + 1, v + 1)` and `τ(u, v)`. -/
theorem no_firing_site_between_diag
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k) (hv : v < k) {s : ℕ}
    (hs₁ : S.diamondTime hterm (u + 1) (v + 1) < s)
    (hs₂ : s < S.diamondTime hterm u v) :
    S.site s ≠ (u : ℤ) - v := by
  have hsite_diag : ((u + 1 : ℕ) : ℤ) - ((v + 1 : ℕ) : ℤ)
      = (u : ℤ) - v := by push_cast; ring
  have hrem_diag := S.remaining_diamondTime hterm (u := u + 1)
    (v := v + 1) (by omega) (by omega)
  rw [hsite_diag] at hrem_diag
  have hrem := S.remaining_diamondTime hterm (u := u) (v := v)
    (by omega) (by omega)
  apply S.site_ne_of_remaining_eq_add_one
    (t₁ := S.diamondTime hterm (u + 1) (v + 1))
    (t₂ := S.diamondTime hterm u v)
    (w := S.diamondTime hterm (u + 1) (v + 1)) (i := (u : ℤ) - v)
  · exact le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))
  · rw [hrem_diag, hrem]; omega
  · exact le_refl _
  · exact lt_trans hs₁ hs₂
  · rw [S.diamondTime_site hterm (by omega) (by omega), hsite_diag]
  · exact le_of_lt hs₁
  · exact hs₂
  · omega

/-- No firing at `σ = u - v` in `[τ(u, v + 1), τ(u, v))` (north
predecessor). -/
theorem no_firing_site_between_north
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k) {s : ℕ}
    (hs₁ : S.diamondTime hterm u (v + 1) ≤ s)
    (hs₂ : s < S.diamondTime hterm u v) :
    S.site s ≠ (u : ℤ) - v := by
  have hrem_north := (S.remaining_diamondTime_neighbours hterm
    (u := u) (v := v + 1) hu (by omega)).2.2
  have hsite : ((u : ℤ) - ((v + 1 : ℕ) : ℤ)) + 1 = (u : ℤ) - v := by
    push_cast; ring
  rw [hsite] at hrem_north
  have hrem := S.remaining_diamondTime hterm (u := u) (v := v)
    hu (by omega)
  apply S.site_ne_of_remaining_eq
    (t₁ := S.diamondTime hterm u (v + 1))
    (t₂ := S.diamondTime hterm u v) (i := (u : ℤ) - v)
  · exact le_of_lt (S.diamondTime_lt hterm hu (by omega))
  · rw [hrem, hrem_north]; omega
  · exact hs₁
  · exact hs₂

/-- No firing at `σ = u - v` in `[τ(u + 1, v), τ(u, v))` (east
predecessor). -/
theorem no_firing_site_between_east
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k) (hv : v < k + 1) {s : ℕ}
    (hs₁ : S.diamondTime hterm (u + 1) v ≤ s)
    (hs₂ : s < S.diamondTime hterm u v) :
    S.site s ≠ (u : ℤ) - v := by
  have hrem_east := (S.remaining_diamondTime_neighbours hterm
    (u := u + 1) (v := v) (by omega) hv).1
  have hsite : (((u + 1 : ℕ) : ℤ) - (v : ℤ)) - 1 = (u : ℤ) - v := by
    push_cast; ring
  rw [hsite] at hrem_east
  have hrem := S.remaining_diamondTime hterm (u := u) (v := v)
    (by omega) hv
  apply S.site_ne_of_remaining_eq
    (t₁ := S.diamondTime hterm (u + 1) v)
    (t₂ := S.diamondTime hterm u v) (i := (u : ℤ) - v)
  · exact le_of_lt (S.diamondTime_lt hterm (by omega) hv)
  · rw [hrem, hrem_east]; omega
  · exact hs₁
  · exact hs₂

/-- No firing at `σ - 1` strictly between the north predecessor
`τ(u, v + 1)` and `τ(u, v)`. -/
theorem no_firing_site_sub_one_between_north
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k) {s : ℕ}
    (hs₁ : S.diamondTime hterm u (v + 1) < s)
    (hs₂ : s < S.diamondTime hterm u v) :
    S.site s ≠ ((u : ℤ) - v) - 1 := by
  have hsite_north : (u : ℤ) - ((v + 1 : ℕ) : ℤ)
      = ((u : ℤ) - v) - 1 := by push_cast; ring
  have hrem_north := S.remaining_diamondTime hterm (u := u)
    (v := v + 1) hu (by omega)
  rw [hsite_north] at hrem_north
  have hrem := (S.remaining_diamondTime_neighbours hterm
    (u := u) (v := v) hu (by omega)).1
  apply S.site_ne_of_remaining_eq_add_one
    (t₁ := S.diamondTime hterm u (v + 1))
    (t₂ := S.diamondTime hterm u v)
    (w := S.diamondTime hterm u (v + 1)) (i := ((u : ℤ) - v) - 1)
  · exact le_of_lt (S.diamondTime_lt hterm hu (by omega))
  · rw [hrem_north, hrem]
  · exact le_refl _
  · exact lt_trans hs₁ hs₂
  · rw [S.diamondTime_site hterm hu (by omega), hsite_north]
  · exact le_of_lt hs₁
  · exact hs₂
  · omega

/-- No firing at `σ + 1` strictly between the east predecessor
`τ(u + 1, v)` and `τ(u, v)`. -/
theorem no_firing_site_add_one_between_east
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k) (hv : v < k + 1) {s : ℕ}
    (hs₁ : S.diamondTime hterm (u + 1) v < s)
    (hs₂ : s < S.diamondTime hterm u v) :
    S.site s ≠ ((u : ℤ) - v) + 1 := by
  have hsite_east : ((u + 1 : ℕ) : ℤ) - (v : ℤ)
      = ((u : ℤ) - v) + 1 := by push_cast; ring
  have hrem_east := S.remaining_diamondTime hterm (u := u + 1)
    (v := v) (by omega) hv
  rw [hsite_east] at hrem_east
  have hrem := (S.remaining_diamondTime_neighbours hterm
    (u := u) (v := v) (by omega) hv).2.2
  apply S.site_ne_of_remaining_eq_add_one
    (t₁ := S.diamondTime hterm (u + 1) v)
    (t₂ := S.diamondTime hterm u v)
    (w := S.diamondTime hterm (u + 1) v) (i := ((u : ℤ) - v) + 1)
  · exact le_of_lt (S.diamondTime_lt hterm (by omega) hv)
  · rw [hrem_east, hrem]
  · exact le_refl _
  · exact lt_trans hs₁ hs₂
  · rw [S.diamondTime_site hterm (by omega) hv, hsite_east]
  · exact le_of_lt hs₁
  · exact hs₂
  · omega

/-! ## Predecessor outputs arrive at the node site -/

/-- The `b`-output of the diagonal predecessor is at `σ` just before
`τ(u, v)`. -/
theorem pos_b_diag (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k) (hv : v < k) :
    S.pos (S.diamondTime hterm u v)
        (S.b (S.diamondTime hterm (u + 1) (v + 1))) = (u : ℤ) - v := by
  have hlt : S.diamondTime hterm (u + 1) (v + 1)
      < S.diamondTime hterm u v :=
    lt_trans (S.diamondTime_lt_of_lt_left hterm (by omega)
        (by omega) (by omega))
      (S.diamondTime_lt_of_lt_right hterm (by omega) (by omega)
        (by omega))
  have htT : S.diamondTime hterm (u + 1) (v + 1) < S.T :=
    S.diamondTime_lt hterm (by omega) (by omega)
  have hpos : S.pos (S.diamondTime hterm (u + 1) (v + 1) + 1)
        (S.b (S.diamondTime hterm (u + 1) (v + 1))) = (u : ℤ) - v := by
    rw [S.pos_succ_b htT, S.diamondTime_site hterm (by omega) (by omega)]
    push_cast; ring
  exact S.pos_eq_of_no_firing (by omega)
    (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))) hpos
    (fun s hs₁ hs₂ => S.no_firing_site_between_diag hterm hu hv
      (by omega) hs₂)

/-- The `c`-output of the north predecessor `τ(u, v + 1)` is at `σ`
just before `τ(u, v)` (also for the east boundary `u = k`). -/
theorem pos_c_north (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k) :
    S.pos (S.diamondTime hterm u v)
        (S.c (S.diamondTime hterm u (v + 1))) = (u : ℤ) - v := by
  have hlt : S.diamondTime hterm u (v + 1) < S.diamondTime hterm u v :=
    S.diamondTime_lt_of_lt_right hterm (by omega) hu (by omega)
  have htT : S.diamondTime hterm u (v + 1) < S.T :=
    S.diamondTime_lt hterm hu (by omega)
  have hpos : S.pos (S.diamondTime hterm u (v + 1) + 1)
        (S.c (S.diamondTime hterm u (v + 1))) = (u : ℤ) - v := by
    rw [S.pos_succ_c htT, S.diamondTime_site hterm hu (by omega)]
    push_cast; ring
  exact S.pos_eq_of_no_firing (by omega)
    (le_of_lt (S.diamondTime_lt hterm hu (by omega))) hpos
    (fun s hs₁ hs₂ => S.no_firing_site_between_north hterm hu hv
      (by omega) hs₂)

/-- The `a`-output of the east predecessor `τ(u + 1, v)` is at `σ`
just before `τ(u, v)` (also for the north boundary `v = k`). -/
theorem pos_a_east (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k) (hv : v < k + 1) :
    S.pos (S.diamondTime hterm u v)
        (S.a (S.diamondTime hterm (u + 1) v)) = (u : ℤ) - v := by
  have hlt : S.diamondTime hterm (u + 1) v < S.diamondTime hterm u v :=
    S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) hv
  have htT : S.diamondTime hterm (u + 1) v < S.T :=
    S.diamondTime_lt hterm (by omega) hv
  have hpos : S.pos (S.diamondTime hterm (u + 1) v + 1)
        (S.a (S.diamondTime hterm (u + 1) v)) = (u : ℤ) - v := by
    rw [S.pos_succ_a htT, S.diamondTime_site hterm (by omega) hv]
    push_cast; ring
  exact S.pos_eq_of_no_firing (by omega)
    (le_of_lt (S.diamondTime_lt hterm (by omega) hv)) hpos
    (fun s hs₁ hs₂ => S.no_firing_site_between_east hterm hu hv
      (by omega) hs₂)

/-! ## Cell decomposition and token routing -/

/-- **Cell decomposition** (design-3 §2(a)): for `u, v < k`, the triple
at `τ(u, v)` is exactly the three predecessor outputs
`b(τ(u+1,v+1))`, `c(τ(u,v+1))`, `a(τ(u+1,v))`. -/
theorem involved_diamondTime_iff (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k) (hv : v < k) (c : Label k) :
    S.Involved (S.diamondTime hterm u v) c ↔
      c = S.b (S.diamondTime hterm (u + 1) (v + 1)) ∨
      c = S.c (S.diamondTime hterm u (v + 1)) ∨
      c = S.a (S.diamondTime hterm (u + 1) v) := by
  set σ : ℤ := (u : ℤ) - v with hσ_def
  set b₁ := S.b (S.diamondTime hterm (u + 1) (v + 1)) with hb₁
  set c₂ := S.c (S.diamondTime hterm u (v + 1)) with hc₂
  set a₃ := S.a (S.diamondTime hterm (u + 1) v) with ha₃
  have hpos_b₁ : S.pos (S.diamondTime hterm u v) b₁ = σ :=
    S.pos_b_diag hterm hu hv
  have hpos_c₂ : S.pos (S.diamondTime hterm u v) c₂ = σ :=
    S.pos_c_north hterm (by omega) hv
  have hpos_a₃ : S.pos (S.diamondTime hterm u v) a₃ = σ :=
    S.pos_a_east hterm hu (by omega)
  -- Distinctness of the three outputs.
  have hτ_diag_north : S.diamondTime hterm (u + 1) (v + 1)
      < S.diamondTime hterm u (v + 1) :=
    S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) (by omega)
  have hτ_diag_east : S.diamondTime hterm (u + 1) (v + 1)
      < S.diamondTime hterm (u + 1) v :=
    S.diamondTime_lt_of_lt_right hterm (by omega) (by omega) (by omega)
  have hτ_north : S.diamondTime hterm u (v + 1)
      < S.diamondTime hterm u v :=
    S.diamondTime_lt_of_lt_right hterm (by omega) (by omega) (by omega)
  have hτ_east : S.diamondTime hterm (u + 1) v
      < S.diamondTime hterm u v :=
    S.diamondTime_lt_of_lt_left hterm (by omega) (by omega) (by omega)
  have hpos_b₁_after : S.pos (S.diamondTime hterm (u + 1) (v + 1) + 1)
      b₁ = σ := by
    rw [hb₁, S.pos_succ_b (S.diamondTime_lt hterm (by omega) (by omega)),
      S.diamondTime_site hterm (by omega) (by omega)]
    push_cast; ring
  have hne_b₁_c₂ : b₁ ≠ c₂ := by
    intro hEq
    have hpos : S.pos (S.diamondTime hterm u (v + 1)) b₁ = σ :=
      S.pos_eq_of_no_firing (by omega)
        (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega)))
        hpos_b₁_after
        (fun s hs₁ hs₂ => S.no_firing_site_between_diag hterm hu hv
          (by omega) (lt_trans hs₂ hτ_north))
    obtain ⟨-, -, -, -, hcpos, -⟩ := S.step
      (S.diamondTime hterm u (v + 1))
      (S.diamondTime_lt hterm (by omega) (by omega))
    rw [hEq, hc₂] at hpos
    rw [S.diamondTime_site hterm (by omega) (by omega)] at hcpos
    omega
  have hne_b₁_a₃ : b₁ ≠ a₃ := by
    intro hEq
    have hpos : S.pos (S.diamondTime hterm (u + 1) v) b₁ = σ :=
      S.pos_eq_of_no_firing (by omega)
        (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega)))
        hpos_b₁_after
        (fun s hs₁ hs₂ => S.no_firing_site_between_diag hterm hu hv
          (by omega) (lt_trans hs₂ hτ_east))
    obtain ⟨-, -, hapos, -, -, -⟩ := S.step
      (S.diamondTime hterm (u + 1) v)
      (S.diamondTime_lt hterm (by omega) (by omega))
    rw [hEq, ha₃] at hpos
    rw [S.diamondTime_site hterm (by omega) (by omega)] at hapos
    omega
  have hne_c₂_a₃ : c₂ ≠ a₃ := by
    intro hEq
    rcases lt_trichotomy (S.diamondTime hterm u (v + 1))
        (S.diamondTime hterm (u + 1) v) with h | h | h
    · have hpos_c₂_after : S.pos (S.diamondTime hterm u (v + 1) + 1)
          c₂ = σ := by
        rw [hc₂, S.pos_succ_c (S.diamondTime_lt hterm (by omega)
            (by omega)),
          S.diamondTime_site hterm (by omega) (by omega)]
        push_cast; ring
      have hpos : S.pos (S.diamondTime hterm (u + 1) v) c₂ = σ :=
        S.pos_eq_of_no_firing (by omega)
          (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega)))
          hpos_c₂_after
          (fun s hs₁ hs₂ => S.no_firing_site_between_north hterm
            (by omega) hv (by omega) (lt_trans hs₂ hτ_east))
      obtain ⟨-, -, hapos, -, -, -⟩ := S.step
        (S.diamondTime hterm (u + 1) v)
        (S.diamondTime_lt hterm (by omega) (by omega))
      rw [hEq, ha₃] at hpos
      rw [S.diamondTime_site hterm (by omega) (by omega)] at hapos
      omega
    · have hsite₁ := S.diamondTime_site hterm (x := u) (y := v + 1)
        (by omega) (by omega)
      have hsite₂ := S.diamondTime_site hterm (x := u + 1) (y := v)
        (by omega) (by omega)
      rw [h] at hsite₁
      omega
    · have hpos_a₃_after : S.pos (S.diamondTime hterm (u + 1) v + 1)
          a₃ = σ := by
        rw [ha₃, S.pos_succ_a (S.diamondTime_lt hterm (by omega)
            (by omega)),
          S.diamondTime_site hterm (by omega) (by omega)]
        push_cast; ring
      have hpos : S.pos (S.diamondTime hterm u (v + 1)) a₃ = σ :=
        S.pos_eq_of_no_firing (by omega)
          (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega)))
          hpos_a₃_after
          (fun s hs₁ hs₂ => S.no_firing_site_between_east hterm hu
            (by omega) (by omega) (lt_trans hs₂ hτ_north))
      obtain ⟨-, -, -, -, hcpos, -⟩ := S.step
        (S.diamondTime hterm u (v + 1))
        (S.diamondTime_lt hterm (by omega) (by omega))
      rw [← hEq, hc₂] at hpos
      rw [S.diamondTime_site hterm (by omega) (by omega)] at hcpos
      omega
  constructor
  · intro hInv
    -- `c` is at `σ`, and the three outputs are all the chips there.
    have htT : S.diamondTime hterm u v < S.T :=
      S.diamondTime_lt hterm (by omega) (by omega)
    obtain ⟨-, -, ha, hb, hc, -⟩ := S.step _ htT
    rw [S.diamondTime_site hterm (by omega) (by omega)] at ha hb hc
    have hpos_c : S.pos (S.diamondTime hterm u v) c = σ := by
      rcases hInv with rfl | rfl | rfl <;> assumption
    have hsub : ({b₁, c₂, a₃} : Finset (Label k)) ⊆
        Finset.univ.filter
          (fun w => S.pos (S.diamondTime hterm u v) w = σ) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard : ({b₁, c₂, a₃} : Finset (Label k)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hne_c₂_a₃]
      · simp [hne_b₁_c₂, hne_b₁_a₃]
    have hfilter : (Finset.univ.filter
        (fun w => S.pos (S.diamondTime hterm u v) w = σ)).card = 3 := by
      have h := (S.diamond_grid hterm (x := u) (y := v) (by omega) (by omega)).1
      rw [count_eq_card, ← hσ_def] at h
      exact_mod_cast h
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard, hfilter])
    have hmem : c ∈ Finset.univ.filter
        (fun w => S.pos (S.diamondTime hterm u v) w = σ) := by
      simp [hpos_c]
    rw [← heq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  · intro h
    rcases h with rfl | rfl | rfl
    · exact S.involved_of_pos_eq_diamondTime hterm (u := u) (v := v)
        (by omega) (by omega) hpos_b₁
    · exact S.involved_of_pos_eq_diamondTime hterm (u := u) (v := v)
        (by omega) (by omega) hpos_c₂
    · exact S.involved_of_pos_eq_diamondTime hterm (u := u) (v := v)
        (by omega) (by omega) hpos_a₃

/-- Token routing, `a`-role: the `a`-output of `τ(u, v)` (`u > 0`) is
an input to `τ(u - 1, v)`. -/
theorem involved_succ_a (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu0 : 0 < u) (hu : u < k + 1) (hv : v < k + 1) :
    S.Involved (S.diamondTime hterm (u - 1) v)
      (S.a (S.diamondTime hterm u v)) := by
  by_cases hvk : v < k
  · have h := (S.involved_diamondTime_iff hterm (u := u - 1) (v := v)
      (by omega) hvk (S.a (S.diamondTime hterm u v))).mpr
    apply h
    right; right
    rw [show u - 1 + 1 = u by omega]
  · have hv_eq : v = k := by omega
    rw [hv_eq]
    have hpos := S.pos_a_east hterm (u := u - 1) (v := k) (by omega)
      (by omega)
    rw [show u - 1 + 1 = u by omega] at hpos
    exact S.involved_of_pos_eq_diamondTime hterm (u := u - 1) (v := k)
      (by omega) (by omega) hpos

/-- Token routing, `b`-role: the `b`-output of `τ(u, v)` (`u, v > 0`)
is an input to `τ(u - 1, v - 1)`. -/
theorem involved_succ_b (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu0 : 0 < u) (hv0 : 0 < v)
    (hu : u < k + 1) (hv : v < k + 1) :
    S.Involved (S.diamondTime hterm (u - 1) (v - 1))
      (S.b (S.diamondTime hterm u v)) := by
  have h := (S.involved_diamondTime_iff hterm (u := u - 1) (v := v - 1)
    (by omega) (by omega) (S.b (S.diamondTime hterm u v))).mpr
  apply h
  left
  rw [show u - 1 + 1 = u by omega, show v - 1 + 1 = v by omega]

/-- Token routing, `c`-role: the `c`-output of `τ(u, v)` (`v > 0`) is
an input to `τ(u, v - 1)`. -/
theorem involved_succ_c (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hv0 : 0 < v) (hu : u < k + 1) (hv : v < k + 1) :
    S.Involved (S.diamondTime hterm u (v - 1))
      (S.c (S.diamondTime hterm u v)) := by
  by_cases huk : u < k
  · have h := (S.involved_diamondTime_iff hterm (u := u) (v := v - 1)
      huk (by omega) (S.c (S.diamondTime hterm u v))).mpr
    apply h
    right; left
    rw [show v - 1 + 1 = v by omega]
  · have hu_eq : u = k := by omega
    rw [hu_eq]
    have hpos := S.pos_c_north hterm (u := k) (v := v - 1) (by omega)
      (by omega)
    rw [show v - 1 + 1 = v by omega] at hpos
    exact S.involved_of_pos_eq_diamondTime hterm (u := k) (v := v - 1)
      (by omega) (by omega) hpos

/-! ## Activated chips stay in the diamond -/

/-- After a diamond involvement, a chip's position always satisfies
`remaining ≤ D` at its current site (design-3 §2, activated lemma,
proved as a position invariant). -/
theorem remaining_pos_le_diamondCap_of_isDiamond
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {t₀ : ℕ} {c : Label k} (ht₀ : S.IsDiamond t₀)
    (hInv : S.Involved t₀ c) :
    ∀ d : ℕ, t₀ + 1 + d ≤ S.T →
      S.remaining (t₀ + 1 + d) (S.pos (t₀ + 1 + d) c)
        ≤ diamondCap k (S.pos (t₀ + 1 + d) c) := by
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨u, v, hu, hv, rfl⟩ := S.exists_node_of_isDiamond hterm ht₀
    have htT : S.diamondTime hterm u v < S.T :=
      S.diamondTime_lt hterm hu hv
    have hsite : S.site (S.diamondTime hterm u v) = (u : ℤ) - v :=
      S.diamondTime_site hterm hu hv
    have hneigh := S.remaining_diamondTime_neighbours hterm hu hv
    have hcap := min_add_one_le_diamondCap (k := k) (u := u) (v := v) (by omega) (by omega)
    simp only [Nat.add_zero]
    rcases hInv with rfl | rfl | rfl
    · rw [S.pos_succ_a htT, hsite]
      have hanti := S.remaining_antitone
        (show S.diamondTime hterm u v ≤ S.diamondTime hterm u v + 1
          by omega) (((u : ℤ) - v) - 1)
      omega
    · rw [S.pos_succ_b htT, hsite]
      have hfir : S.firings (S.diamondTime hterm u v + 1) ((u : ℤ) - v)
          = S.firings (S.diamondTime hterm u v) ((u : ℤ) - v) + 1 := by
        rw [S.firings_succ, hsite]; simp
      have hle := S.firings_le_odometer (le_of_lt htT) ((u : ℤ) - v)
      have hrem : S.remaining (S.diamondTime hterm u v + 1)
            ((u : ℤ) - v) = min u v := by
        have h1 : odometer k ((u : ℤ) - v)
            - S.firings (S.diamondTime hterm u v + 1) ((u : ℤ) - v)
            = min u v := by
          have h2 : odometer k ((u : ℤ) - v)
              - S.firings (S.diamondTime hterm u v) ((u : ℤ) - v)
              = min u v + 1 := hneigh.2.1
          omega
        exact h1
      rw [hrem]
      omega
    · rw [S.pos_succ_c htT, hsite]
      have hanti := S.remaining_antitone
        (show S.diamondTime hterm u v ≤ S.diamondTime hterm u v + 1
          by omega) (((u : ℤ) - v) + 1)
      omega
  | succ d ih =>
    intro hT
    have hτT : t₀ + 1 + d < S.T := by omega
    have ih' := ih (by omega)
    have hpos_cases := S.pos_succ_cases hτT c
    by_cases ha : c = S.a (t₀ + 1 + d)
    · -- `a`-role: the firing is diamond, output site is `site - 1`.
      obtain ⟨-, -, hapos, -, -, -⟩ := S.step _ hτT
      have hsite : S.site (t₀ + 1 + d) = S.pos (t₀ + 1 + d) c := by
        rw [← ha] at hapos; exact hapos.symm
      have hdiam : S.IsDiamond (t₀ + 1 + d) :=
        ⟨hτT, by rw [hsite]; exact ih'⟩
      obtain ⟨u, v, hu, hv, hτeq⟩ := S.exists_node_of_isDiamond hterm hdiam
      have hneigh := S.remaining_diamondTime_neighbours hterm hu hv
      have hcap := min_add_one_le_diamondCap (k := k) (u := u) (v := v) (by omega) (by omega)
      have hsite_eq : S.site (t₀ + 1 + d) = (u : ℤ) - v := by
        rw [hτeq]; exact S.diamondTime_site hterm hu hv
      have hpos : S.pos (t₀ + 1 + (d + 1)) c = ((u : ℤ) - v) - 1 := by
        have h : t₀ + 1 + (d + 1) = (t₀ + 1 + d) + 1 := by ring
        rw [h, ha, S.pos_succ_a hτT, hsite_eq]
      rw [hpos]
      have hanti := S.remaining_antitone
        (show t₀ + 1 + d ≤ t₀ + 1 + (d + 1) by omega)
        (((u : ℤ) - v) - 1)
      rw [hτeq] at hanti
      omega
    by_cases hc : c = S.c (t₀ + 1 + d)
    · obtain ⟨-, -, -, -, hcpos, -⟩ := S.step _ hτT
      have hsite : S.site (t₀ + 1 + d) = S.pos (t₀ + 1 + d) c := by
        rw [← hc] at hcpos; exact hcpos.symm
      have hdiam : S.IsDiamond (t₀ + 1 + d) :=
        ⟨hτT, by rw [hsite]; exact ih'⟩
      obtain ⟨u, v, hu, hv, hτeq⟩ := S.exists_node_of_isDiamond hterm hdiam
      have hneigh := S.remaining_diamondTime_neighbours hterm hu hv
      have hcap := min_add_one_le_diamondCap (k := k) (u := u) (v := v) (by omega) (by omega)
      have hsite_eq : S.site (t₀ + 1 + d) = (u : ℤ) - v := by
        rw [hτeq]; exact S.diamondTime_site hterm hu hv
      have hpos : S.pos (t₀ + 1 + (d + 1)) c = ((u : ℤ) - v) + 1 := by
        have h : t₀ + 1 + (d + 1) = (t₀ + 1 + d) + 1 := by ring
        rw [h, hc, S.pos_succ_c hτT, hsite_eq]
      rw [hpos]
      have hanti := S.remaining_antitone
        (show t₀ + 1 + d ≤ t₀ + 1 + (d + 1) by omega)
        (((u : ℤ) - v) + 1)
      rw [hτeq] at hanti
      omega
    · have hpos : S.pos (t₀ + 1 + (d + 1)) c = S.pos (t₀ + 1 + d) c := by
        have h : t₀ + 1 + (d + 1) = (t₀ + 1 + d) + 1 := by ring
        rw [h, S.pos_succ_of_not_mem hτT ⟨ha, hc⟩]
      rw [hpos]
      exact le_trans (S.remaining_antitone (by omega) _) ih'

/-- Every involvement of a chip after a diamond involvement is itself
a diamond firing. -/
theorem isDiamond_of_involved_after (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {t₀ s : ℕ} {c : Label k} (ht₀ : S.IsDiamond t₀)
    (hInv₀ : S.Involved t₀ c) (h : t₀ < s) (hsT : s < S.T)
    (hInv : S.Involved s c) : S.IsDiamond s := by
  obtain ⟨-, -, ha, hb, hc, -⟩ := S.step s hsT
  have hsite : S.site s = S.pos s c := by
    rcases hInv with rfl | rfl | rfl
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
  refine ⟨hsT, ?_⟩
  rw [hsite]
  have hinv := S.remaining_pos_le_diamondCap_of_isDiamond hterm ht₀ hInv₀
    (s - (t₀ + 1)) (by omega)
  rwa [show t₀ + 1 + (s - (t₀ + 1)) = s by omega] at hinv

/-! ## Entry time and entry site -/

/-- A chip is *activated* once it has taken part in a diamond firing. -/
def Activated (S : MoveSeq k) (c : Label k) : Prop :=
  ∃ t, S.IsDiamond t ∧ S.Involved t c

/-- Entry time: the first diamond involvement (`S.T` if none, which
will not happen for terminal sequences). -/
noncomputable def entryTime (S : MoveSeq k) (c : Label k) : ℕ := by
  classical
  exact if h : S.Activated c then Nat.find h else S.T

/-- Entry site `s(c)`: site of the first diamond involvement
(dummy value `-(k + 2)` if none). -/
noncomputable def entrySite (S : MoveSeq k) (c : Label k) : ℤ := by
  classical
  exact if h : S.Activated c then S.site (Nat.find h) else -((k : ℤ) + 2)

theorem entry_spec {c : Label k} (h : S.Activated c) :
    S.IsDiamond (S.entryTime c) ∧ S.Involved (S.entryTime c) c ∧
    S.entrySite c = S.site (S.entryTime c) ∧
    ∀ t, t < S.entryTime c → ¬ (S.IsDiamond t ∧ S.Involved t c) := by
  classical
  unfold entryTime entrySite
  rw [dite_eq_left h, dite_eq_left h]
  obtain ⟨h1, h2⟩ := Nat.find_spec h
  exact ⟨h1, h2, rfl, fun t ht => Nat.find_min h ht⟩

theorem entryTime_le_of_isDiamond_involved {c : Label k} {t : ℕ}
    (ht : S.IsDiamond t) (hInv : S.Involved t c) :
    S.entryTime c ≤ t := by
  classical
  have h : S.Activated c := ⟨t, ht, hInv⟩
  unfold entryTime
  rw [dite_eq_left h]
  exact Nat.find_min' h ⟨ht, hInv⟩

theorem entryTime_eq_of_not_activated_before {c : Label k} {t : ℕ}
    (ht : S.IsDiamond t) (hInv : S.Involved t c)
    (hno : ∀ t', t' < t → ¬ (S.IsDiamond t' ∧ S.Involved t' c)) :
    S.entryTime c = t := by
  have hle := S.entryTime_le_of_isDiamond_involved ht hInv
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exact absurd (S.entry_spec ⟨t, ht, hInv⟩).1
      (fun hd => hno _ h ⟨hd, (S.entry_spec ⟨t, ht, hInv⟩).2.1⟩)

theorem entrySite_of_not_activated {c : Label k}
    (h : ¬ S.Activated c) : S.entrySite c = -((k : ℤ) + 2) := by
  unfold entrySite
  rw [dite_eq_right h]

theorem activated_of_entrySite_pos {c : Label k} {i : ℤ}
    (hi : 0 < i) (h : S.entrySite c = i) : S.Activated c := by
  by_contra hnot
  rw [S.entrySite_of_not_activated hnot] at h
  omega

/-- Boundary entry (design-3 §2(b)): the entry node of an activated
chip is on the east or north boundary `u = k` or `v = k`. -/
theorem entry_node_boundary (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {c : Label k} (h : S.Activated c) :
    ∃ u v : ℕ, u < k + 1 ∧ v < k + 1 ∧ (u = k ∨ v = k) ∧
      S.entryTime c = S.diamondTime hterm u v ∧
      S.entrySite c = (u : ℤ) - v := by
  obtain ⟨hdiam, hInv, hsite, hmin⟩ := S.entry_spec h
  obtain ⟨u, v, hu, hv, hτeq⟩ := S.exists_node_of_isDiamond hterm hdiam
  refine ⟨u, v, hu, hv, ?_, hτeq, ?_⟩
  · by_contra hcon
    push Not at hcon
    have huk : u < k := by omega
    have hvk : v < k := by omega
    rw [hτeq] at hInv
    have hcell := (S.involved_diamondTime_iff hterm huk hvk c).mp hInv
    rcases hcell with rfl | rfl | rfl
    · exact hmin _ (by
        rw [hτeq]
        exact lt_trans (S.diamondTime_lt_of_lt_left hterm (by omega)
            (by omega) (by omega))
          (S.diamondTime_lt_of_lt_right hterm (by omega) (by omega)
            (by omega)))
        ⟨S.isDiamond_diamondTime hterm (by omega) (by omega),
          Or.inr (Or.inl rfl)⟩
    · exact hmin _ (by
        rw [hτeq]
        exact S.diamondTime_lt_of_lt_right hterm (by omega) (by omega)
          (by omega))
        ⟨S.isDiamond_diamondTime hterm (by omega) (by omega),
          Or.inr (Or.inr rfl)⟩
    · exact hmin _ (by
        rw [hτeq]
        exact S.diamondTime_lt_of_lt_left hterm (by omega) (by omega)
          (by omega))
        ⟨S.isDiamond_diamondTime hterm (by omega) (by omega),
          Or.inl rfl⟩
  · rw [hsite, hτeq, S.diamondTime_site hterm hu hv]

/-! ## Last diamond involvement before a node; boundary inputs -/

/-- The last diamond involvement of a chip before time `T₀`, if it was
activated before `T₀`: afterwards its position is constant until `T₀`. -/
theorem exists_last_diamond_involvement
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {T₀ : ℕ} (hT₀ : T₀ ≤ S.T) {c : Label k}
    (h : ∃ t, t < T₀ ∧ S.IsDiamond t ∧ S.Involved t c) :
    ∃ t, t < T₀ ∧ S.IsDiamond t ∧ S.Involved t c ∧
      S.pos T₀ c = S.pos (t + 1) c ∧
      ∀ s, t < s → s < T₀ → ¬ S.Involved s c := by
  classical
  set A := (Finset.range T₀).filter
    (fun t => S.IsDiamond t ∧ S.Involved t c) with hA
  obtain ⟨t₀, ht₀, hd₀, hi₀⟩ := h
  have hne : A.Nonempty := ⟨t₀, by simp [hA, ht₀, hd₀, hi₀]⟩
  set t := A.max' hne with ht_def
  have ht_mem : t ∈ A := A.max'_mem hne
  simp only [hA, Finset.mem_filter, Finset.mem_range] at ht_mem
  obtain ⟨ht_lt, hdiam, hInv⟩ := ht_mem
  have hmax : ∀ s, s < T₀ → S.IsDiamond s → S.Involved s c → s ≤ t := by
    intro s hs hd hi
    exact A.le_max' s (by simp [hA, hs, hd, hi])
  have hno : ∀ s, t < s → s < T₀ → ¬ S.Involved s c := by
    intro s hs hsT₀ hInv_s
    have hsT : s < S.T := by omega
    have hd_s : S.IsDiamond s :=
      S.isDiamond_of_involved_after hterm hdiam hInv hs hsT hInv_s
    have := hmax s hsT₀ hd_s hInv_s
    omega
  refine ⟨t, ht_lt, hdiam, hInv, ?_, hno⟩
  exact S.pos_eq_of_no_involvement (by omega) hT₀ (fun s hs₁ hs₂ =>
    ⟨fun h' => hno s (by omega) hs₂ (Or.inl h'),
     fun h' => hno s (by omega) hs₂ (Or.inr (Or.inr h'))⟩)

/-- Role determination from the position after a firing. -/
theorem role_of_pos_succ_eq {t : ℕ} (ht : t < S.T) {c : Label k}
    {p : ℤ} (hInv : S.Involved t c) (hpos : S.pos (t + 1) c = p) :
    (S.site t = p + 1 ∧ c = S.a t) ∨
    (S.site t = p ∧ c = S.b t) ∨
    (S.site t = p - 1 ∧ c = S.c t) := by
  rcases hInv with rfl | rfl | rfl
  · left
    rw [S.pos_succ_a ht] at hpos
    exact ⟨by omega, rfl⟩
  · right; left
    rw [S.pos_succ_b ht] at hpos
    exact ⟨hpos, rfl⟩
  · right; right
    rw [S.pos_succ_c ht] at hpos
    exact ⟨by omega, rfl⟩

/-- East boundary: an already-activated chip at the site of `τ(k, v)`
(`v < k`) just before the move is the `c`-output of `τ(k, v + 1)`;
the other two triple chips are new. -/
theorem eq_c_north_of_activated_before_east
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {v : ℕ} (hv : v < k) {c : Label k}
    (hpos : S.pos (S.diamondTime hterm k v) c = (k : ℤ) - v)
    (h : ∃ t, t < S.diamondTime hterm k v ∧ S.IsDiamond t ∧
      S.Involved t c) :
    c = S.c (S.diamondTime hterm k (v + 1)) := by
  obtain ⟨t, ht_lt, hdiam, hInv, hpos_eq, -⟩ :=
    S.exists_last_diamond_involvement hterm
      (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))) h
  rw [hpos] at hpos_eq
  have htT : t < S.T := hdiam.1
  rcases S.role_of_pos_succ_eq htT hInv hpos_eq.symm with
    ⟨hsite, -⟩ | ⟨hsite, -⟩ | ⟨hsite, hc⟩
  · -- Site `σ + 1`: first diamond there is at or after `τ(k, v)`.
    exfalso
    have hfirst := S.diamondTime_le_of_isDiamond_nonneg hterm hdiam
      (by rw [hsite]; omega)
    have hnat : (S.site t).natAbs = k + 1 - v := by
      rw [hsite, show ((k : ℤ) - v) + 1 = ((k + 1 - v : ℕ) : ℤ) by omega]
      exact Int.natAbs_natCast _
    rw [hnat] at hfirst
    have hle : S.diamondTime hterm k v
        ≤ S.diamondTime hterm k (k - (k + 1 - v)) :=
      S.diamondTime_le_of_le hterm (le_refl k) (by omega) (by omega)
        (by omega)
    omega
  · -- Site `σ`: first diamond there is `τ(k, v)` itself.
    exfalso
    have hfirst := S.diamondTime_le_of_isDiamond_nonneg hterm hdiam
      (by rw [hsite]; omega)
    have hnat : (S.site t).natAbs = k - v := by
      rw [hsite, show ((k : ℤ) - v) = ((k - v : ℕ) : ℤ) by omega]
      exact Int.natAbs_natCast _
    rw [hnat, show k - (k - v) = v by omega] at hfirst
    omega
  · -- Site `σ - 1`: the north predecessor, by no-firing-between.
    have hfirst := S.diamondTime_le_of_isDiamond_nonneg hterm hdiam
      (by rw [hsite]; omega)
    have hnat : (S.site t).natAbs = k - 1 - v := by
      rw [hsite, show ((k : ℤ) - v) - 1 = ((k - 1 - v : ℕ) : ℤ) by omega]
      exact Int.natAbs_natCast _
    rw [hnat, show k - (k - 1 - v) = v + 1 by omega] at hfirst
    have ht_eq : t = S.diamondTime hterm k (v + 1) := by
      rcases eq_or_lt_of_le hfirst with h' | h'
      · exact h'.symm
      · exfalso
        exact S.no_firing_site_sub_one_between_north hterm (u := k)
          (v := v) (by omega) hv h' ht_lt hsite
    rw [hc, ht_eq]

/-- North boundary: an already-activated chip at the site of `τ(u, k)`
(`u < k`) just before the move is the `a`-output of `τ(u + 1, k)`. -/
theorem eq_a_east_of_activated_before_north
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u : ℕ} (hu : u < k) {c : Label k}
    (hpos : S.pos (S.diamondTime hterm u k) c = (u : ℤ) - k)
    (h : ∃ t, t < S.diamondTime hterm u k ∧ S.IsDiamond t ∧
      S.Involved t c) :
    c = S.a (S.diamondTime hterm (u + 1) k) := by
  obtain ⟨t, ht_lt, hdiam, hInv, hpos_eq, -⟩ :=
    S.exists_last_diamond_involvement hterm
      (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))) h
  rw [hpos] at hpos_eq
  have htT : t < S.T := hdiam.1
  rcases S.role_of_pos_succ_eq htT hInv hpos_eq.symm with
    ⟨hsite, ha⟩ | ⟨hsite, -⟩ | ⟨hsite, -⟩
  · -- Site `σ + 1`: the east predecessor, by no-firing-between.
    have hfirst := S.diamondTime_le_of_isDiamond_nonpos hterm hdiam
      (by rw [hsite]; omega)
    have hnat : (S.site t).natAbs = k - 1 - u := by
      rw [hsite, show ((u : ℤ) - k) + 1 = -(((k - 1 - u : ℕ) : ℤ)) by omega, Int.natAbs_neg]
      exact Int.natAbs_natCast _
    rw [hnat, show k - (k - 1 - u) = u + 1 by omega] at hfirst
    have ht_eq : t = S.diamondTime hterm (u + 1) k := by
      rcases eq_or_lt_of_le hfirst with h' | h'
      · exact h'.symm
      · exfalso
        exact S.no_firing_site_add_one_between_east hterm (u := u)
          (v := k) hu (by omega) h' ht_lt hsite
    rw [ha, ht_eq]
  · -- Site `σ`: first diamond there is `τ(u, k)` itself.
    exfalso
    have hfirst := S.diamondTime_le_of_isDiamond_nonpos hterm hdiam
      (by rw [hsite]; omega)
    have hnat : (S.site t).natAbs = k - u := by
      rw [hsite, show ((u : ℤ) - k) = -(((k - u : ℕ) : ℤ)) by omega, Int.natAbs_neg]
      exact Int.natAbs_natCast _
    rw [hnat, show k - (k - u) = u by omega] at hfirst
    omega
  · -- Site `σ - 1`: first diamond there is at or after `τ(u, k)`.
    exfalso
    have hfirst := S.diamondTime_le_of_isDiamond_nonpos hterm hdiam
      (by rw [hsite]; omega)
    have hnat : (S.site t).natAbs = k + 1 - u := by
      rw [hsite, show ((u : ℤ) - k) - 1 = -(((k + 1 - u : ℕ) : ℤ)) by omega, Int.natAbs_neg]
      exact Int.natAbs_natCast _
    rw [hnat] at hfirst
    have hle : S.diamondTime hterm u k
        ≤ S.diamondTime hterm (k - (k + 1 - u)) k :=
      S.diamondTime_le_of_le hterm (by omega) (le_refl k) (by omega)
        (by omega)
    omega

/-- Corner: no chip at `0` just before `τ(k, k)` was activated before;
all three triple chips are new. -/
theorem not_activated_before_corner
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {c : Label k}
    (hpos : S.pos (S.diamondTime hterm k k) c = 0)
    (h : ∃ t, t < S.diamondTime hterm k k ∧ S.IsDiamond t ∧
      S.Involved t c) : False := by
  obtain ⟨t, ht_lt, hdiam, hInv, hpos_eq, -⟩ :=
    S.exists_last_diamond_involvement hterm
      (le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))) h
  rw [hpos] at hpos_eq
  have htT : t < S.T := hdiam.1
  rcases S.role_of_pos_succ_eq htT hInv hpos_eq.symm with
    ⟨hsite, -⟩ | ⟨hsite, -⟩ | ⟨hsite, -⟩
  · have hfirst := S.diamondTime_le_of_isDiamond_nonneg hterm hdiam
      (by rw [hsite]; norm_num)
    have hnat : (S.site t).natAbs = 1 := by rw [hsite]; rfl
    rw [hnat] at hfirst
    have hle : S.diamondTime hterm k k
        ≤ S.diamondTime hterm k (k - 1) :=
      S.diamondTime_le_of_le hterm (le_refl k) (by omega) (by omega)
        (by omega)
    omega
  · have hfirst := S.diamondTime_le_of_isDiamond_nonneg hterm hdiam
      (by rw [hsite])
    have hnat : (S.site t).natAbs = 0 := by rw [hsite]; rfl
    rw [hnat, Nat.sub_zero] at hfirst
    omega
  · have hfirst := S.diamondTime_le_of_isDiamond_nonpos hterm hdiam
      (by rw [hsite]; norm_num)
    have hnat : (S.site t).natAbs = 1 := by rw [hsite]; rfl
    rw [hnat] at hfirst
    have hle : S.diamondTime hterm k k
        ≤ S.diamondTime hterm (k - 1) k :=
      S.diamondTime_le_of_le hterm (by omega) (le_refl k) (by omega)
        (by omega)
    omega

/-! ## Occupancy, every chip activates, naive bound -/

/-- Occupancy at positive sites (design-3 §2(c), specialised):
at most two chips have entry site `i > 0`. -/
theorem card_filter_entrySite_eq_le_two
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {i : ℤ} (hi : 0 < i) :
    (Finset.univ.filter (fun c : Label k => S.entrySite c = i)).card
      ≤ 2 := by
  by_cases hik : i ≤ k
  · -- Entry node is the east boundary node `τ(k, k - i)`.
    set v := k - i.natAbs with hv_def
    have hi_nat : i = (i.natAbs : ℤ) := (Int.natAbs_of_nonneg (by omega)).symm
    have hnat_le : i.natAbs ≤ k := by
      have h := hik
      rw [hi_nat] at h
      exact_mod_cast h
    have hvk : v < k := by
      have hpos_nat : 0 < i.natAbs := Int.natAbs_pos.mpr (by omega)
      omega
    have hsite_eq : (k : ℤ) - v = i := by
      have hcast : (v : ℤ) = (k : ℤ) - i := by
        rw [hv_def, Nat.cast_sub hnat_le, ← hi_nat]
      omega
    set pred := S.c (S.diamondTime hterm k (v + 1)) with hpred
    have hsub : Finset.univ.filter (fun c : Label k => S.entrySite c = i)
        ⊆ ({S.a (S.diamondTime hterm k v), S.b (S.diamondTime hterm k v),
            S.c (S.diamondTime hterm k v)} : Finset (Label k)) \ {pred} := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hact : S.Activated c := S.activated_of_entrySite_pos hi hc
      obtain ⟨u, v', hu, hv', hbound, htime, hsite⟩ :=
        S.entry_node_boundary hterm hact
      rw [hc] at hsite
      have hu_eq : u = k := by
        rcases hbound with h | h
        · exact h
        · omega
      have hv_eq : v' = v := by
        rw [hu_eq] at hsite
        have : (v' : ℤ) = v := by omega
        exact_mod_cast this
      have hInv : S.Involved (S.diamondTime hterm k v) c := by
        have h := (S.entry_spec hact).2.1
        rwa [htime, hu_eq, hv_eq] at h
      have hne : c ≠ pred := by
        intro hEq
        have hentry_pred : S.entryTime pred
            ≤ S.diamondTime hterm k (v + 1) :=
          S.entryTime_le_of_isDiamond_involved
            (S.isDiamond_diamondTime hterm (by omega) (by omega))
            (Or.inr (Or.inr rfl))
        have hlt : S.diamondTime hterm k (v + 1)
            < S.diamondTime hterm k v :=
          S.diamondTime_lt_of_lt_right hterm (by omega) (by omega)
            (by omega)
        rw [← hEq, htime, hu_eq, hv_eq] at hentry_pred
        omega
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hInv, hne⟩
    have hcard_triple : ({S.a (S.diamondTime hterm k v),
        S.b (S.diamondTime hterm k v),
        S.c (S.diamondTime hterm k v)} : Finset (Label k)).card = 3 := by
      obtain ⟨h1, h2, -⟩ := S.step (S.diamondTime hterm k v)
        (S.diamondTime_lt hterm (by omega) (by omega))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [ne_of_lt h2]
      · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
    have hpred_mem : pred ∈ ({S.a (S.diamondTime hterm k v),
        S.b (S.diamondTime hterm k v),
        S.c (S.diamondTime hterm k v)} : Finset (Label k)) := by
      have hpos := S.pos_c_north hterm (u := k) (v := v) (by omega) hvk
      have hInv := S.involved_of_pos_eq_diamondTime hterm (u := k)
        (v := v) (by omega) (by omega) hpos
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hInv
    calc (Finset.univ.filter (fun c : Label k => S.entrySite c = i)).card
        ≤ (({S.a (S.diamondTime hterm k v),
            S.b (S.diamondTime hterm k v),
            S.c (S.diamondTime hterm k v)} : Finset (Label k))
            \ {pred}).card := Finset.card_le_card hsub
      _ = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hpred_mem),
            hcard_triple, Finset.card_singleton]
  · -- No entry site exceeds `k`.
    have hempty : Finset.univ.filter (fun c : Label k => S.entrySite c = i)
        = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hact : S.Activated c := S.activated_of_entrySite_pos hi hc
      obtain ⟨u, v, hu, hv, -, -, hsite⟩ :=
        S.entry_node_boundary hterm hact
      omega
    rw [hempty]
    simp

/-- Every chip is activated in a terminal sequence: the boundary
nodes contribute `2 + 2 + … + 3 + … + 2 = 4k + 3` new chips, which is
all of them (design-3 §2(c)). -/
theorem activated_all (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (c : Label k) : S.Activated c := by
  -- Boundary nodes and their new-chip sets.
  set B : Finset (ℕ × ℕ) :=
    (Finset.range k).image (fun v => (k, v)) ∪ {(k, k)} ∪
      (Finset.range k).image (fun u => (u, k)) with hB
  set N : ℕ × ℕ → Finset (Label k) := fun n =>
    ({S.a (S.diamondTime hterm n.1 n.2),
      S.b (S.diamondTime hterm n.1 n.2),
      S.c (S.diamondTime hterm n.1 n.2)} : Finset (Label k)) \
    (if n.1 = k ∧ n.2 < k then {S.c (S.diamondTime hterm k (n.2 + 1))}
     else if n.2 = k ∧ n.1 < k then {S.a (S.diamondTime hterm (n.1 + 1) k)}
     else ∅) with hN
  have hB_mem : ∀ n ∈ B, n.1 < k + 1 ∧ n.2 < k + 1 ∧
      (n.1 = k ∨ n.2 = k) := by
    intro n hn
    simp only [hB, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton] at hn
    rcases hn with (h | hEq) | h
    · obtain ⟨v, hv, hEq⟩ := h
      subst hEq
      exact ⟨by omega, by omega, Or.inl rfl⟩
    · subst hEq
      exact ⟨by omega, by omega, Or.inl rfl⟩
    · obtain ⟨u, hu, hEq⟩ := h
      subst hEq
      exact ⟨by omega, by omega, Or.inr rfl⟩
  have hcard_triple : ∀ n : ℕ × ℕ, n.1 < k + 1 → n.2 < k + 1 →
      ({S.a (S.diamondTime hterm n.1 n.2),
        S.b (S.diamondTime hterm n.1 n.2),
        S.c (S.diamondTime hterm n.1 n.2)} : Finset (Label k)).card = 3 := by
    intro n hn1 hn2
    obtain ⟨h1, h2, -⟩ := S.step (S.diamondTime hterm n.1 n.2)
      (S.diamondTime_lt hterm hn1 hn2)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [ne_of_lt h2]
    · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
  have hcard_N : ∀ n ∈ B, (N n).card = if n = (k, k) then 3 else 2 := by
    intro n hn
    obtain ⟨hn1, hn2, hbound⟩ := hB_mem n hn
    by_cases hcorner : n = (k, k)
    · subst hcorner
      simp [hN, hcard_triple (k, k) (by omega) (by omega)]
    · rw [ite_eq_right hcorner]
      rcases hbound with h1 | h2
      · -- East boundary, `n.2 < k`.
        have hn2k : n.2 < k := by
          by_contra hcon
          push Not at hcon
          exact hcorner (Prod.ext h1 (by omega))
        have hN_eq : N n = ({S.a (S.diamondTime hterm n.1 n.2),
            S.b (S.diamondTime hterm n.1 n.2),
            S.c (S.diamondTime hterm n.1 n.2)} : Finset (Label k)) \
            {S.c (S.diamondTime hterm k (n.2 + 1))} := by
          simp [hN, h1, hn2k]
        have hpred_mem : S.c (S.diamondTime hterm k (n.2 + 1)) ∈
            ({S.a (S.diamondTime hterm n.1 n.2),
              S.b (S.diamondTime hterm n.1 n.2),
              S.c (S.diamondTime hterm n.1 n.2)} : Finset (Label k)) := by
          have hpos := S.pos_c_north hterm (u := k) (v := n.2) (by omega)
            hn2k
          have hτeq : S.diamondTime hterm n.1 n.2
              = S.diamondTime hterm k n.2 := by rw [h1]
          have hpos' : S.pos (S.diamondTime hterm n.1 n.2)
              (S.c (S.diamondTime hterm k (n.2 + 1)))
              = (n.1 : ℤ) - n.2 := by
            rw [hτeq, h1]; exact hpos
          have hInv := S.involved_of_pos_eq_diamondTime hterm (u := n.1)
            (v := n.2) hn1 hn2 hpos'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hInv
        rw [hN_eq, Finset.card_sdiff_of_subset
            (Finset.singleton_subset_iff.mpr hpred_mem),
          hcard_triple n hn1 hn2, Finset.card_singleton]
      · have hn1k : n.1 < k := by
          by_contra hcon
          push Not at hcon
          exact hcorner (Prod.ext (by omega) h2)
        have hN_eq : N n = ({S.a (S.diamondTime hterm n.1 n.2),
            S.b (S.diamondTime hterm n.1 n.2),
            S.c (S.diamondTime hterm n.1 n.2)} : Finset (Label k)) \
            {S.a (S.diamondTime hterm (n.1 + 1) k)} := by
          simp [hN, h2, hn1k]
        have hpred_mem : S.a (S.diamondTime hterm (n.1 + 1) k) ∈
            ({S.a (S.diamondTime hterm n.1 n.2),
              S.b (S.diamondTime hterm n.1 n.2),
              S.c (S.diamondTime hterm n.1 n.2)} : Finset (Label k)) := by
          have hpos := S.pos_a_east hterm (u := n.1) (v := k) hn1k
            (by omega)
          have hτeq : S.diamondTime hterm n.1 n.2
              = S.diamondTime hterm n.1 k := by rw [h2]
          have hpos' : S.pos (S.diamondTime hterm n.1 n.2)
              (S.a (S.diamondTime hterm (n.1 + 1) k))
              = (n.1 : ℤ) - n.2 := by
            rw [hτeq, h2]; exact hpos
          have hInv := S.involved_of_pos_eq_diamondTime hterm (u := n.1)
            (v := n.2) hn1 hn2 hpos'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hInv
        rw [hN_eq, Finset.card_sdiff_of_subset
            (Finset.singleton_subset_iff.mpr hpred_mem),
          hcard_triple n hn1 hn2, Finset.card_singleton]
  -- Chips in `N n` enter exactly at node `n`.
  have hentry_N : ∀ n ∈ B, ∀ c ∈ N n,
      S.entryTime c = S.diamondTime hterm n.1 n.2 := by
    intro n hn c hc
    obtain ⟨hn1, hn2, hbound⟩ := hB_mem n hn
    simp only [hN, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hc
    obtain ⟨hInv, hnot_pred⟩ := hc
    apply S.entryTime_eq_of_not_activated_before
      (S.isDiamond_diamondTime hterm hn1 hn2) hInv
    intro t' ht' ⟨hd', hi'⟩
    -- `c` was activated before node `n`: boundary characterisation.
    have hpos_c : S.pos (S.diamondTime hterm n.1 n.2) c
        = (n.1 : ℤ) - n.2 := by
      obtain ⟨-, -, ha, hb, hcpos, -⟩ := S.step _
        (S.diamondTime_lt hterm hn1 hn2)
      rw [S.diamondTime_site hterm hn1 hn2] at ha hb hcpos
      rcases hInv with rfl | rfl | rfl <;> assumption
    by_cases hcorner : n = (k, k)
    · subst hcorner
      simp only at hpos_c
      exact S.not_activated_before_corner hterm (by simpa using hpos_c)
        ⟨t', ht', hd', hi'⟩
    rcases hbound with h1 | h2
    · have hn2k : n.2 < k := by
        by_contra hcon
        push Not at hcon
        exact hcorner (Prod.ext h1 (by omega))
      have hEq : c = S.c (S.diamondTime hterm k (n.2 + 1)) := by
        have hτeq : S.diamondTime hterm n.1 n.2
            = S.diamondTime hterm k n.2 := by rw [h1]
        apply S.eq_c_north_of_activated_before_east hterm hn2k _ _
        · have h := hpos_c; rwa [h1] at h
        · exact ⟨t', by rw [← hτeq]; exact ht', hd', hi'⟩
      apply hnot_pred
      simp [h1, hn2k, hEq]
    · have hn1k : n.1 < k := by
        by_contra hcon
        push Not at hcon
        exact hcorner (Prod.ext (by omega) h2)
      have hEq : c = S.a (S.diamondTime hterm (n.1 + 1) k) := by
        have hτeq : S.diamondTime hterm n.1 n.2
            = S.diamondTime hterm n.1 k := by rw [h2]
        apply S.eq_a_east_of_activated_before_north hterm hn1k _ _
        · have h := hpos_c; rwa [h2] at h
        · exact ⟨t', by rw [← hτeq]; exact ht', hd', hi'⟩
      apply hnot_pred
      simp [h2, hn1k, hEq]
  -- The sets `N n` are pairwise disjoint (`τ` is injective on the grid).
  have hτ_inj : ∀ n₁ ∈ B, ∀ n₂ ∈ B,
      S.diamondTime hterm n₁.1 n₁.2 = S.diamondTime hterm n₂.1 n₂.2 →
      n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ hEq
    obtain ⟨h₁1, h₁2, -⟩ := hB_mem n₁ hn₁
    obtain ⟨h₂1, h₂2, -⟩ := hB_mem n₂ hn₂
    have hsite : (n₁.1 : ℤ) - n₁.2 = (n₂.1 : ℤ) - n₂.2 := by
      have h1 := S.diamondTime_site hterm (x := n₁.1) (y := n₁.2) h₁1 h₁2
      have h2 := S.diamondTime_site hterm (x := n₂.1) (y := n₂.2) h₂1 h₂2
      rw [hEq] at h1
      omega
    have hrem : min n₁.1 n₁.2 = min n₂.1 n₂.2 := by
      have h1 := S.remaining_diamondTime hterm (u := n₁.1) (v := n₁.2)
        h₁1 h₁2
      have h2 := S.remaining_diamondTime hterm (u := n₂.1) (v := n₂.2)
        h₂1 h₂2
      rw [hEq, hsite] at h1
      omega
    apply Prod.ext <;> omega
  have hdisj : (B : Set (ℕ × ℕ)).Pairwise (fun n₁ n₂ => Disjoint (N n₁) (N n₂)) := by
    intro n₁ hn₁ n₂ hn₂ hne
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    apply hne
    apply hτ_inj n₁ hn₁ n₂ hn₂
    rw [← hentry_N n₁ hn₁ c hc₁, ← hentry_N n₂ hn₂ c hc₂]
  -- Count: `2k + 3 + 2k = 4k + 3`.
  have hsum : ∑ n ∈ B, (N n).card = 4 * k + 3 := by
    have hdisj₁ : Disjoint ((Finset.range k).image (fun v => (k, v)))
        ({(k, k)} : Finset (ℕ × ℕ)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      simp only [Finset.mem_image, Finset.mem_range] at hn
      simp only [Finset.mem_singleton] at hn'
      obtain ⟨v, hv, rfl⟩ := hn
      simp at hn'
      omega
    have hdisj₂ : Disjoint
        ((Finset.range k).image (fun v => (k, v)) ∪ {(k, k)})
        ((Finset.range k).image (fun u => (u, k))) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_singleton] at hn hn'
      obtain ⟨u, hu, rfl⟩ := hn'
      rcases hn with ⟨v, hv, hEq⟩ | hEq <;> simp at hEq <;> omega
    rw [hB, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
    have hsum_east : ∑ n ∈ (Finset.range k).image (fun v => (k, v)),
        (N n).card = 2 * k := by
      rw [Finset.sum_image (fun v _ w _ h => by
        simp only [Prod.mk.injEq] at h; exact h.2)]
      calc ∑ v ∈ Finset.range k, (N (k, v)).card
          = ∑ _v ∈ Finset.range k, 2 := by
            apply Finset.sum_congr rfl
            intro v hv
            have hvk : v < k := Finset.mem_range.mp hv
            have hmem : (k, v) ∈ B := by
              rw [hB]
              exact Finset.mem_union_left _
                (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
            rw [hcard_N (k, v) hmem]
            simp [Prod.mk.injEq, show v ≠ k by omega]
        _ = 2 * k := by
            simp [Finset.sum_const, Finset.card_range, mul_comm]
    have hsum_north : ∑ n ∈ (Finset.range k).image (fun u => (u, k)),
        (N n).card = 2 * k := by
      rw [Finset.sum_image (fun u _ w _ h => by
        simp only [Prod.mk.injEq] at h; exact h.1)]
      calc ∑ u ∈ Finset.range k, (N (u, k)).card
          = ∑ _u ∈ Finset.range k, 2 := by
            apply Finset.sum_congr rfl
            intro u hu
            have huk : u < k := Finset.mem_range.mp hu
            have hmem : (u, k) ∈ B := by
              rw [hB]
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
            rw [hcard_N (u, k) hmem]
            simp [Prod.mk.injEq, show u ≠ k by omega]
        _ = 2 * k := by
            simp [Finset.sum_const, Finset.card_range, mul_comm]
    have hsum_corner : ∑ n ∈ ({(k, k)} : Finset (ℕ × ℕ)), (N n).card
        = 3 := by
      have hmem : (k, k) ∈ B := by
        rw [hB]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      rw [Finset.sum_singleton, hcard_N (k, k) hmem]
      simp
    omega
  have hcard_union : (B.biUnion N).card = 4 * k + 3 := by
    rw [Finset.card_biUnion hdisj, hsum]
  have hunion_eq : B.biUnion N = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hcard_union]
    simp [Fintype.card_fin]
  have hc_mem : c ∈ B.biUnion N := by rw [hunion_eq]; simp
  simp only [Finset.mem_biUnion] at hc_mem
  obtain ⟨n, hn, hc⟩ := hc_mem
  obtain ⟨hn1, hn2, -⟩ := hB_mem n hn
  simp only [hN, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton] at hc
  exact ⟨S.diamondTime hterm n.1 n.2,
    S.isDiamond_diamondTime hterm hn1 hn2, hc.1⟩

/-- Naive entry bound (design-5 §3.2 via `pos_le_div_four`):
`s(c) ≤ (c.val + 2) / 4`. -/
theorem entrySite_le_div_four (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    (c : Label k) :
    S.entrySite c ≤ (((c.val + 2) / 4 : ℕ) : ℤ) := by
  have hact := S.activated_all hterm c
  obtain ⟨hdiam, hInv, hsite, -⟩ := S.entry_spec hact
  have hpos : S.pos (S.entryTime c) c = S.entrySite c := by
    obtain ⟨-, -, ha, hb, hc, -⟩ := S.step _ hdiam.1
    rw [hsite]
    rcases hInv with h | h | h <;> nth_rewrite 2 [h] <;> assumption
  rw [← hpos]
  exact S.pos_le_div_four (le_of_lt hdiam.1) c

/-- Naive entry bound in group form: `s(c) ≤ ⌈q/2⌉` for
`q = groupIndex c` (design-3 §1.1 corrected naive bound). -/
theorem entrySite_le_ceil_groupIndex
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2) (c : Label k) :
    S.entrySite c ≤ (((groupIndex c + 1) / 2 : ℕ) : ℤ) := by
  have h1 := S.entrySite_le_div_four hterm c
  have hval : c.val ≤ 2 * groupIndex c := by
    unfold groupIndex
    split <;> omega
  have h2 : (c.val + 2) / 4 ≤ (groupIndex c + 1) / 2 := by omega
  omega

/-! ## Tail bound (Lemma 3.11, extended form) -/

/-- **Tail bound**: for `1 ≤ j` and `P ≤ k + 1`,
`#{c ∈ S_P : s(c) ≥ j} ≤ P - j` (truncated subtraction).
Occupancy `#{s = i} ≤ 2` for `i > 0` plus the naive bound
`s(c) ≤ (c.val + 2) / 4 ≤ P / 2` for `c ∈ S_P`; the even-`P`, `j = 1`
case uses that at the top site `P / 2` only the single chip of value
`2P - 2` in `S_P` can occur. -/
theorem card_filter_groupIndex_lt_entrySite_ge_le
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {P j : ℕ} (hP : P ≤ k + 1) (hj : 1 ≤ j) :
    (Finset.univ.filter (fun c : Label k =>
      groupIndex c < P ∧ (j : ℤ) ≤ S.entrySite c)).card ≤ P - j := by
  -- Entry-site bound for chips in `S_P`.
  have hbound : ∀ c : Label k, groupIndex c < P →
      S.entrySite c ≤ ((P / 2 : ℕ) : ℤ) := by
    intro c hc
    have hval : c.val < 2 * P - 1 :=
      (groupIndex_lt_iff_val_lt hP c).mp hc
    have h1 := S.entrySite_le_div_four hterm c
    have h2 : (c.val + 2) / 4 ≤ P / 2 := by omega
    omega
  by_cases hP1 : P ≤ 1
  · have hempty : Finset.univ.filter (fun c : Label k =>
        groupIndex c < P ∧ (j : ℤ) ≤ S.entrySite c) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hb := hbound c hc.1
      omega
    rw [hempty]
    simp
  by_cases hcase : P % 2 = 0 ∧ j = 1
  · -- Even `P`, `j = 1`: refined top-fiber count.
    obtain ⟨hPeven, rfl⟩ := hcase
    have hsub : Finset.univ.filter (fun c : Label k =>
          groupIndex c < P ∧ (1 : ℤ) ≤ S.entrySite c)
        ⊆ ((Finset.Icc 1 (P / 2 - 1)).biUnion
            (fun i => Finset.univ.filter
              (fun c : Label k => S.entrySite c = (i : ℤ))))
          ∪ Finset.univ.filter (fun c : Label k =>
              groupIndex c < P ∧ S.entrySite c = ((P / 2 : ℕ) : ℤ)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hb := hbound c hc.1
      by_cases htop : S.entrySite c = ((P / 2 : ℕ) : ℤ)
      · exact Finset.mem_union_right _ (by simp [hc.1, htop])
      · apply Finset.mem_union_left
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨(S.entrySite c).toNat, ⟨?_, ?_⟩, ?_⟩
        · have h : (1 : ℤ) ≤ ((S.entrySite c).toNat : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega)]; exact hc.2
          exact_mod_cast h
        · have h : ((S.entrySite c).toNat : ℤ) ≤ ((P / 2 - 1 : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega)]
            omega
          exact_mod_cast h
        · rw [Int.toNat_of_nonneg (by omega)]
    have htop_card : (Finset.univ.filter (fun c : Label k =>
        groupIndex c < P ∧ S.entrySite c = ((P / 2 : ℕ) : ℤ))).card
        ≤ 1 := by
      have hsub₁ : Finset.univ.filter (fun c : Label k =>
            groupIndex c < P ∧ S.entrySite c = ((P / 2 : ℕ) : ℤ))
          ⊆ ({⟨2 * P - 2, by omega⟩} : Finset (Label k)) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hval : c.val < 2 * P - 1 :=
          (groupIndex_lt_iff_val_lt hP c).mp hc.1
        have h1 := S.entrySite_le_div_four hterm c
        rw [hc.2] at h1
        have hval_eq : c.val = 2 * P - 2 := by omega
        simp only [Finset.mem_singleton]
        exact Fin.ext hval_eq
      exact le_trans (Finset.card_le_card hsub₁) (by simp)
    have hbiUnion_card : ((Finset.Icc 1 (P / 2 - 1)).biUnion
        (fun i => Finset.univ.filter
          (fun c : Label k => S.entrySite c = (i : ℤ)))).card
        ≤ 2 * (P / 2 - 1) := by
      calc ((Finset.Icc 1 (P / 2 - 1)).biUnion
            (fun i => Finset.univ.filter
              (fun c : Label k => S.entrySite c = (i : ℤ)))).card
          ≤ ∑ i ∈ Finset.Icc 1 (P / 2 - 1),
              (Finset.univ.filter
                (fun c : Label k => S.entrySite c = (i : ℤ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.Icc 1 (P / 2 - 1), 2 := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_Icc] at hi
            exact S.card_filter_entrySite_eq_le_two hterm (by omega)
        _ = 2 * (P / 2 - 1) := by
            rw [Finset.sum_const, Nat.card_Icc]
            simp [mul_comm]
    calc (Finset.univ.filter (fun c : Label k =>
          groupIndex c < P ∧ (1 : ℤ) ≤ S.entrySite c)).card
        ≤ (((Finset.Icc 1 (P / 2 - 1)).biUnion
            (fun i => Finset.univ.filter
              (fun c : Label k => S.entrySite c = (i : ℤ))))
          ∪ Finset.univ.filter (fun c : Label k =>
              groupIndex c < P ∧ S.entrySite c = ((P / 2 : ℕ) : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ 2 * (P / 2 - 1) + 1 :=
          le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add hbiUnion_card htop_card)
      _ ≤ P - 1 := by omega
  · -- General case: fibers over `j ≤ i ≤ P / 2`, each of size `≤ 2`.
    have hsub : Finset.univ.filter (fun c : Label k =>
          groupIndex c < P ∧ (j : ℤ) ≤ S.entrySite c)
        ⊆ (Finset.Icc j (P / 2)).biUnion
            (fun i => Finset.univ.filter
              (fun c : Label k => S.entrySite c = (i : ℤ))) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hb := hbound c hc.1
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨(S.entrySite c).toNat, ⟨?_, ?_⟩, ?_⟩
      · have h : (j : ℤ) ≤ ((S.entrySite c).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega)]; exact hc.2
        exact_mod_cast h
      · have h : ((S.entrySite c).toNat : ℤ) ≤ ((P / 2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega)]; exact hb
        exact_mod_cast h
      · rw [Int.toNat_of_nonneg (by omega)]
    have hcard : (Finset.univ.filter (fun c : Label k =>
          groupIndex c < P ∧ (j : ℤ) ≤ S.entrySite c)).card
        ≤ 2 * (P / 2 + 1 - j) := by
      calc (Finset.univ.filter (fun c : Label k =>
            groupIndex c < P ∧ (j : ℤ) ≤ S.entrySite c)).card
          ≤ ((Finset.Icc j (P / 2)).biUnion
              (fun i => Finset.univ.filter
                (fun c : Label k => S.entrySite c = (i : ℤ)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i ∈ Finset.Icc j (P / 2),
              (Finset.univ.filter
                (fun c : Label k => S.entrySite c = (i : ℤ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.Icc j (P / 2), 2 := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_Icc] at hi
            exact S.card_filter_entrySite_eq_le_two hterm (by omega)
        _ = 2 * (P / 2 + 1 - j) := by
            rw [Finset.sum_const, Nat.card_Icc]
            simp [mul_comm]
    omega

/-! ## Token row-crossing and westward propagation -/

/-- Remaining count at `σ` just after the diamond move `τ(u, v)`. -/
theorem remaining_diamondTime_add_one
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {u v : ℕ} (hu : u < k + 1) (hv : v < k + 1) :
    S.remaining (S.diamondTime hterm u v + 1) ((u : ℤ) - v)
      = min u v := by
  have htT : S.diamondTime hterm u v < S.T :=
    S.diamondTime_lt hterm hu hv
  have hsite : S.site (S.diamondTime hterm u v) = (u : ℤ) - v :=
    S.diamondTime_site hterm hu hv
  have hfir : S.firings (S.diamondTime hterm u v + 1) ((u : ℤ) - v)
      = S.firings (S.diamondTime hterm u v) ((u : ℤ) - v) + 1 := by
    rw [S.firings_succ, hsite]; simp
  have hle := S.firings_le_odometer (le_of_lt htT) ((u : ℤ) - v)
  have hrem : odometer k ((u : ℤ) - v)
      - S.firings (S.diamondTime hterm u v) ((u : ℤ) - v)
      = min u v + 1 :=
    S.remaining_diamondTime hterm hu hv
  have hgoal : odometer k ((u : ℤ) - v)
      - S.firings (S.diamondTime hterm u v + 1) ((u : ℤ) - v)
      = min u v := by omega
  exact hgoal

/-- **Row crossing** (design-6 §2.2, specialised to row `x`): if chip
`c` is involved in a diamond node `(u, v)` with `v ≥ x` firing before
`τ(x, x)`, and `c` is at a positive position just before `τ(x, x)`,
then `c` crosses row `x` at some node `(u', x)` with `u' > x`, in a
`b`- or `c`-role.  Induction on `u + v` following the token successor;
exit cases either give the crossing node (south exit, `x = 0`) or a
non-positive position, and a successor firing at or after `τ(x, x)`
would dominate `(x, x)` since its site is positive. -/
theorem exists_crossing_node (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {x : ℕ} (hx : x < k + 1) {c : Label k}
    (hpos : 0 < S.pos (S.diamondTime hterm x x) c) :
    ∀ n u v : ℕ, u + v = n → u < k + 1 → v < k + 1 → x ≤ v →
      S.diamondTime hterm u v < S.diamondTime hterm x x →
      S.Involved (S.diamondTime hterm u v) c →
      ∃ u' : ℕ, x < u' ∧ u' < k + 1 ∧
        S.diamondTime hterm u' x < S.diamondTime hterm x x ∧
        S.Involved (S.diamondTime hterm u' x) c ∧
        c ≠ S.a (S.diamondTime hterm u' x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hn hu hv hxv hlt hInv
    have htT : S.diamondTime hterm u v < S.T :=
      S.diamondTime_lt hterm hu hv
    have hsite : S.site (S.diamondTime hterm u v) = (u : ℤ) - v :=
      S.diamondTime_site hterm hu hv
    obtain ⟨h1, h2, ha, hb, hcpos, -⟩ := S.step _ htT
    -- Successor step: follow the token to `(u', v')`.
    have succ_case : ∀ u' v' : ℕ, u' < k + 1 → v' < k + 1 → x ≤ v' →
        u' + v' < u + v →
        S.Involved (S.diamondTime hterm u' v') c →
        S.pos (S.diamondTime hterm u v + 1) c = (u' : ℤ) - v' →
        (∀ s, S.diamondTime hterm u v + 1 ≤ s →
          s < S.diamondTime hterm u' v' →
          S.site s ≠ (u' : ℤ) - v') →
        ∃ u'' : ℕ, x < u'' ∧ u'' < k + 1 ∧
          S.diamondTime hterm u'' x < S.diamondTime hterm x x ∧
          S.Involved (S.diamondTime hterm u'' x) c ∧
          c ≠ S.a (S.diamondTime hterm u'' x) := by
      intro u' v' hu' hv' hxv' hsum hInv' hpos' hno
      by_cases hlt' : S.diamondTime hterm u' v'
          < S.diamondTime hterm x x
      · exact ih (u' + v') (by omega) u' v' rfl hu' hv' hxv' hlt' hInv'
      · exfalso
        push Not at hlt'
        have hpos_eq : S.pos (S.diamondTime hterm x x) c
            = (u' : ℤ) - v' :=
          S.pos_eq_of_no_firing (by omega)
            (le_of_lt (S.diamondTime_lt hterm hx hx)) hpos'
            (fun s hs₁ hs₂ => hno s hs₁ (lt_of_lt_of_le hs₂ hlt'))
        have hu'x : x < u' := by omega
        have hle : S.diamondTime hterm u' v'
            < S.diamondTime hterm x x :=
          lt_of_lt_of_le
            (S.diamondTime_lt_of_lt_left hterm hu'x hu' hv')
            (S.diamondTime_le_of_le hterm (le_refl x) hxv' hx hv')
        omega
    rcases hInv with hrole | hrole | hrole
    · -- `a`-role.
      by_cases hu0 : u = 0
      · -- West exit: position `-v - 1 ≤ 0` forever after.
        exfalso
        subst hu0
        have hpos_after : S.pos (S.diamondTime hterm 0 v + 1) c
            = -((v : ℤ)) - 1 := by
          rw [hrole, S.pos_succ_a htT, hsite]
          simp
        have hrem0 : S.remaining (S.diamondTime hterm 0 v)
            (-((v : ℤ)) - 1) = 0 := by
          have h := (S.remaining_diamondTime_neighbours hterm
            (u := 0) (v := v) (by omega) hv).1
          simp only [Nat.cast_zero, zero_sub] at h
          rw [show -((v : ℤ)) - 1 = (-(v : ℤ)) - 1 by ring]
          simpa using h
        have hpos_eq : S.pos (S.diamondTime hterm x x) c
            = -((v : ℤ)) - 1 :=
          S.pos_eq_of_no_firing (by omega)
            (le_of_lt (S.diamondTime_lt hterm hx hx)) hpos_after
            (fun s hs₁ hs₂ => S.site_ne_of_remaining_eq_zero
              (le_of_lt htT) hrem0 (by omega)
              (lt_of_lt_of_le hs₂
                (le_of_lt (S.diamondTime_lt hterm hx hx))))
        omega
      · -- Successor `(u - 1, v)`.
        apply succ_case (u - 1) v (by omega) hv hxv (by omega)
        · rw [hrole]
          exact S.involved_succ_a hterm (by omega) hu hv
        · rw [hrole, S.pos_succ_a htT, hsite]
          have hcast : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
          rw [hcast]; ring
        · intro s hs₁ hs₂
          have hsite' : ((u - 1 : ℕ) : ℤ) - v = ((u : ℤ) - v) - 1 := by
            have hcast : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
            rw [hcast]; ring
          rw [hsite']
          apply S.site_ne_of_remaining_eq
            (t₁ := S.diamondTime hterm u v)
            (t₂ := S.diamondTime hterm (u - 1) v)
            (i := ((u : ℤ) - v) - 1)
          · exact le_of_lt (S.diamondTime_lt hterm (by omega) hv)
          · have h1 := (S.remaining_diamondTime_neighbours hterm
              hu hv).1
            have h2 := S.remaining_diamondTime hterm (u := u - 1)
              (v := v) (by omega) hv
            rw [hsite'] at h2
            omega
          · omega
          · exact hs₂
    · -- `b`-role.
      by_cases hu0 : u = 0
      · by_cases hv0 : v = 0
        · subst hu0; subst hv0
          have hx0 : x = 0 := by omega
          subst hx0
          exact absurd hlt (lt_irrefl _)
        · -- West exit: position `-v ≤ 0` forever after.
          exfalso
          subst hu0
          have hpos_after : S.pos (S.diamondTime hterm 0 v + 1) c
              = -((v : ℤ)) := by
            rw [hrole, S.pos_succ_b htT, hsite]
            simp
          have hrem0 : S.remaining (S.diamondTime hterm 0 v + 1)
              (-((v : ℤ))) = 0 := by
            have h := S.remaining_diamondTime_add_one hterm
              (u := 0) (v := v) (by omega) hv
            simp only [Nat.cast_zero, zero_sub, Nat.zero_min] at h
            exact h
          have hpos_eq : S.pos (S.diamondTime hterm x x) c
              = -((v : ℤ)) :=
            S.pos_eq_of_no_firing (by omega)
              (le_of_lt (S.diamondTime_lt hterm hx hx)) hpos_after
              (fun s hs₁ hs₂ => S.site_ne_of_remaining_eq_zero
                (by omega) hrem0 hs₁
                (lt_of_lt_of_le hs₂
                  (le_of_lt (S.diamondTime_lt hterm hx hx))))
          omega
      by_cases hv0 : v = 0
      · -- South exit with `x = 0`: `(u, 0)` is the crossing node.
        subst hv0
        have hx0 : x = 0 := by omega
        subst hx0
        exact ⟨u, by omega, hu, hlt, Or.inr (Or.inl hrole),
          fun hEq => by
            rw [hEq] at hrole
            exact (ne_of_lt h1) hrole⟩
      by_cases hvx : v = x
      · -- Crossing node `(u, x)` in `b`-role.
        rw [hvx] at hlt hrole h1 h2
        have hux : x < u := by
          by_contra hcon
          push Not at hcon
          have hle : S.diamondTime hterm x x
              ≤ S.diamondTime hterm u x :=
            S.diamondTime_le_of_le hterm hcon (le_refl x) hx hx
          omega
        exact ⟨u, hux, hu, hlt, Or.inr (Or.inl hrole),
          fun hEq => by
            rw [hEq] at hrole
            exact (ne_of_lt h1) hrole⟩
      · -- Successor `(u - 1, v - 1)`.
        apply succ_case (u - 1) (v - 1) (by omega) (by omega)
          (by omega) (by omega)
        · rw [hrole]
          exact S.involved_succ_b hterm (by omega) (by omega) hu hv
        · rw [hrole, S.pos_succ_b htT, hsite]
          have hcast₁ : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
          have hcast₂ : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
          rw [hcast₁, hcast₂]; ring
        · intro s hs₁ hs₂
          have hsite' : ((u - 1 : ℕ) : ℤ) - ((v - 1 : ℕ) : ℤ)
              = (u : ℤ) - v := by
            have hcast₁ : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
            have hcast₂ : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
            rw [hcast₁, hcast₂]; ring
          rw [hsite']
          apply S.site_ne_of_remaining_eq
            (t₁ := S.diamondTime hterm u v + 1)
            (t₂ := S.diamondTime hterm (u - 1) (v - 1))
            (i := (u : ℤ) - v)
          · exact le_of_lt (S.diamondTime_lt hterm (by omega) (by omega))
          · have h1 := S.remaining_diamondTime_add_one hterm hu hv
            have h2 := S.remaining_diamondTime hterm (u := u - 1)
              (v := v - 1) (by omega) (by omega)
            rw [hsite'] at h2
            omega
          · exact hs₁
          · exact hs₂
    · -- `c`-role.
      by_cases hv0 : v = 0
      · subst hv0
        have hx0 : x = 0 := by omega
        subst hx0
        have hu0 : 0 < u := by
          by_contra hcon
          push Not at hcon
          have : u = 0 := by omega
          subst this
          exact absurd hlt (lt_irrefl _)
        exact ⟨u, hu0, hu, hlt, Or.inr (Or.inr hrole),
          fun hEq => by
            rw [hEq] at hrole
            exact (ne_of_lt (h1.trans h2)) hrole⟩
      by_cases hvx : v = x
      · rw [hvx] at hlt hrole h1 h2
        have hux : x < u := by
          by_contra hcon
          push Not at hcon
          have hle : S.diamondTime hterm x x
              ≤ S.diamondTime hterm u x :=
            S.diamondTime_le_of_le hterm hcon (le_refl x) hx hx
          omega
        exact ⟨u, hux, hu, hlt, Or.inr (Or.inr hrole),
          fun hEq => by
            rw [hEq] at hrole
            exact (ne_of_lt (h1.trans h2)) hrole⟩
      · -- Successor `(u, v - 1)`.
        apply succ_case u (v - 1) hu (by omega) (by omega) (by omega)
        · rw [hrole]
          exact S.involved_succ_c hterm (by omega) hu hv
        · rw [hrole, S.pos_succ_c htT, hsite]
          have hcast : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
          rw [hcast]; ring
        · intro s hs₁ hs₂
          have hsite' : (u : ℤ) - ((v - 1 : ℕ) : ℤ)
              = ((u : ℤ) - v) + 1 := by
            have hcast : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
            rw [hcast]; ring
          rw [hsite']
          apply S.site_ne_of_remaining_eq
            (t₁ := S.diamondTime hterm u v)
            (t₂ := S.diamondTime hterm u (v - 1))
            (i := ((u : ℤ) - v) + 1)
          · exact le_of_lt (S.diamondTime_lt hterm hu (by omega))
          · have h1 := (S.remaining_diamondTime_neighbours hterm
              hu hv).2.2
            have h2 := S.remaining_diamondTime hterm (u := u)
              (v := v - 1) hu (by omega)
            rw [hsite'] at h2
            omega
          · omega
          · exact hs₂

/-- Westward propagation of `a`-outputs along row `x`: if `c ∈ S_P`
crosses row `x` at `(u', x)` in a `b`- or `c`-role, then the
`a`-output of every node `(t, x)`, `x < t ≤ u'`, is in `S_P`. -/
theorem groupIndex_a_diamondTime_lt_of_crossing
    (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {x u' P : ℕ} {c : Label k} (hx : x < k + 1) (hu' : u' < k + 1)
    (_hxu : x < u')
    (hInv : S.Involved (S.diamondTime hterm u' x) c)
    (hc : c ≠ S.a (S.diamondTime hterm u' x))
    (hcP : groupIndex c < P) :
    ∀ t : ℕ, x < t → t ≤ u' →
      groupIndex (S.a (S.diamondTime hterm t x)) < P := by
  have key : ∀ d t : ℕ, t + d = u' → x < t →
      groupIndex (S.a (S.diamondTime hterm t x)) < P := by
    intro d
    induction d with
    | zero =>
      intro t ht hxt
      simp only [Nat.add_zero] at ht
      rw [ht]
      obtain ⟨h1, h2, -⟩ := S.step (S.diamondTime hterm u' x)
        (S.diamondTime_lt hterm hu' hx)
      have hle : S.a (S.diamondTime hterm u' x) ≤ c := by
        rcases hInv with h | h | h
        · exact absurd h hc
        · rw [h]; exact le_of_lt h1
        · rw [h]; exact le_of_lt (h1.trans h2)
      exact lt_of_le_of_lt (groupIndex_mono' hle) hcP
    | succ d ih =>
      intro t ht hxt
      have ih' := ih (t + 1) (by omega) (by omega)
      have hInv' : S.Involved (S.diamondTime hterm t x)
          (S.a (S.diamondTime hterm (t + 1) x)) := by
        have h := S.involved_succ_a hterm (u := t + 1) (v := x)
          (by omega) (by omega) hx
        rwa [show t + 1 - 1 = t by omega] at h
      obtain ⟨h1, h2, -⟩ := S.step (S.diamondTime hterm t x)
        (S.diamondTime_lt hterm (by omega) hx)
      have hle : S.a (S.diamondTime hterm t x)
          ≤ S.a (S.diamondTime hterm (t + 1) x) := by
        rcases hInv' with h | h | h
        · rw [h]
        · rw [h]; exact le_of_lt h1
        · rw [h]; exact le_of_lt (h1.trans h2)
      exact lt_of_le_of_lt (groupIndex_mono' hle) ih'
  intro t hxt ht
  exact key (u' - t) t (by omega) hxt

/-! ## Inclusion at `σ = 0` and assembly -/

/-- **Corrected inclusion at `σ = 0`** (design-6 §2): just before
`τ(x, x)`, if no `S_P`-chip is at `0`, every `S_P`-chip at a positive
position has entry site `s(c) ≥ k + 1 - x = j`. -/
theorem entrySite_ge_of_pos_pos (hterm : ∀ i, count (S.pos S.T) i ≤ 2)
    {x P : ℕ} (hx : x < k + 1) {c : Label k}
    (he : ∀ z : Label k, groupIndex z < P →
      S.pos (S.diamondTime hterm x x) z ≠ 0)
    (hcP : groupIndex c < P)
    (hpos : 0 < S.pos (S.diamondTime hterm x x) c) :
    ((k + 1 - x : ℕ) : ℤ) ≤ S.entrySite c := by
  by_contra hlt
  push Not at hlt
  have hact : S.Activated c := S.activated_all hterm c
  obtain ⟨hdiam, hInv_entry, hsite_entry, hmin⟩ := S.entry_spec hact
  obtain ⟨u, v, hu, hv, hbound, htime, hsite⟩ :=
    S.entry_node_boundary hterm hact
  have hpos_entry : S.pos (S.entryTime c) c = S.entrySite c := by
    obtain ⟨-, -, ha, hb, hc, -⟩ := S.step _ hdiam.1
    rw [hsite_entry]
    rcases hInv_entry with h | h | h <;> nth_rewrite 2 [h] <;> assumption
  have hvx : x ≤ v := by
    rw [hsite] at hlt
    have hj : ((k + 1 - x : ℕ) : ℤ) = (k : ℤ) + 1 - x := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    omega
  rcases lt_or_ge (S.entryTime c) (S.diamondTime hterm x x) with hlt' | hge
  · -- Activated case: row crossing + westward propagation.
    obtain ⟨u', hxu', hu', hlt_u', hInv_u', hc_ne⟩ :=
      S.exists_crossing_node hterm hx hpos (u + v) u v rfl hu hv hvx
        (by rw [← htime]; exact hlt')
        (by rw [← htime]; exact hInv_entry)
    have haP : groupIndex (S.a (S.diamondTime hterm (x + 1) x)) < P :=
      S.groupIndex_a_diamondTime_lt_of_crossing hterm hx hu' hxu'
        hInv_u' hc_ne hcP (x + 1) (by omega) (by omega)
    have hInv_a : S.Involved (S.diamondTime hterm x x)
        (S.a (S.diamondTime hterm (x + 1) x)) := by
      have h := S.involved_succ_a hterm (u := x + 1) (v := x)
        (by omega) (by omega) hx
      rwa [show x + 1 - 1 = x by omega] at h
    obtain ⟨-, -, ha, hb, hc, -⟩ := S.step _
      (S.diamondTime_lt hterm hx hx)
    rw [S.diamondTime_site hterm hx hx] at ha hb hc
    simp only [sub_self] at ha hb hc
    have hpos_a : S.pos (S.diamondTime hterm x x)
        (S.a (S.diamondTime hterm (x + 1) x)) = 0 := by
      rcases hInv_a with h | h | h <;> rw [h] <;> assumption
    exact he _ haP hpos_a
  · -- Unactivated case: entry is strictly after `τ(x, x)`.
    have hne : S.entryTime c ≠ S.diamondTime hterm x x := by
      intro hEq
      have hsite0 : S.entrySite c = 0 := by
        rw [hsite_entry, hEq, S.diamondTime_site hterm hx hx]
        simp
      rw [hEq, hsite0] at hpos_entry
      omega
    have hgt : S.diamondTime hterm x x < S.entryTime c := by omega
    by_cases hs : S.entrySite c ≤ 0
    · -- Crossing edge `0 | 1` leftwards via a diamond firing at `1`.
      obtain ⟨t, ht₁, ht₂, hsite_t, hc_t, -⟩ :=
        S.exists_crossing_left (le_of_lt hgt) (le_of_lt hdiam.1) hpos
          (by rw [hpos_entry]; exact hs)
      have hdiam_t : S.IsDiamond t := by
        have hentryT : S.entryTime c < S.T := hdiam.1
        apply S.isDiamond_of_remaining_le (by omega) ht₁
        rw [hsite_t]
        simp only [zero_add]
        have hrem := (S.remaining_diamondTime_neighbours hterm
          (u := x) (v := x) hx hx).2.2
        simp only [sub_self, zero_add] at hrem
        rw [hrem]
        unfold diamondCap
        simp
        omega
      exact hmin t ht₂ ⟨hdiam_t, Or.inl hc_t⟩
    · -- Entry at a positive site `< j`: east boundary node dominating
      -- `(x, x)`, so it fired before `τ(x, x)`.
      push Not at hs
      have hu_eq : u = k := by
        rcases hbound with h | h
        · exact h
        · rw [hsite, h] at hs
          omega
      have hle : S.diamondTime hterm u v ≤ S.diamondTime hterm x x :=
        S.diamondTime_le_of_le hterm (by omega) hvx hu hv
      rw [← htime] at hle
      omega

/-- **`SigmaZeroHypothesis` holds for every terminal sequence**
(design-6 corrected inclusion + design-7 §1 tail bound, at `σ = 0`):
just before `τ(x, x)`, if no `S_P`-chip is at `0`, then
`R = #{S_P : pos > 0} ≤ P - (k + 1 - x)`. -/
theorem sigmaZeroHypothesis (hterm : ∀ i, count (S.pos S.T) i ≤ 2) :
    SigmaZeroHypothesis S hterm := by
  intro x P hx hP1 hPk he
  have hsub : Finset.univ.filter (fun c : Label k =>
        groupIndex c < P ∧ 0 < S.pos (S.diamondTime hterm x x) c)
      ⊆ Finset.univ.filter (fun c : Label k =>
          groupIndex c < P ∧ ((k + 1 - x : ℕ) : ℤ) ≤ S.entrySite c) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hc.1, S.entrySite_ge_of_pos_pos hterm hx he hc.1 hc.2⟩
  unfold rightCard
  exact le_trans (Finset.card_le_card hsub)
    (S.card_filter_groupIndex_lt_entrySite_ge_le hterm hPk (by omega))

/-- The final left bound `hleft`, unconditionally: a chip in a left
group `p ≤ k` ends at or left of `finalSite k p`. -/
theorem hleft_unconditional (hterm : ∀ i, count (S.pos S.T) i ≤ 2) :
    ∀ x : Label k, groupIndex x ≤ k →
      S.pos S.T x ≤ finalSite k (groupIndex x) :=
  S.hleft_of_sigmaZeroHypothesis hterm (S.sigmaZeroHypothesis hterm)

end MoveSeq

end ChipFiring
