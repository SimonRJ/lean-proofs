module

public import GreeneKleitman.Step
public import GreeneKleitman.Inequality
public import GreeneKleitman.Bridges

@[expose] public section

/-!
# OPAC-021/022: trajectory, sandwich equality, and conjugacy

This module (proof design §5.7–5.8) iterates `step D` from the initial
state `s0 D`, proves the counting invariant I6

`n + value * q ≤ Pq D s - costF`

along the trajectory, and derives the sandwich equality
`A' value + D' q.toNat = n + value * q.toNat` at every visited state
from I6, `Pq ≤ D'`, optimality `-costF = A' value`, and the §6
inequality `A' v + D' p ≤ n + v * p`.

The measure `(n - value) + q.toNat` decreases by `1` per step while
`value < n`, so the first time `T ≤ 2n + 1` with `value = n` exists;
at that time `q.toNat ≤ 1`.  The recorded moves
`(List.range T).map (fun t => moveOf D (s t))`, plus a virtual final
`D` move if `q.toNat = 1`, form a grid trajectory from `(0, n + 1)`
to `(n, 0)`.  Sandwich equalities at consecutive visited states show
that the `A'`-increments `lam i` are the heights of the `R` moves and
the `D'`-increments `mu k` are the `v`-coordinates of the `D` moves,
i.e. `lam = Grid.lamOf n ms` and `mu = Grid.muOf n ms`.  The grid
lemma then gives antitonicity and conjugacy, and telescoping gives
the two sums.  This is Lu's Theorem 2.1 (OPAC-022).
-/

namespace GreeneKleitman

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {D : GreeneData n}

/-! ## The counting invariant I6 -/

/-- I6 (proof design §5.6–5.7): `n + value * q ≤ Pq D s - costF`. -/
def I6 {D : GreeneData n} (s : State D) : Prop :=
  (n : ℤ) + (s.value : ℤ) * s.q ≤ (Pq D s : ℤ) - s.costF

/-- `Pq` depends only on the potentials. -/
theorem Pq_eq_of_pot_eq {s s' : State D} (h : s'.pot = s.pot) :
    Pq D s' = Pq D s := by
  simp [Pq, PqAt, State.α, State.β, State.q, State.σ, h]

/-- At the initial state every index is counted by `Pq`:
`α i = β i = -(i + 1) ∈ [-n, 0]`. -/
theorem Pq_s0 : Pq D (s0 D) = n := by
  unfold Pq PqAt
  rw [s0_q, Finset.filter_true_of_mem]
  · simp
  · intro i _
    have hi : (i : ℤ) + 1 ≤ n := by exact_mod_cast i.isLt
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [State.α, s0_pot, initialPot_top] <;> linarith

/-- I6 holds at the initial state: `Pq = n`, `costF = 0`, `value = 0`. -/
theorem I6_s0 : I6 (s0 D) := by
  unfold I6
  rw [Pq_s0, s0_costF, s0_value]
  simp

/-- One step preserves I6 at an invariant state.

Augment: `Pq` is unchanged (potentials fixed), `costF` drops by `q`
and `value` increases by `1`, so both sides increase by `q`.
Potential step: `Pq` drops by at most `value` (the drop lemma),
`costF` and `value` are unchanged and `q` decreases by `1`, so both
sides decrease by at most / exactly `value`. -/
theorem step_I6 {s : State D} (hInv : Inv s) (hI6 : I6 s) :
    I6 (step D s) := by
  by_cases hv : s.value = n
  · rw [step_eq_self_of_value_eq hv]
    exact hI6
  · have hvlt : s.value < n :=
      lt_of_le_of_ne (value_le_state s) hv
    by_cases hX : X s .snk
    · have hPq : Pq D (step D s) = Pq D s := by
        rw [step_of_X hv hX]
        obtain ⟨l, -, -, -, -, heq⟩ := augStep_spec hX
        rw [heq]
        exact Pq_eq_of_pot_eq rfl
      unfold I6 at hI6 ⊢
      rw [hPq, step_value_of_X hInv hvlt hX, step_q_of_X hvlt hX,
        step_costF_of_X hInv hvlt hX]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    · have hdrop : Pq D s ≤ Pq D (step D s) + s.value := by
        rw [step_of_not_X hv hX]
        exact Pq_le_potStep_add_value hInv.flowOK hInv.cs
          hInv.tightLinks hInv.diagonal hInv.potSrc hX
      unfold I6 at hI6 ⊢
      rw [step_value_of_not_X hvlt hX, step_q_of_not_X hvlt hX,
        step_costF_of_not_X hvlt hX]
      have hdropZ : (Pq D s : ℤ) ≤
          (Pq D (step D s) : ℤ) + (s.value : ℤ) := by
        exact_mod_cast hdrop
      linarith

/-- One step preserves `0 ≤ q` at an invariant state: an augment
keeps `q`, and a potential step is only taken when `q ≥ 1`. -/
theorem step_q_nonneg {s : State D} (hInv : Inv s) (hq : 0 ≤ s.q) :
    0 ≤ (step D s).q := by
  by_cases hv : s.value = n
  · rw [step_eq_self_of_value_eq hv]
    exact hq
  · have hvlt : s.value < n :=
      lt_of_le_of_ne (value_le_state s) hv
    by_cases hX : X s .snk
    · rw [step_q_of_X hvlt hX]
      exact hq
    · rw [step_q_of_not_X hvlt hX]
      have := q_pos_of_not_X hInv hvlt hX
      linarith

/-! ## Facts along the trajectory -/

/-- The trajectory `s t = (step D)^[t] (s0 D)`. -/
noncomputable def traj (D : GreeneData n) (t : ℕ) : State D :=
  (step D)^[t] (s0 D)

theorem traj_zero : traj D 0 = s0 D := rfl

theorem traj_succ (t : ℕ) : traj D (t + 1) = step D (traj D t) :=
  Function.iterate_succ_apply' (step D) t (s0 D)

/-- Along the trajectory: `Inv`, `0 ≤ q`, I6, and either the value
has reached `n` or the measure has decreased by exactly `t`. -/
theorem traj_facts (t : ℕ) :
    Inv (traj D t) ∧ 0 ≤ (traj D t).q ∧ I6 (traj D t) ∧
      ((traj D t).value = n ∨ measure (traj D t) + t = 2 * n + 1) := by
  induction t with
  | zero =>
    refine ⟨inv_s0, ?_, I6_s0, ?_⟩
    · rw [traj_zero, s0_q]
      positivity
    · right
      rw [traj_zero, measure_s0]
  | succ t ih =>
    obtain ⟨hInv, hq, hI6, hmeas⟩ := ih
    rw [traj_succ]
    refine ⟨step_inv hInv, step_q_nonneg hInv hq, step_I6 hInv hI6, ?_⟩
    by_cases hv : (traj D t).value = n
    · left
      rw [step_eq_self_of_value_eq hv]
      exact hv
    · have hvlt : (traj D t).value < n :=
        lt_of_le_of_ne (value_le_state _) hv
      right
      have hstep := step_measure hInv hvlt
      rcases hmeas with h | h
      · exact absurd h hv
      · omega

theorem traj_inv (t : ℕ) : Inv (traj D t) := (traj_facts t).1

theorem traj_q_nonneg (t : ℕ) : 0 ≤ (traj D t).q := (traj_facts t).2.1

theorem traj_I6 (t : ℕ) : I6 (traj D t) := (traj_facts t).2.2.1

/-- The trajectory reaches value `n` by time `2n + 1`. -/
theorem exists_traj_value_eq :
    ∃ T, (traj D T).value = n ∧ T ≤ 2 * n + 1 := by
  refine ⟨2 * n + 1, ?_, le_rfl⟩
  rcases (traj_facts (2 * n + 1)).2.2.2 with h | h
  · exact h
  · have hmeas : measure (traj D (2 * n + 1)) = 0 := by omega
    exact value_eq_of_measure_eq_zero hmeas

/-! ## The sandwich equality at visited states -/

/-- At an invariant state with `0 ≤ q`, `-costF = A' value`:
optimality (§5.3) while `value < n`, and at `value = n` both sides
are `n` since `value + #{≺-links} ≤ n` forces `costF = -n`. -/
theorem A'_value_eq_neg_costF {s : State D} (hInv : Inv s)
    (hq : 0 ≤ s.q) : (D.A' s.value : ℤ) = -s.costF := by
  by_cases hv : s.value < n
  · have h1 : D.A' s.value = (-s.costF).toNat := by
      rw [A'_eq_A'flow]
      exact A'flow_value_eq_neg_costF_toNat hInv.flowOK hInv.cs
        hInv.potSrc hq
    rw [h1]
    exact neg_costF_toNat_cast_of_flowOK hInv.flowOK
  · have hvn : s.value = n :=
      le_antisymm (value_le_state s) (Nat.le_of_not_lt hv)
    have hcost : s.costF = -(n : ℤ) := by
      have h1 := hInv.flowOK.costF_eq
      have h2 := hInv.flowOK.value_add_ltLinkCount_le
      have h3 : value s.f = n := hvn
      rw [h3] at h1 h2
      have hlt : ltLinkCount D s.f = 0 := by omega
      rw [hlt] at h1
      simp only [Nat.cast_zero, add_zero] at h1
      exact h1
    rw [hvn, D.A'_eq_n, hcost]
    simp

/-- **Sandwich equality** (§5.7): at an invariant state with `0 ≤ q`
satisfying I6, `A' value + D' q.toNat = n + value * q.toNat`.
The lower bound is I6 with `Pq ≤ D' q.toNat` and `-costF = A' value`;
the upper bound is the §6 inequality. -/
theorem sandwich {s : State D} (hInv : Inv s) (hq : 0 ≤ s.q)
    (hI6 : I6 s) :
    D.A' s.value + D.D' s.q.toNat = n + s.value * s.q.toNat := by
  have hle := D.A'_add_D'_le s.value s.q.toNat
  have hPq : Pq D s ≤ D.D' s.q.toNat :=
    Pq_le_D' hInv.flowOK hInv.cs hInv.tightLinks hInv.diagonal
      hInv.potSrc hq
  have hA := A'_value_eq_neg_costF hInv hq
  have hqcast : (s.q.toNat : ℤ) = s.q := Int.toNat_of_nonneg hq
  unfold I6 at hI6
  have hge : (n : ℤ) + (s.value : ℤ) * s.q ≤
      (D.A' s.value : ℤ) + (D.D' s.q.toNat : ℤ) := by
    have hPqZ : (Pq D s : ℤ) ≤ (D.D' s.q.toNat : ℤ) := by
      exact_mod_cast hPq
    linarith
  have hleZ : (D.A' s.value : ℤ) + (D.D' s.q.toNat : ℤ) ≤
      (n : ℤ) + (s.value : ℤ) * s.q := by
    have h := hle
    have hcast : ((D.A' s.value + D.D' s.q.toNat : ℕ) : ℤ) ≤
        ((n + s.value * s.q.toNat : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hcast
    rw [hqcast] at hcast
    exact hcast
  have heqZ : (D.A' s.value : ℤ) + (D.D' s.q.toNat : ℤ) =
      (n : ℤ) + (s.value : ℤ) * s.q := le_antisymm hleZ hge
  have heq : ((D.A' s.value + D.D' s.q.toNat : ℕ) : ℤ) =
      ((n + s.value * s.q.toNat : ℕ) : ℤ) := by
    push_cast
    rw [hqcast]
    exact heqZ
  exact_mod_cast heq

/-- The sandwich equality at every visited state. -/
theorem traj_sandwich (t : ℕ) :
    D.A' (traj D t).value + D.D' (traj D t).q.toNat =
      n + (traj D t).value * (traj D t).q.toNat :=
  sandwich (traj_inv t) (traj_q_nonneg t) (traj_I6 t)

/-! ## Grid bookkeeping -/

/-- Following an appended move list composes the end states. -/
theorem Grid.endState_append (l₁ l₂ : List Grid.Move) (v q : ℕ) :
    Grid.endState (l₁ ++ l₂) v q =
      Grid.endState l₂ (Grid.endState l₁ v q).1
        (Grid.endState l₁ v q).2 := by
  induction l₁ generalizing v q with
  | nil => rfl
  | cons m l₁ ih =>
    cases m with
    | R => exact ih (v + 1) q
    | D => exact ih v (q - 1)

/-- Telescoping sum of increments of a monotone function. -/
theorem sum_range_increments {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    ∑ i ∈ Finset.range m, (f (i + 1) - f i) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : f 0 ≤ f m := hf (Nat.zero_le m)
    have h2 : f m ≤ f (m + 1) := hf (Nat.le_succ m)
    omega

/-! ## The main conjugacy theorem -/

/-- **OPAC-022** (Lu, Theorem 2.1, reindexed form): for
`D : GreeneData n`, the parts `lam i = A' (i+1) - A' i` and
`mu i = D' (i+1) - D' i` are antitone, sum to `n`, vanish from
index `n` on, and are conjugate:
`mu q = #{i < n | q < lam i}`. -/
theorem opac022 (D : GreeneData n) :
    Antitone D.lam ∧ Antitone D.mu ∧
      (∑ i ∈ Finset.range n, D.lam i = n) ∧
      (∑ i ∈ Finset.range n, D.mu i = n) ∧
      (∀ i ≥ n, D.lam i = 0 ∧ D.mu i = 0) ∧
      (∀ q, D.mu q =
        ((Finset.range n).filter fun i => q < D.lam i).card) := by
  -- The first time `T` the trajectory reaches value `n`.
  obtain ⟨T₀, hT₀, -⟩ := exists_traj_value_eq (D := D)
  set hex : ∃ T, (traj D T).value = n := ⟨T₀, hT₀⟩ with hexdef
  set T := Nat.find hex with hTdef
  have hTval : (traj D T).value = n := Nat.find_spec hex
  have hTmin : ∀ t < T, (traj D t).value ≠ n :=
    fun t ht => Nat.find_min hex ht
  -- At the final state `q.toNat ≤ 1`: from the sandwich equality
  -- `n + D' q.toNat = n + n * q.toNat` and `D' q.toNat ≤ n`
  -- (for `n = 0` use `q ≤ n + 1` instead).
  have hqTle : (traj D T).q.toNat ≤ 1 := by
    by_cases hn : n = 0
    · have h1 : (traj D T).q ≤ (n : ℤ) + 1 :=
        q_le_of_inv (traj_inv (D := D) T)
      have h2 : 0 ≤ (traj D T).q := traj_q_nonneg (D := D) T
      omega
    · have hsand := traj_sandwich (D := D) T
      rw [hTval, D.A'_eq_n] at hsand
      have hDle := D.D'_le (traj D T).q.toNat
      by_contra hcon
      push Not at hcon
      have hmul : n * 2 ≤ n * (traj D T).q.toNat :=
        Nat.mul_le_mul_left n hcon
      omega
  -- The recorded moves, plus a virtual final `D` if `q.toNat = 1`.
  set mv : ℕ → Grid.Move := fun t => moveOf D (traj D t) with hmvdef
  set ms : List Grid.Move := ((List.range T).map mv) ++
    (if (traj D T).q.toNat = 1 then [Grid.Move.D] else []) with hmsdef
  -- Prefixes of the move list track `(value, q.toNat)`.
  have hprefix : ∀ t ≤ T,
      Grid.endState ((List.range t).map mv) 0 (n + 1) =
        ((traj D t).value, (traj D t).q.toNat) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine Prod.ext ?_ ?_
      · simp [traj_zero, s0_value]
      · simp only [List.range_zero, List.map_nil, Grid.endState_nil]
        rw [traj_zero, s0_q,
          show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
    | succ t ih =>
      intro htT
      have ht : t < T := htT
      have hvt : (traj D t).value < n :=
        lt_of_le_of_ne (value_le_state _) (hTmin t ht)
      rw [List.range_succ, List.map_append, Grid.endState_append,
        ih (le_of_lt ht), traj_succ]
      simp only [List.map_singleton]
      by_cases hX : X (traj D t) .snk
      · have hmvR : mv t = Grid.Move.R := moveOf_of_X hX
        rw [hmvR, step_value_of_X (traj_inv t) hvt hX,
          step_q_of_X hvt hX]
        rfl
      · have hmvD : mv t = Grid.Move.D := moveOf_of_not_X hX
        have hq1 : 1 ≤ (traj D t).q :=
          q_pos_of_not_X (traj_inv t) hvt hX
        have htoNat : ((traj D t).q - 1).toNat =
            (traj D t).q.toNat - 1 := by omega
        rw [hmvD, step_value_of_not_X hvt hX, step_q_of_not_X hvt hX,
          htoNat]
        rfl
  -- The full move list is a grid trajectory `(0, n + 1) → (n, 0)`.
  have hend : Grid.endState ms 0 (n + 1) = (n, 0) := by
    rw [hmsdef, Grid.endState_append, hprefix T le_rfl, hTval]
    by_cases hq1 : (traj D T).q.toNat = 1
    · simp only [hq1, ite_true]
      rfl
    · have hq0 : (traj D T).q.toNat = 0 := by omega
      simp only [hq1, ite_false]
      rw [hq0]
      rfl
  have hmslen : ms.length ≤ T + 1 := by
    rw [hmsdef]
    by_cases hq1 : (traj D T).q.toNat = 1 <;> simp [hq1]
  -- Every short prefix of `ms` is the list of the first `t` moves.
  have hpre : ∀ pre : List Grid.Move, pre <+: ms → pre.length ≤ T →
      ∃ t ≤ T, pre = (List.range t).map mv := by
    intro pre hpre hlen
    refine ⟨pre.length, hlen, ?_⟩
    have htake : pre = ms.take pre.length :=
      List.prefix_iff_eq_take.mp hpre
    calc pre = ms.take pre.length := htake
      _ = ((List.range T).map mv).take pre.length := by
          rw [hmsdef,
            List.take_append_of_le_length (by simpa using hlen)]
      _ = (List.range pre.length).map mv := by
          rw [← List.map_take, List.take_range, min_eq_left hlen]
  -- The move at position `t < T` in `ms` is `mv t`.
  have hmove : ∀ t < T, ms[t]? = some (mv t) := by
    intro t ht
    rw [hmsdef, List.getElem?_append_left (by simpa using ht),
      List.getElem?_map, List.getElem?_range ht]
    rfl
  have hdecomp_move : ∀ {pre post : List Grid.Move} {m : Grid.Move},
      ms = pre ++ m :: post → pre.length < T → mv pre.length = m := by
    intro pre post m hms' hlt
    have h1 := hmove pre.length hlt
    rw [hms', List.getElem?_append] at h1
    simp only [lt_self_iff_false, ite_false, Nat.sub_self,
      List.getElem?_cons_zero] at h1
    exact (Option.some.inj h1).symm
  -- `lam i` is the height of the `(i+1)`-st `R` move.
  have hlam : ∀ i, D.lam i = Grid.lamOf n ms i := by
    intro i
    by_cases hi : i < n
    · obtain ⟨pre, post, hms', hcount, hlamOf⟩ :=
        Grid.exists_R_decomp_of_endState hend hi
      have hprelen : pre.length ≤ T := by
        have hlen := congrArg List.length hms'
        simp only [List.length_append, List.length_cons] at hlen
        omega
      obtain ⟨t, htT, hpre_eq⟩ :=
        hpre pre ⟨Grid.Move.R :: post, hms'.symm⟩ hprelen
      have htlen : pre.length = t := by
        rw [hpre_eq]
        simp
      have hendpre : Grid.endState pre 0 (n + 1) =
          ((traj D t).value, (traj D t).q.toNat) := by
        rw [hpre_eq]
        exact hprefix t htT
      have hval : (traj D t).value = i := by
        have h1 := congrArg Prod.fst hendpre
        rw [Grid.endState_fst, hcount] at h1
        simpa using h1.symm
      have hlamOf' : Grid.lamOf n ms i = (traj D t).q.toNat := by
        rw [hlamOf, hendpre]
      have htT' : t < T := by
        by_contra hcon
        have htEq : t = T :=
          le_antisymm htT (Nat.le_of_not_lt hcon)
        subst htEq
        rw [hTval] at hval
        omega
      have hmvR : mv t = Grid.Move.R := by
        have h := hdecomp_move hms' (by rw [htlen]; exact htT')
        rwa [htlen] at h
      have hX : X (traj D t) .snk := by
        by_contra hX
        have hmvD : mv t = Grid.Move.D := moveOf_of_not_X hX
        rw [hmvR] at hmvD
        exact Grid.Move.noConfusion hmvD
      have hvt : (traj D t).value < n := by
        rw [hval]
        exact hi
      have hsand1 := traj_sandwich (D := D) t
      have hsand2 := traj_sandwich (D := D) (t + 1)
      rw [hval] at hsand1
      rw [traj_succ, step_value_of_X (traj_inv t) hvt hX,
        step_q_of_X hvt hX, hval] at hsand2
      have hmul : (i + 1) * (traj D t).q.toNat =
          i * (traj D t).q.toNat + (traj D t).q.toNat := by ring
      rw [hmul] at hsand2
      show D.A' (i + 1) - D.A' i = Grid.lamOf n ms i
      rw [hlamOf']
      omega
    · rw [D.lam_eq_zero_of_le (Nat.le_of_not_lt hi),
        Grid.lamOf_eq_zero_of_le hend (Nat.le_of_not_lt hi)]
  -- `mu k` is the `v`-coordinate of the `D` move from height `k + 1`.
  have hmu : ∀ k, D.mu k = Grid.muOf n ms k := by
    intro k
    by_cases hk : k ≤ n
    · obtain ⟨pre, post, hms', hendpre0, -⟩ :=
        Grid.exists_D_decomp_of_endState hend hk
      have hprelen : pre.length ≤ T := by
        have hlen := congrArg List.length hms'
        simp only [List.length_append, List.length_cons] at hlen
        omega
      obtain ⟨t, htT, hpre_eq⟩ :=
        hpre pre ⟨Grid.Move.D :: post, hms'.symm⟩ hprelen
      have htlen : pre.length = t := by
        rw [hpre_eq]
        simp
      have hendpre : Grid.endState pre 0 (n + 1) =
          ((traj D t).value, (traj D t).q.toNat) := by
        rw [hpre_eq]
        exact hprefix t htT
      have hpair := hendpre.symm.trans hendpre0
      have hval : (traj D t).value = Grid.muOf n ms k :=
        congrArg Prod.fst hpair
      have hq : (traj D t).q.toNat = k + 1 :=
        congrArg Prod.snd hpair
      show D.D' (k + 1) - D.D' k = Grid.muOf n ms k
      by_cases htT' : t < T
      · have hmvD : mv t = Grid.Move.D := by
          have h := hdecomp_move hms' (by rw [htlen]; exact htT')
          rwa [htlen] at h
        have hnotX : ¬ X (traj D t) .snk := by
          intro hX
          have hmvR : mv t = Grid.Move.R := moveOf_of_X hX
          rw [hmvD] at hmvR
          exact Grid.Move.noConfusion hmvR
        have hvt : (traj D t).value < n :=
          lt_of_le_of_ne (value_le_state _) (hTmin t htT')
        have hsand1 := traj_sandwich (D := D) t
        have hsand2 := traj_sandwich (D := D) (t + 1)
        rw [hq] at hsand1
        have hq' : ((traj D t).q - 1).toNat = k := by
          have hqnn : 0 ≤ (traj D t).q := traj_q_nonneg (D := D) t
          omega
        rw [traj_succ, step_value_of_not_X hvt hnotX,
          step_q_of_not_X hvt hnotX, hq'] at hsand2
        have hmul : (traj D t).value * (k + 1) =
            (traj D t).value * k + (traj D t).value := by ring
        rw [hmul] at hsand1
        omega
      · -- The `D` move is the virtual final move: `t = T`, `k = 0`,
        -- and the final sandwich equality gives `D' 1 = n`.
        have htEq : t = T :=
          le_antisymm htT (Nat.le_of_not_lt htT')
        subst htEq
        rw [hTval] at hval
        rw [← hval]
        have hk0 : k = 0 := by omega
        subst hk0
        have hsand := traj_sandwich (D := D) T
        rw [hTval, D.A'_eq_n, hq] at hsand
        simp only [zero_add, D.D'_zero, Nat.sub_zero, Nat.mul_one]
          at hsand ⊢
        omega
    · rw [D.mu_eq_zero_of_le (by omega),
        Grid.muOf_eq_zero_of_le (by omega)]
  -- Assemble from the grid lemma and telescoping.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [hlam b, hlam a]
    exact Grid.lamOf_antitone n ms hab
  · intro a b hab
    rw [hmu b, hmu a]
    exact Grid.muOf_antitone n ms hab
  · have hsum : ∑ i ∈ Finset.range n, D.lam i = D.A' n - D.A' 0 :=
      sum_range_increments D.A'_mono n
    rw [hsum, D.A'_eq_n, D.A'_zero, Nat.sub_zero]
  · have hsum : ∑ i ∈ Finset.range n, D.mu i = D.D' n - D.D' 0 :=
      sum_range_increments D.D'_mono n
    rw [hsum, D.D'_eq_n, D.D'_zero, Nat.sub_zero]
  · intro i hi
    exact ⟨D.lam_eq_zero_of_le hi, D.mu_eq_zero_of_le hi⟩
  · intro q
    rw [hmu q, Grid.muOf_eq_card_filter hend q]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [hlam i]

end GreeneKleitman
