import Std

/-!
# Integer estimates for the many-block construction

Here M is the manuscript's integer parameter, N denotes the initial block
size N₀, and v = p/q.  We work entirely with natural numbers, clearing
denominators and squaring the two nonnegative square-root thresholds.
The hypotheses on N are finite inequalities, not an assertion about the
asymptotics of the logarithmic formula for N₀.
-/

namespace OPAC038.Blocks

/-- The next multiplicity is the ceiling of pR/q. -/
def step (p q R : Nat) : Nat := (p * R + q - 1) / q

/-- Total multiplicity through block k, excluding the final singleton. -/
def total (p q N : Nat) : Nat → Nat
  | 0 => N
  | k + 1 => total p q N k + step p q (total p q N k)

/-- Sum of the squared later multiplicities through block k. -/
def squares (p q N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => squares p q N k + step p q (total p q N k) * step p q (total p q N k)

theorem ceiling_bounds (p q R : Nat) (hq : 0 < q) :
    p * R ≤ q * step p q R ∧ q * step p q R < p * R + q := by
  have h₁ := Nat.mod_lt (p * R + q - 1) hq
  have h₂ := Nat.mod_add_div (p * R + q - 1) q
  unfold step
  omega

theorem step_bounds (p q R : Nat) (hq : 0 < q) (hR : q ≤ p * R) :
    1 ≤ step p q R ∧ p * R ≤ q * step p q R ∧ q * step p q R ≤ 2 * (p * R) := by
  obtain ⟨hl, hu⟩ := ceiling_bounds p q R hq
  have hp : 1 ≤ step p q R := by
    by_cases h : step p q R = 0
    · rw [h, Nat.mul_zero] at hl
      omega
    · omega
  exact ⟨hp, hl, by omega⟩

theorem small_step (p q R : Nat) (hq : 0 < q) (hv : 1000 * p ≤ q)
    (hR : q ≤ p * R) : 500 * step p q R ≤ R := by
  have h := (step_bounds p q R hq hR).2.2
  have hp : 0 < p := by
    by_cases e : p = 0
    · rw [e, Nat.zero_mul] at hR
      omega
    · omega
  have hs := Nat.mul_le_mul_right (step p q R) hv
  rw [Nat.mul_assoc] at hs
  have hs' : 500 * (p * step p q R) ≤ p * R := by omega
  rw [← Nat.mul_assoc, Nat.mul_comm 500 p, Nat.mul_assoc] at hs'
  exact Nat.le_of_mul_le_mul_left hs' hp

theorem total_mono (p q N : Nat) {i j : Nat} (hij : i ≤ j) :
    total p q N i ≤ total p q N j := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    rw [h]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · rw [h]
      exact Nat.le_refl _
    · have hi := ih (by omega)
      rw [total]
      exact Nat.le_trans hi (Nat.le_add_right _ _)

theorem base_bound (p q N k : Nat) (hN : q ≤ p * N) :
    q ≤ p * total p q N k := by
  have h : N ≤ total p q N k := total_mono p q N (Nat.zero_le k)
  exact Nat.le_trans hN (Nat.mul_le_mul_left _ h)

theorem linear_growth (p q N k : Nat) (hq : 0 < q) (hN : q ≤ p * N) :
    N + k ≤ total p q N k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have hs := (step_bounds p q _ hq (base_bound p q N k hN)).1
    rw [total]
    omega

/-- The exact geometric lower bound N(1+v)^k ≤ total k. -/
theorem geometric_growth (p q N k : Nat) (hq : 0 < q) :
    (q + p)^k * N ≤ q^k * total p q N k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    let R := total p q N k
    have h : (q + p) * R ≤ q * (R + step p q R) := by
      rw [Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add_left (ceiling_bounds p q R hq).1 _
    rw [total, Nat.pow_succ, Nat.pow_succ]
    calc
      (q + p)^k * (q + p) * N = (q + p) * ((q + p)^k * N) := by ac_rfl
      _ ≤ (q + p) * (q^k * R) := Nat.mul_le_mul_left _ ih
      _ = q^k * ((q + p) * R) := by ac_rfl
      _ ≤ q^k * (q * (R + step p q R)) := Nat.mul_le_mul_left _ h
      _ = q^k * q * (R + step p q R) := (Nat.mul_assoc _ _ _).symm

/-- The first time the total is at least (4/5)√M. -/
def FirstCrossing (M p q N L : Nat) : Prop :=
  16 * M ≤ 25 * (total p q N L * total p q N L) ∧
  ∀ j, j < L → 25 * (total p q N j * total p q N j) < 16 * M

theorem first_by (M p q N k : Nat)
    (h : 16 * M ≤ 25 * (total p q N k * total p q N k)) :
    ∃ L, L ≤ k ∧ FirstCrossing M p q N L := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl _, h, by intro j hj; omega⟩
  | succ k ih =>
    by_cases hk : 16 * M ≤ 25 * (total p q N k * total p q N k)
    · obtain ⟨L, hL, hf⟩ := ih hk
      exact ⟨L, by omega, hf⟩
    · refine ⟨k + 1, Nat.le_refl _, h, ?_⟩
      intro j hj
      have hm := total_mono p q N (show j ≤ k from by omega)
      have hs := Nat.mul_le_mul hm hm
      omega

theorem crossing_exists (M p q N : Nat) (hq : 0 < q) (hN : q ≤ p * N) :
    ∃ L, L ≤ 16 * M ∧ FirstCrossing M p q N L := by
  apply first_by
  have hk := linear_growth p q N (16 * M) hq hN
  have hr : 1 ≤ total p q N (16 * M) := by
    by_cases he : N = 0
    · rw [he, Nat.mul_zero] at hN
      omega
    · omega
  have hs := Nat.mul_le_mul_right (total p q N (16 * M)) hr
  rw [Nat.one_mul] at hs
  omega

theorem crossing_unique {M p q N L K : Nat}
    (hL : FirstCrossing M p q N L) (hK : FirstCrossing M p q N K) : L = K := by
  rcases Nat.lt_trichotomy L K with h | h | h
  · exact False.elim (Nat.not_lt_of_le hL.1 (hK.2 _ h))
  · exact h
  · exact False.elim (Nat.not_lt_of_le hK.1 (hL.2 _ h))

/-- Any geometric time reaching the target is a certified upper bound on L. -/
theorem crossing_by_growth {M p q N L : Nat} (hq : 0 < q)
    (hL : FirstCrossing M p q N L) (k : Nat)
    (hk : (q^k * q^k) * (16 * M) ≤
      25 * (((q + p)^k * N) * ((q + p)^k * N))) : L ≤ k := by
  have hg := geometric_growth p q N k hq
  have h := Nat.le_trans hk (Nat.mul_le_mul_left 25 (Nat.mul_le_mul hg hg))
  have h' : (q^k * q^k) * (16 * M) ≤
      (q^k * q^k) * (25 * (total p q N k * total p q N k)) := by
    calc
      _ ≤ 25 * (q^k * total p q N k * (q^k * total p q N k)) := h
      _ = _ := by ac_rfl
  have hpow := Nat.pow_pos hq (n := k)
  have hit := Nat.le_of_mul_le_mul_left h' (Nat.mul_pos hpow hpow)
  by_cases hkl : k < L
  · exact False.elim (Nat.not_lt_of_le hit (hL.2 _ hkl))
  · omega

/-- The stopping total is in [0.80√M, 0.802√M), with both ends squared. -/
theorem stopping_bounds {M p q N L : Nat} (hq : 0 < q)
    (hv : 1000 * p ≤ q) (hN : q ≤ p * N) (hstart : 25 * (N * N) < 16 * M)
    (hL : FirstCrossing M p q N L) :
    16 * M ≤ 25 * (total p q N L * total p q N L) ∧
    250000 * (total p q N L * total p q N L) < 160801 * M := by
  refine ⟨hL.1, ?_⟩
  cases L with
  | zero =>
    have h := hL.1
    simp only [total] at h
    omega
  | succ k =>
    have hbefore := hL.2 k (Nat.lt_succ_self _)
    have hs := small_step p q _ hq hv (base_bound p q N k hN)
    have he : 500 * total p q N (k + 1) ≤ 501 * total p q N k := by
      rw [total]
      omega
    have hsq := Nat.mul_le_mul he he
    rw [Nat.mul_mul_mul_comm 500, Nat.mul_mul_mul_comm 501] at hsq
    omega

/-- A telescoping bound, sharper than Σ Nᵢ² = O(vM). -/
theorem squares_bound (p q N k : Nat) (hq : 0 < q) (hN : q ≤ p * N) :
    q * squares p q N k + p * (N * N) ≤ p * (total p q N k * total p q N k) := by
  induction k with
  | zero => simp [squares, total]
  | succ k ih =>
    let R := total p q N k
    let a := step p q R
    have hs : q * a ≤ 2 * (p * R) :=
      (step_bounds p q R hq (base_bound p q N k hN)).2.2
    have hu := Nat.mul_le_mul_right a hs
    rw [Nat.mul_assoc, Nat.mul_assoc 2, Nat.mul_assoc p] at hu
    rw [squares, total]
    change q * (squares p q N k + a * a) + p * (N * N) ≤ p * ((R + a) * (R + a))
    change q * squares p q N k + p * (N * N) ≤ p * (R * R) at ih
    rw [Nat.mul_add q, Nat.add_mul R a, Nat.mul_add R, Nat.mul_add a, Nat.mul_comm a R,
      Nat.mul_add p, Nat.mul_add p, Nat.mul_add p]
    omega

/-- The integer gap before the analytic perturbation. -/
theorem sign_margin {M r m : Nat} (hM : 0 < M) (hr : 16 * M ≤ 25 * (r * r))
    (hm : 5 * m ≤ 3 * M) : M + 25 * m ≤ 25 * (r * r) ∧ m < r * r := by
  omega

/-- Round x/y to the nearest integer with ties to even, for y > 0. -/
def roundEven (x y : Nat) : Nat :=
  if 2 * (x % y) < y ∨ (2 * (x % y) = y ∧ (x / y) % 2 = 0)
  then x / y else x / y + 1

theorem roundEven_error (x y : Nat) (hy : 0 < y) :
    2 * x ≤ 2 * (y * roundEven x y) + y ∧
    2 * (y * roundEven x y) ≤ 2 * x + y := by
  have h := Nat.mod_add_div x y
  have h' := Nat.mod_lt x hy
  unfold roundEven
  split
  · omega
  · rw [Nat.mul_succ]
    omega

theorem roundEven_tie (x y : Nat) (ht : 2 * (x % y) = y) :
    roundEven x y % 2 = 0 := by
  unfold roundEven
  split <;> omega

/-- W is the sum of multiplicity times height over later blocks only. -/
def topHeight (M N W : Nat) : Nat := roundEven (M * M - (1 + W)) N

def degree (M N W : Nat) : Nat := 1 + W + N * topHeight M N W

/-- Twice the degree lies within N₀ of twice M². -/
theorem degree_error (M N W : Nat) (hN : 0 < N) (hW : 1 + W ≤ M * M) :
    2 * (M * M) ≤ 2 * degree M N W + N ∧
    2 * degree M N W ≤ 2 * (M * M) + N := by
  have h := roundEven_error (M * M - (1 + W)) N hN
  unfold degree topHeight
  omega

/-- Sufficient finite weight condition for a strict first height drop. -/
theorem top_taller (M N W H : Nat) (hN : 0 < N)
    (hW : 1 + W + N * H + N ≤ M * M) : H < topHeight M N W := by
  have h := (degree_error M N W hN (by omega)).1
  unfold degree at h
  by_cases hle : topHeight M N W ≤ H
  · have hmul := Nat.mul_le_mul_left N hle
    omega
  · omega

/-- A finite lower bound which forces unbounded degrees when M grows. -/
theorem degree_ge (M N W : Nat) (hM : 2 ≤ M) (hN : 0 < N)
    (hstart : 25 * (N * N) < 16 * M) (hW : 1 + W ≤ M * M) :
    M ≤ degree M N W := by
  have hn := Nat.mul_le_mul_right N (show 1 ≤ N from hN)
  rw [Nat.one_mul] at hn
  have h := (degree_error M N W hN hW).1
  have hm := Nat.mul_le_mul_right M hM
  omega

/-! ## From the list of heights to the resulting partition

The input h is used only on indices 1 through L. The height at 0 is computed
here. The hypotheses on the later heights separate the integer calculation
from the estimates involving logarithms and the separated real radii.
-/

def laterWeight (p q N : Nat) (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => laterWeight p q N h k + step p q (total p q N k) * h (k + 1)

def rows (p q N : Nat) (H : Nat → Nat) : Nat → List Nat
  | 0 => List.replicate N (H 0)
  | k + 1 => rows p q N H k ++
      List.replicate (step p q (total p q N k)) (H (k + 1))

def heights (M p q N : Nat) (h : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => topHeight M N (laterWeight p q N h L)
  | k + 1 => h (k + 1)

def shape (M p q N : Nat) (h : Nat → Nat) (L : Nat) : List Nat :=
  rows p q N (heights M p q N h L) L ++ [1]

theorem rows_length (p q N : Nat) (H : Nat → Nat) (k : Nat) :
    (rows p q N H k).length = total p q N k := by
  induction k with
  | zero => simp [rows, total]
  | succ k ih =>
    rw [rows, List.length_append, ih, List.length_replicate, total]

theorem shape_length (M p q N : Nat) (h : Nat → Nat) (L : Nat) :
    (shape M p q N h L).length = total p q N L + 1 := by
  simp [shape, rows_length]

private theorem sum_append (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem sum_replicate (a n : Nat) :
    (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem rows_sum (M p q N : Nat) (h : Nat → Nat) (L k : Nat) :
    (rows p q N (heights M p q N h L) k).sum =
    N * topHeight M N (laterWeight p q N h L) + laterWeight p q N h k := by
  induction k with
  | zero => simp [rows, heights, sum_replicate, laterWeight]
  | succ k ih =>
    rw [rows, sum_append, ih, sum_replicate, heights, laterWeight, Nat.add_assoc]

theorem shape_sum (M p q N : Nat) (h : Nat → Nat) (L : Nat) :
    (shape M p q N h L).sum = degree M N (laterWeight p q N h L) := by
  rw [shape, sum_append, rows_sum, List.sum_cons, List.sum_nil, degree]
  omega

theorem rows_order (p q N : Nat) (H : Nat → Nat) (k : Nat)
    (hdec : ∀ i, i < k → H (i + 1) ≤ H i) :
    (rows p q N H k).Pairwise (· ≥ ·) ∧
    ∀ x, x ∈ rows p q N H k → H k ≤ x := by
  induction k with
  | zero =>
    rw [rows]
    refine ⟨List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), ?_⟩
    intro x hx
    exact Nat.le_of_eq (List.mem_replicate.mp hx).2.symm
  | succ k ih =>
    obtain ⟨hsort, hlow⟩ := ih (fun i hi => hdec i (by omega))
    have hh := hdec k (by omega)
    rw [rows]
    constructor
    · refine List.pairwise_append.mpr ⟨hsort,
        List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), ?_⟩
      intro x hx y hy
      rw [(List.mem_replicate.mp hy).2]
      exact Nat.le_trans hh (hlow x hx)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.le_trans hh (hlow x hx)
      · exact Nat.le_of_eq (List.mem_replicate.mp hx).2.symm

/-- The last row is the unique singleton. -/
theorem shape_order (M p q N : Nat) (h : Nat → Nat) (L : Nat)
    (hN : 0 < N) (hL : 0 < L) (hbot : 1 < h L)
    (hdec : ∀ i, 1 ≤ i → i < L → h (i + 1) < h i)
    (hgap : 1 + laterWeight p q N h L + N * h 1 + N ≤ M * M) :
    (shape M p q N h L).Pairwise (· ≥ ·) ∧
    (∀ x, x ∈ shape M p q N h L → 0 < x) ∧
    ∃ xs, shape M p q N h L = xs ++ [1] ∧ ∀ x, x ∈ xs → 1 < x := by
  let H := heights M p q N h L
  have hd : ∀ i, i < L → H (i + 1) ≤ H i := by
    intro i hi
    cases i with
    | zero => exact Nat.le_of_lt (top_taller M N _ _ hN hgap)
    | succ i => exact Nat.le_of_lt (hdec _ (by omega) hi)
  obtain ⟨hsort, hlow⟩ := rows_order p q N H L hd
  have last : H L = h L := by
    cases L with
    | zero => omega
    | succ k => rfl
  have hbig : ∀ x, x ∈ rows p q N H L → 1 < x := by
    intro x hx
    have hl := hlow x hx
    omega
  change (rows p q N H L ++ [1]).Pairwise _ ∧
    (∀ x, x ∈ rows p q N H L ++ [1] → 0 < x) ∧ _
  refine ⟨?_, ?_, rows p q N H L, rfl, hbig⟩
  · refine List.pairwise_append.mpr ⟨hsort, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact Nat.le_of_lt (hbig x hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.lt_trans (by decide : 0 < 1) (hbig x hx)
    · rw [List.mem_singleton.mp hx]
      decide

/-- Combined finite conclusion. The weight and height hypotheses remain
    explicit; no analytic convergence assertion is hidden in the theorem. -/
theorem construction {M p q N L : Nat} (h : Nat → Nat)
    (hM : 2 ≤ M) (hq : 0 < q) (hv : 1000 * p ≤ q) (hN : q ≤ p * N)
    (hstart : 25 * (N * N) < 16 * M) (hL : FirstCrossing M p q N L)
    (hbot : 1 < h L) (hdec : ∀ i, 1 ≤ i → i < L → h (i + 1) < h i)
    (hgap : 1 + laterWeight p q N h L + N * h 1 + N ≤ M * M) :
    let row := shape M p q N h L
    let r := total p q N L
    row.Pairwise (· ≥ ·) ∧ (∀ x, x ∈ row → 0 < x) ∧
    (∃ xs, row = xs ++ [1] ∧ ∀ x, x ∈ xs → 1 < x) ∧
    row.length = r + 1 ∧ M ≤ row.sum ∧
    2 * (M * M) ≤ 2 * row.sum + N ∧ 2 * row.sum ≤ 2 * (M * M) + N ∧
    16 * M ≤ 25 * (r * r) ∧ 250000 * (r * r) < 160801 * M ∧
    (∀ m : Nat, 5 * m ≤ 3 * M → M + 25 * m ≤ 25 * (r * r) ∧ m < r * r) := by
  have hn : 0 < N := by
    by_cases he : N = 0
    · rw [he, Nat.mul_zero] at hN
      omega
    · omega
  have hl : 0 < L := by
    by_cases he : L = 0
    · have hf := hL.1
      rw [he, total] at hf
      omega
    · omega
  obtain ⟨hs, hp, hu⟩ := shape_order M p q N h L hn hl hbot hdec hgap
  have hw : 1 + laterWeight p q N h L ≤ M * M := by omega
  obtain ⟨hr, hr'⟩ := stopping_bounds hq hv hN hstart hL
  obtain ⟨hd, hd'⟩ := degree_error M N _ hn hw
  dsimp only
  refine ⟨hs, hp, hu, shape_length _ _ _ _ _ _, ?_, ?_, ?_, hr, hr',
    fun _ hm => sign_margin (by omega) hr hm⟩
  · rw [shape_sum]
    exact degree_ge M N _ hM hn hstart hw
  · rw [shape_sum]
    exact hd
  · rw [shape_sum]
    exact hd'

end OPAC038.Blocks
