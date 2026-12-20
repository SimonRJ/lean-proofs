import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Height functions on the `m × n` grid and their strict local extrema

Following Gupta, a vertex of the `m × n` Miura-ori flip graph is a height function: an integer
labelling of the grid cells that changes by exactly one across every edge, normalised to `0` at the
corner cell `(0, 0)`.  Its degree in the flip graph is its number of strict local extrema.
We define the split counts `N_{(a,b)}(m, n)` (height functions with `a` strict minima and `b`
strict maxima) and `E_d(m, n)` (height functions with `d` strict extrema), prove that these sets are
finite, and prove equation (1) of the paper for `d = 8`, together with the transposition symmetry
`E_d(m, n) = E_d(n, m)`.
-/

open Finset SimpleGraph

namespace Miura8

/-- The `m × n` grid graph of faces. -/
abbrev grid (m n : ℕ) : SimpleGraph (Fin m × Fin n) := pathGraph m □ pathGraph n

variable {m n : ℕ}

lemma grid_adj {u v : Fin m × Fin n} :
    (grid m n).Adj u v ↔ ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1) := by
  simp [boxProd_adj, pathGraph_adj]

lemma grid_adj_swap {u v : Fin n × Fin m} : (grid m n).Adj u.swap v.swap ↔ (grid n m).Adj u v := by
  simp only [grid, boxProd_adj, Prod.fst_swap, Prod.snd_swap]; tauto

/-- `h` changes by exactly one across every edge. -/
def IsHeightFn (h : Fin m × Fin n → ℤ) : Prop := ∀ u v, (grid m n).Adj u v → |h u - h v| = 1

variable (m n) in
/-- Height functions, normalised to `0` at the corner cell `(0, 0)`. -/
@[ext] structure HeightFn where
  /-- the labelling -/
  toFun : Fin m × Fin n → ℤ
  isHeight : IsHeightFn toFun
  corner : ∀ u : Fin m × Fin n, u.1.val = 0 → u.2.val = 0 → toFun u = 0

/-- `v` is a strict local minimum of `h`. -/
def IsStrictLocalMin (h : Fin m × Fin n → ℤ) (v : Fin m × Fin n) : Prop :=
  ∀ u, (grid m n).Adj v u → h v < h u

/-- `v` is a strict local maximum of `h`. -/
def IsStrictLocalMax (h : Fin m × Fin n → ℤ) (v : Fin m × Fin n) : Prop :=
  ∀ u, (grid m n).Adj v u → h u < h v

open Classical in
/-- Number of strict local minima. -/
noncomputable def numMin (f : HeightFn m n) : ℕ := (univ.filter (IsStrictLocalMin f.toFun)).card

open Classical in
/-- Number of strict local maxima. -/
noncomputable def numMax (f : HeightFn m n) : ℕ := (univ.filter (IsStrictLocalMax f.toFun)).card

variable (m n) in
/-- The split count `N_{(a,b)}(m, n)`. -/
noncomputable def Nsplit (a b : ℕ) : ℕ := Nat.card {f : HeightFn m n // numMin f = a ∧ numMax f = b}

variable (m n) in
/-- `E_d(m, n)`: the number of flip-graph vertices of degree `d`. -/
noncomputable def Ecount (d : ℕ) : ℕ := Nat.card {f : HeightFn m n // numMin f + numMax f = d}

lemma abs_eq_one_iff (x : ℤ) : |x| = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h; rcases abs_choice x with h' | h' <;> omega
  · rintro (h | h) <;> simp [h]

/-- A height function is bounded by the distance to the corner. -/
lemma HeightFn.bound (f : HeightFn m n) (u : Fin m × Fin n) : |f.toFun u| ≤ u.1.val + u.2.val := by
  have step : ∀ {a b : Fin m × Fin n}, (grid m n).Adj a b → |f.toFun a - f.toFun b| = 1 :=
    fun h => f.isHeight _ _ h
  have hcol : ∀ k (hk : k < m) (hn : 0 < n), |f.toFun (⟨k, hk⟩, ⟨0, hn⟩)| ≤ k := by
    intro k
    induction k with
    | zero => intro hk hn; rw [f.corner _ rfl rfl]; simp
    | succ k ih =>
      intro hk hn
      have := ih (by omega) hn
      have h := step (a := (⟨k, by omega⟩, ⟨0, hn⟩)) (b := (⟨k + 1, hk⟩, ⟨0, hn⟩))
        (by rw [grid_adj]; left; simp)
      rw [abs_eq_one_iff] at h; rw [abs_le] at this ⊢; push_cast; constructor <;> omega
  have hrow : ∀ l (hl : l < n), |f.toFun (u.1, ⟨l, hl⟩)| ≤ u.1.val + l := by
    intro l
    induction l with
    | zero => intro hl; simpa using hcol u.1.val u.1.isLt hl
    | succ l ih =>
      intro hl
      have := ih (by omega)
      have h := step (a := (u.1, ⟨l, by omega⟩)) (b := (u.1, ⟨l + 1, hl⟩))
        (by rw [grid_adj]; right; simp)
      rw [abs_eq_one_iff] at h; rw [abs_le] at this ⊢; push_cast; constructor <;> omega
  simpa using hrow u.2.val u.2.isLt

instance : Finite (HeightFn m n) := by
  let g : HeightFn m n → (Fin m × Fin n → Fin (2 * (m + n) + 1)) := fun f u =>
    ⟨(f.toFun u + (m + n)).toNat, by
      have := f.bound u; have := u.1.isLt; have := u.2.isLt; rw [abs_le] at *; omega⟩
  apply Finite.of_injective g
  intro f₁ f₂ h
  ext u
  have := congrArg (fun F => (F u).val) h
  simp only [g] at this
  have h1 := f₁.bound u; have h2 := f₂.bound u
  rw [abs_le] at h1 h2
  omega

/-- Negation of a height function. -/
def HeightFn.neg (f : HeightFn m n) : HeightFn m n where
  toFun u := - f.toFun u
  isHeight u v h := by
    rw [show -f.toFun u - -f.toFun v = -(f.toFun u - f.toFun v) by ring, abs_neg]
    exact f.isHeight u v h
  corner u h1 h2 := by simp [f.corner u h1 h2]

lemma HeightFn.neg_neg (f : HeightFn m n) : f.neg.neg = f := by ext u; simp [HeightFn.neg]

lemma numMin_neg (f : HeightFn m n) : numMin f.neg = numMax f := by
  classical
  unfold numMin numMax
  congr 1; ext v
  simp only [mem_filter, mem_univ, true_and, IsStrictLocalMin, IsStrictLocalMax, HeightFn.neg]
  constructor <;> intro h u hu <;> have := h u hu <;> linarith

lemma numMax_neg (f : HeightFn m n) : numMax f.neg = numMin f := by
  rw [← numMin_neg f.neg, HeightFn.neg_neg]

/-- Negation exchanges minima and maxima: `N_{(a,b)} = N_{(b,a)}`. -/
lemma Nsplit_comm (a b : ℕ) : Nsplit m n a b = Nsplit m n b a := by
  unfold Nsplit
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨f.1.neg, by rw [numMin_neg, numMax_neg]; exact ⟨f.2.2, f.2.1⟩⟩
      invFun := fun f => ⟨f.1.neg, by rw [numMin_neg, numMax_neg]; exact ⟨f.2.2, f.2.1⟩⟩
      left_inv := fun f => by ext1; exact HeightFn.neg_neg _
      right_inv := fun f => by ext1; exact HeightFn.neg_neg _ }

/-- A global maximum is a strict local maximum, so `numMax f ≥ 1`. -/
lemma one_le_numMax (hm : 0 < m) (hn : 0 < n) (f : HeightFn m n) : 1 ≤ numMax f := by
  classical
  haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset (Fin m × Fin n)) f.toFun univ_nonempty
  have : v ∈ univ.filter (IsStrictLocalMax f.toFun) := by
    simp only [mem_filter, mem_univ, true_and]
    intro u hu
    have h1 := f.isHeight v u hu
    have h2 := hv u (mem_univ u)
    rw [abs_eq_one_iff] at h1; omega
  unfold numMax
  exact card_pos.2 ⟨v, this⟩

lemma one_le_numMin (hm : 0 < m) (hn : 0 < n) (f : HeightFn m n) : 1 ≤ numMin f := by
  rw [← numMax_neg]; exact one_le_numMax hm hn f.neg

/-- Equation (1) of the paper at `d = 8`. -/
theorem Ecount_eight (hm : 0 < m) (hn : 0 < n) :
    Ecount m n 8 = 2 * Nsplit m n 1 7 + 2 * Nsplit m n 2 6 + 2 * Nsplit m n 3 5 +
      Nsplit m n 4 4 := by
  classical
  haveI := Fintype.ofFinite (HeightFn m n)
  have hcard : ∀ p : HeightFn m n → Prop, Nat.card {f // p f} = (univ.filter p).card := by
    intro p; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hE : Ecount m n 8 = ∑ a ∈ range 9, Nsplit m n a (8 - a) := by
    unfold Ecount Nsplit
    rw [hcard]
    rw [card_eq_sum_card_fiberwise (f := numMin) (t := range 9)]
    · apply sum_congr rfl; intro a ha
      rw [hcard]; congr 1; ext f
      simp only [mem_filter, mem_univ, true_and]; rw [mem_range] at ha; omega
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_range, Set.mem_Iio] at hf ⊢
      omega
  have h0 : Nsplit m n 0 8 = 0 := by
    unfold Nsplit
    rw [Nat.card_eq_zero]; left; constructor; intro f
    have := one_le_numMin hm hn f.1; omega
  have h8 : Nsplit m n 8 0 = 0 := by rw [Nsplit_comm]; exact h0
  rw [hE]
  simp only [sum_range_succ, sum_range_zero]
  rw [Nsplit_comm 5 3, Nsplit_comm 6 2, Nsplit_comm 7 1]
  simp only [Nat.reduceSub, h0, h8]
  ring

/-- Transposition of a height function. -/
def HeightFn.transpose (f : HeightFn m n) : HeightFn n m where
  toFun u := f.toFun u.swap
  isHeight u v h := f.isHeight _ _ (grid_adj_swap.2 h)
  corner u h1 h2 := f.corner _ h2 h1

lemma HeightFn.transpose_transpose (f : HeightFn m n) : f.transpose.transpose = f := by
  ext u; simp [HeightFn.transpose]

lemma numMin_transpose (f : HeightFn m n) : numMin f.transpose = numMin f := by
  classical
  unfold numMin
  apply card_bij (fun v _ => v.swap)
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, IsStrictLocalMin, HeightFn.transpose] at hv ⊢
    intro u hu
    have := hv u.swap (by rw [← grid_adj_swap]; simpa using hu)
    simpa using this
  · intro a _ b _ h; exact Prod.swap_injective h
  · intro v hv
    refine ⟨v.swap, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, IsStrictLocalMin, HeightFn.transpose] at hv ⊢
    intro u hu
    have := hv u.swap (by rw [← grid_adj_swap] at hu; simpa using hu)
    simpa using this

lemma numMax_transpose (f : HeightFn m n) : numMax f.transpose = numMax f := by
  rw [← numMin_neg, ← numMin_neg]
  have : f.transpose.neg = f.neg.transpose := by ext u; simp [HeightFn.transpose, HeightFn.neg]
  rw [this, numMin_transpose]

/-- Transposition symmetry `E_d(m, n) = E_d(n, m)`. -/
theorem Ecount_comm (d : ℕ) : Ecount m n d = Ecount n m d := by
  unfold Ecount
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨f.1.transpose, by rw [numMin_transpose, numMax_transpose]; exact f.2⟩
      invFun := fun f => ⟨f.1.transpose, by rw [numMin_transpose, numMax_transpose]; exact f.2⟩
      left_inv := fun f => by ext1; exact HeightFn.transpose_transpose _
      right_inv := fun f => by ext1; exact HeightFn.transpose_transpose _ }

end Miura8
