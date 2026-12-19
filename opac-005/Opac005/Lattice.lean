module

public import Opac005.RunnerStats

@[expose] public section

/-!
# Lattice coordinates

`x ∈ ℤ⁵`, `∑ xᵢ = 1`, parametrising 5-runner charges with core size
`≡ 4 (mod 5)`.  Quadratic form `Q`, crank `cc`, linear form `L`,
rotation `ρ` and involution `ι`.
-/

namespace Opac005

open Classical

/-- Lattice point `x = (x₀,…,x₄)` with `∑ xᵢ = 1`. -/
structure Lattice where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  sum_eq : x0 + x1 + x2 + x3 + x4 = 1

namespace Lattice

theorem ext {x y : Lattice} (h0 : x.x0 = y.x0) (h1 : x.x1 = y.x1)
    (h2 : x.x2 = y.x2) (h3 : x.x3 = y.x3) (h4 : x.x4 = y.x4) : x = y := by
  cases x; cases y
  simp_all

/-- Quadratic form `Q(x) = ∑ xᵢ² - ∑ xᵢxᵢ₊₁`. -/
def Q (x : Lattice) : ℤ :=
  x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2
    - (x.x0 * x.x1 + x.x1 * x.x2 + x.x2 * x.x3 + x.x3 * x.x4 + x.x4 * x.x0)

/-- Crank in lattice coordinates. -/
def cc (x : Lattice) : ℤ := x.x1 + 2 * x.x2 + 3 * x.x3 + 4 * x.x4

/-- Linear form `L(x) = 1 + x₁ + 2x₂ + 3x₃ - x₄`, so `L + 5x₄ = cc + 1`. -/
def L (x : Lattice) : ℤ := 1 + x.x1 + 2 * x.x2 + 3 * x.x3 - x.x4

theorem L_add_five_x4 (x : Lattice) : x.L + 5 * x.x4 = x.cc + 1 := by
  unfold L cc
  ring

/-- Runner charges `s(x)`. -/
def sVec (x : Lattice) : Fin 5 → ℤ :=
  ![x.x0 + x.x4, -x.x0 + x.x1 + x.x4, -x.x1 + x.x2,
    -x.x2 + x.x3 - x.x4, -x.x3 - x.x4]

theorem sVec_apply (x : Lattice) (r : Fin 5) :
    x.sVec r = ![x.x0 + x.x4, -x.x0 + x.x1 + x.x4, -x.x1 + x.x2,
      -x.x2 + x.x3 - x.x4, -x.x3 - x.x4] r := rfl

theorem sum_sVec (x : Lattice) : ∑ r : Fin 5, x.sVec r = 0 := by
  rw [Fin.sum_univ_five]
  simp [sVec]
  ring

/-- Sign `ε_r(x)`. -/
def eps (x : Lattice) (r : Fin 5) : ℤ := epsOf (x.sVec r) r

/-- Number of negative signs. -/
def k (x : Lattice) : ℕ := negCount x.sVec

/-- BG constant `C(x) = k/2 - 1`. -/
noncomputable def C (x : Lattice) : ℤ := bgConst x.sVec

theorem two_mul_C (x : Lattice) : 2 * x.C = (x.k : ℤ) - 2 :=
  two_mul_bgConst x.sum_sVec

theorem k_le (x : Lattice) : x.k ≤ 5 := by
  unfold k negCount
  calc (Finset.univ.filter (fun r : Fin 5 ↦ epsOf (x.sVec r) r = -1)).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = 5 := by simp

theorem k_mem (x : Lattice) : x.k = 0 ∨ x.k = 2 ∨ x.k = 4 := by
  have h1 := x.two_mul_C
  have h2 := x.k_le
  omega

/-- Core size in terms of runner charges. -/
noncomputable def coreSizeOfCharges (s : Fin 5 → ℤ) : ℤ :=
  ∑ r : Fin 5, boundarySize 5 r (s r)

theorem coreSizeOfCharges_sVec (x : Lattice) :
    coreSizeOfCharges x.sVec = 5 * x.Q - 1 := by
  have h2 : 2 * coreSizeOfCharges x.sVec
      = ∑ r : Fin 5, (5 * x.sVec r * (x.sVec r - 1) + 2 * ((r : ℕ) + 1) * x.sVec r) := by
    unfold coreSizeOfCharges
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact two_mul_boundarySize 5 r (x.sVec r)
  have hsum := x.sum_eq
  rw [Fin.sum_univ_five] at h2
  simp only [sVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
    Matrix.cons_val_four] at h2
  unfold Q
  push_cast at h2
  have hfactor : (10 * x.x4 - 2) * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 - 1) = 0 := by
    rw [hsum]
    norm_num
  have hgoal : coreSizeOfCharges x.sVec = coreSizeOfCharges
      ![x.x0 + x.x4, -x.x0 + x.x1 + x.x4, -x.x1 + x.x2,
        -x.x2 + x.x3 - x.x4, -x.x3 - x.x4] := rfl
  rw [hgoal]
  norm_num at h2
  ring_nf at h2 ⊢
  norm_num at h2 ⊢
  linarith [h2, hfactor]

theorem cc_eq_runner_charges (x : Lattice) :
    x.cc = 1 + x.sVec 1 + x.sVec 2 - 2 * x.sVec 4 := by
  have hsum := x.sum_eq
  simp [cc, sVec]
  linarith [hsum]

/-- Rotation `ρ(x) = (x₁,x₂,x₃,x₄,x₀)`. -/
def rho (x : Lattice) : Lattice where
  x0 := x.x1
  x1 := x.x2
  x2 := x.x3
  x3 := x.x4
  x4 := x.x0
  sum_eq := by have h := x.sum_eq; linarith [h]

@[simp] theorem rho_x0 (x : Lattice) : x.rho.x0 = x.x1 := rfl
@[simp] theorem rho_x1 (x : Lattice) : x.rho.x1 = x.x2 := rfl
@[simp] theorem rho_x2 (x : Lattice) : x.rho.x2 = x.x3 := rfl
@[simp] theorem rho_x3 (x : Lattice) : x.rho.x3 = x.x4 := rfl
@[simp] theorem rho_x4 (x : Lattice) : x.rho.x4 = x.x0 := rfl

theorem Q_rho (x : Lattice) : x.rho.Q = x.Q := by
  unfold Q rho
  ring

theorem L_rho (x : Lattice) : x.rho.L = x.cc := by
  have hsum := x.sum_eq
  unfold L cc rho
  linarith [hsum]

/-- Coordinates as a function `Fin 5 → ℤ`. -/
def coord (x : Lattice) : Fin 5 → ℤ := ![x.x0, x.x1, x.x2, x.x3, x.x4]

/-- Parity linear forms for `ε_r = -1`, over `ZMod 2`. -/
def parityForm (r : Fin 5) (a : Fin 5 → ZMod 2) : ZMod 2 :=
  ![a 0 + a 4, a 0 + a 1 + a 4 + 1, a 1 + a 2,
    a 2 + a 3 + a 4 + 1, a 3 + a 4] r

/-- Number of negative signs as a function of coordinate parities. -/
def parityCount (a : Fin 5 → ZMod 2) : ℕ :=
  ∑ r : Fin 5, (if parityForm r a = 1 then 1 else 0)

theorem parityCount_rotate (a : Fin 5 → ZMod 2) (ha : ∑ i, a i = 1) :
    parityCount ![a 1, a 2, a 3, a 4, a 0] = parityCount a := by
  have hv : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hv (a 0) with h0 | h0 <;> rcases hv (a 1) with h1 | h1 <;>
    rcases hv (a 2) with h2 | h2 <;> rcases hv (a 3) with h3 | h3 <;>
    rcases hv (a 4) with h4 | h4 <;>
    simp only [parityCount, parityForm, Fin.sum_univ_five, h0, h1, h2, h3, h4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      Matrix.cons_val_four] at ha ⊢ <;> revert ha <;> decide

theorem cast_zmod_two_eq_one_iff {z : ℤ} :
    (z : ZMod 2) = 1 ↔ ¬ Even z := by
  constructor
  · intro h he
    obtain ⟨k, hk⟩ := he
    rw [hk] at h
    push_cast at h
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hkk : (k : ZMod 2) + k = 0 := by
      rw [← two_mul, h2]
      simp
    rw [hkk] at h
    simp at h
  · intro h
    have hodd : Odd z := Int.not_even_iff_odd.mp h
    obtain ⟨k, hk⟩ := hodd
    rw [hk]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hkk : (k : ZMod 2) + k = 0 := by
      rw [← two_mul, h2]
      simp
    simp [h2]

theorem k_eq_parityCount (x : Lattice) :
    x.k = parityCount (fun i ↦ (x.coord i : ZMod 2)) := by
  have hk : x.k = ∑ r : Fin 5, (if x.eps r = -1 then 1 else 0) := by
    unfold k negCount eps
    rw [← Finset.sum_filter]
    simp
  rw [hk]
  unfold parityCount
  apply Finset.sum_congr rfl
  intro r _
  have heps : x.eps r = -1 ↔ ¬ Even (x.sVec r + r) := by
    unfold eps epsOf
    by_cases h : Even (x.sVec r + r) <;> simp [h]
  simp only [heps, ← cast_zmod_two_eq_one_iff]
  have hform : ((x.sVec r + (r : ℕ) : ℤ) : ZMod 2)
      = parityForm r (fun i ↦ (x.coord i : ZMod 2)) := by
    fin_cases r <;>
      simp [parityForm, coord, sVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val_three, Matrix.cons_val_four] <;>
      push_cast <;>
      simp [CharTwo.neg_eq, show (2 : ZMod 2) = 0 by decide,
        show (3 : ZMod 2) = 1 by decide, show (4 : ZMod 2) = 0 by decide] <;>
      simp [sub_eq_add_neg, CharTwo.neg_eq]
  rw [hform]

theorem k_rho (x : Lattice) : x.rho.k = x.k := by
  rw [k_eq_parityCount, k_eq_parityCount]
  have hcoord : (fun i ↦ (x.rho.coord i : ZMod 2))
      = ![ (x.coord 1 : ZMod 2), (x.coord 2 : ZMod 2), (x.coord 3 : ZMod 2),
          (x.coord 4 : ZMod 2), (x.coord 0 : ZMod 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoord]
  have hsumcast : ∑ i, (x.coord i : ZMod 2) = 1 := by
    rw [Fin.sum_univ_five]
    simp only [coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      Matrix.cons_val_four]
    have hcast : ((x.x0 + x.x1 + x.x2 + x.x3 + x.x4 : ℤ) : ZMod 2) = 1 := by
      rw [x.sum_eq]
      simp
    push_cast at hcast
    exact hcast
  exact parityCount_rotate (fun i ↦ (x.coord i : ZMod 2)) hsumcast

theorem C_rho (x : Lattice) : x.rho.C = x.C := by
  have h1 := x.rho.two_mul_C
  have h2 := x.two_mul_C
  rw [k_rho] at h1
  omega

/-- Involution `ι(x) = (x₀, x₁+x₄, x₂+x₄, x₃, -x₄)`. -/
def iota (x : Lattice) : Lattice where
  x0 := x.x0
  x1 := x.x1 + x.x4
  x2 := x.x2 + x.x4
  x3 := x.x3
  x4 := -x.x4
  sum_eq := by have h := x.sum_eq; linarith [h]

@[simp] theorem iota_x0 (x : Lattice) : x.iota.x0 = x.x0 := rfl
@[simp] theorem iota_x1 (x : Lattice) : x.iota.x1 = x.x1 + x.x4 := rfl
@[simp] theorem iota_x2 (x : Lattice) : x.iota.x2 = x.x2 + x.x4 := rfl
@[simp] theorem iota_x3 (x : Lattice) : x.iota.x3 = x.x3 := rfl
@[simp] theorem iota_x4 (x : Lattice) : x.iota.x4 = -x.x4 := rfl

theorem iota_iota (x : Lattice) : x.iota.iota = x := by
  apply Lattice.ext <;> simp <;> ring

theorem Q_iota (x : Lattice) : x.iota.Q = x.Q + x.x4 := by
  have hsum := x.sum_eq
  unfold Q
  simp only [iota_x0, iota_x1, iota_x2, iota_x3, iota_x4]
  have hfactor : (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 - 1)
      * (2 * x.x4) = 0 := by
    rw [hsum]
    norm_num
  ring_nf
  linarith [hsum, hfactor]

theorem L_iota (x : Lattice) : x.iota.L = x.L + 5 * x.x4 := by
  unfold L iota
  ring

theorem sVec_iota (x : Lattice) :
    x.iota.sVec = ![x.sVec 0 - 2 * x.x4, x.sVec 1 - x.x4, x.sVec 2,
      x.sVec 3 + x.x4, x.sVec 4 + 2 * x.x4] := by
  funext r
  fin_cases r <;> simp [sVec, iota] <;> ring

theorem eps_iota_of_even {x : Lattice} (hx : Even x.x4) (r : Fin 5) :
    x.iota.eps r = x.eps r := by
  have key : ∀ a c : ℤ, Even c → epsOf (a - c) r = epsOf a r ∧
      epsOf (a + c) r = epsOf a r := by
    intro a c hc
    constructor <;> unfold epsOf <;> congr 1 <;> apply propext <;>
      constructor <;> rintro ⟨k, hk⟩ <;> obtain ⟨l, hl⟩ := hc
    · exact ⟨k + l, by omega⟩
    · exact ⟨k - l, by omega⟩
    · exact ⟨k - l, by omega⟩
    · exact ⟨k + l, by omega⟩
  unfold eps
  rw [sVec_iota]
  fin_cases r
  · show epsOf (x.sVec 0 - 2 * x.x4) 0 = epsOf (x.sVec 0) 0
    exact (key _ _ (by obtain ⟨l, hl⟩ := hx; exact ⟨2 * l, by omega⟩)).1
  · show epsOf (x.sVec 1 - x.x4) 1 = epsOf (x.sVec 1) 1
    exact (key _ _ hx).1
  · show epsOf (x.sVec 2) 2 = epsOf (x.sVec 2) 2
    rfl
  · show epsOf (x.sVec 3 + x.x4) 3 = epsOf (x.sVec 3) 3
    exact (key _ _ hx).2
  · show epsOf (x.sVec 4 + 2 * x.x4) 4 = epsOf (x.sVec 4) 4
    exact (key _ _ (by obtain ⟨l, hl⟩ := hx; exact ⟨2 * l, by omega⟩)).2

theorem k_iota_of_even {x : Lattice} (hx : Even x.x4) : x.iota.k = x.k := by
  unfold k negCount
  congr 1
  apply Finset.filter_congr
  intro r _
  unfold epsOf
  have h := eps_iota_of_even hx r
  unfold eps epsOf at h
  rw [h]

theorem C_iota_of_even {x : Lattice} (hx : Even x.x4) : x.iota.C = x.C := by
  have h1 := x.iota.two_mul_C
  have h2 := x.two_mul_C
  rw [k_iota_of_even hx] at h1
  omega

theorem eps_one_eq_eps_three_of_odd {x : Lattice} (hx : Odd x.x4) :
    x.eps 1 = x.eps 3 := by
  unfold eps epsOf sVec
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_three,
    Matrix.tail_cons]
  have hsum := x.sum_eq
  by_cases h : Even (-x.x0 + x.x1 + x.x4 + 1)
  · have h' : Even (-x.x2 + x.x3 - x.x4 + 3) := by
      obtain ⟨k, hk⟩ := h
      obtain ⟨l, hl⟩ := hx
      exact ⟨x.x1 + x.x3 + l + 2 - k, by omega⟩
    simp [h, h']
  · have h' : ¬ Even (-x.x2 + x.x3 - x.x4 + 3) := by
      rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := hx
      apply h
      exact ⟨x.x1 + x.x3 + l + 2 - k, by omega⟩
    simp [h, h']

theorem eps_iota_one_of_odd {x : Lattice} (hx : Odd x.x4) :
    x.iota.eps 1 = -x.eps 1 := by
  unfold eps epsOf
  rw [sVec_iota]
  simp only [Matrix.cons_val_one, Matrix.head_cons]
  by_cases h : Even (x.sVec 1 + 1)
  · have h' : ¬ Even (x.sVec 1 - x.x4 + 1) := by
      rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := h
      obtain ⟨m, hm⟩ := hx
      omega
    simp [h, h']
  · have h' : Even (x.sVec 1 - x.x4 + 1) := by
      have hs : Odd (x.sVec 1 + 1) := Int.not_even_iff_odd.mp h
      obtain ⟨k, hk⟩ := hs
      obtain ⟨m, hm⟩ := hx
      exact ⟨k - m, by omega⟩
    simp [h, h']

theorem eps_iota_three_of_odd {x : Lattice} (hx : Odd x.x4) :
    x.iota.eps 3 = -x.eps 3 := by
  unfold eps epsOf
  rw [sVec_iota]
  simp only [Matrix.cons_val_three, Matrix.tail_cons]
  by_cases h : Even (x.sVec 3 + 3)
  · have h' : ¬ Even (x.sVec 3 + x.x4 + 3) := by
      rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := h
      obtain ⟨m, hm⟩ := hx
      omega
    simp [h, h']
  · have h' : Even (x.sVec 3 + x.x4 + 3) := by
      have hs : Odd (x.sVec 3 + 3) := Int.not_even_iff_odd.mp h
      obtain ⟨k, hk⟩ := hs
      obtain ⟨m, hm⟩ := hx
      exact ⟨k + m + 1, by omega⟩
    simp [h, h']

theorem eps_iota_other_of_odd {x : Lattice} (hx : Odd x.x4)
    {r : Fin 5} (hr : r ≠ 1 ∧ r ≠ 3) : x.iota.eps r = x.eps r := by
  have key : ∀ a c : ℤ, epsOf (a - 2 * c) r = epsOf a r ∧
      epsOf (a + 2 * c) r = epsOf a r := by
    intro a c
    constructor <;> unfold epsOf <;> congr 1 <;> apply propext <;>
      constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k + c, by omega⟩
    · exact ⟨k - c, by omega⟩
    · exact ⟨k - c, by omega⟩
    · exact ⟨k + c, by omega⟩
  unfold eps
  rw [sVec_iota]
  fin_cases r
  · show epsOf (x.sVec 0 - 2 * x.x4) 0 = epsOf (x.sVec 0) 0
    exact (key _ _).1
  · exact absurd rfl hr.1
  · show epsOf (x.sVec 2) 2 = epsOf (x.sVec 2) 2
    rfl
  · exact absurd rfl hr.2
  · show epsOf (x.sVec 4 + 2 * x.x4) 4 = epsOf (x.sVec 4) 4
    exact (key _ _).2

theorem two_mul_Q_eq_sum_sq_diff (x : Lattice) :
    2 * x.Q = (x.x0 - x.x1) ^ 2 + (x.x1 - x.x2) ^ 2 + (x.x2 - x.x3) ^ 2
      + (x.x3 - x.x4) ^ 2 + (x.x4 - x.x0) ^ 2 := by
  unfold Q
  ring

theorem Q_nonneg (x : Lattice) : 0 ≤ x.Q := by
  have h := x.two_mul_Q_eq_sum_sq_diff
  have h1 : 0 ≤ (x.x0 - x.x1) ^ 2 + (x.x1 - x.x2) ^ 2 + (x.x2 - x.x3) ^ 2
      + (x.x3 - x.x4) ^ 2 + (x.x4 - x.x0) ^ 2 := by positivity
  omega

theorem abs_diff_le (x : Lattice) {a b : ℤ}
    (h : (a - b) ^ 2 ≤ 2 * x.Q) : |a - b| ≤ 2 * x.Q + 1 := by
  have h1 : |a - b| ≤ (a - b) ^ 2 + 1 := by
    have h2 : 0 ≤ (|a - b| - 1) ^ 2 := sq_nonneg _
    nlinarith [h2, sq_abs (a - b), abs_nonneg (a - b)]
  omega

theorem abs_coord_le (x : Lattice) :
    |x.x0| ≤ 20 * x.Q + 20 ∧ |x.x1| ≤ 20 * x.Q + 20
      ∧ |x.x2| ≤ 20 * x.Q + 20 ∧ |x.x3| ≤ 20 * x.Q + 20
      ∧ |x.x4| ≤ 20 * x.Q + 20 := by
  have hQ := x.Q_nonneg
  have hsq : ∀ a b : ℤ, (a - b) ^ 2 ≤ 2 * x.Q → |a - b| ≤ 2 * x.Q + 1 :=
    fun a b h ↦ x.abs_diff_le h
  have h2Q := x.two_mul_Q_eq_sum_sq_diff
  have h01 : |x.x0 - x.x1| ≤ 2 * x.Q + 1 := hsq _ _ (by
    nlinarith [sq_nonneg (x.x1 - x.x2), sq_nonneg (x.x2 - x.x3),
      sq_nonneg (x.x3 - x.x4), sq_nonneg (x.x4 - x.x0)])
  have h12 : |x.x1 - x.x2| ≤ 2 * x.Q + 1 := hsq _ _ (by
    nlinarith [sq_nonneg (x.x0 - x.x1), sq_nonneg (x.x2 - x.x3),
      sq_nonneg (x.x3 - x.x4), sq_nonneg (x.x4 - x.x0)])
  have h23 : |x.x2 - x.x3| ≤ 2 * x.Q + 1 := hsq _ _ (by
    nlinarith [sq_nonneg (x.x0 - x.x1), sq_nonneg (x.x1 - x.x2),
      sq_nonneg (x.x3 - x.x4), sq_nonneg (x.x4 - x.x0)])
  have h34 : |x.x3 - x.x4| ≤ 2 * x.Q + 1 := hsq _ _ (by
    nlinarith [sq_nonneg (x.x0 - x.x1), sq_nonneg (x.x1 - x.x2),
      sq_nonneg (x.x2 - x.x3), sq_nonneg (x.x4 - x.x0)])
  have h40 : |x.x4 - x.x0| ≤ 2 * x.Q + 1 := hsq _ _ (by
    nlinarith [sq_nonneg (x.x0 - x.x1), sq_nonneg (x.x1 - x.x2),
      sq_nonneg (x.x2 - x.x3), sq_nonneg (x.x3 - x.x4)])
  have habs : ∀ a b : ℤ, |a - b| = |b - a| := by
    intro a b
    rw [← abs_neg]
    congr 1
    ring
  have p1 : |x.x1 - x.x0| ≤ 2 * x.Q + 1 := by
    rw [habs]; exact h01
  have p2 : |x.x2 - x.x0| ≤ 2 * (2 * x.Q + 1) := by
    calc |x.x2 - x.x0| = |(x.x2 - x.x1) + (x.x1 - x.x0)| := by
          congr 1; ring
      _ ≤ |x.x2 - x.x1| + |x.x1 - x.x0| := abs_add_le _ _
      _ ≤ 2 * (2 * x.Q + 1) := by
          have : |x.x2 - x.x1| ≤ 2 * x.Q + 1 := by
            rw [habs]; exact h12
          omega
  have p3 : |x.x3 - x.x0| ≤ 3 * (2 * x.Q + 1) := by
    calc |x.x3 - x.x0| = |(x.x3 - x.x2) + (x.x2 - x.x0)| := by
          congr 1; ring
      _ ≤ |x.x3 - x.x2| + |x.x2 - x.x0| := abs_add_le _ _
      _ ≤ 3 * (2 * x.Q + 1) := by
          have : |x.x3 - x.x2| ≤ 2 * x.Q + 1 := by
            rw [habs]; exact h23
          omega
  have p4 : |x.x4 - x.x0| ≤ 2 * x.Q + 1 := h40
  have h0 : |x.x0| ≤ 13 * x.Q + 4 := by
    have heq : 5 * x.x0 = 1 - (x.x1 - x.x0) - (x.x2 - x.x0)
        - (x.x3 - x.x0) - (x.x4 - x.x0) := by
      have hsum := x.sum_eq
      linarith [hsum]
    have h5 : |5 * x.x0| ≤ 64 * x.Q + 17 := by
      rw [heq]
      have tri5 : ∀ a b c d e : ℤ,
          |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
        intro a b c d e
        calc |a + b + c + d + e| ≤ |a + b + c + d| + |e| := abs_add_le _ _
          _ ≤ (|a| + |b| + |c| + |d|) + |e| := by
              gcongr
              calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
                _ ≤ (|a| + |b| + |c|) + |d| := by
                    gcongr
                    calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
                      _ ≤ (|a| + |b|) + |c| := by
                          gcongr
                          exact abs_add_le a b
          _ = |a| + |b| + |c| + |d| + |e| := by ring
      calc |1 - (x.x1 - x.x0) - (x.x2 - x.x0) - (x.x3 - x.x0) - (x.x4 - x.x0)|
          = |1 + (-(x.x1 - x.x0)) + (-(x.x2 - x.x0)) + (-(x.x3 - x.x0))
              + (-(x.x4 - x.x0))| := by congr 1
        _ ≤ |1| + |x.x1 - x.x0| + |x.x2 - x.x0| + |x.x3 - x.x0|
            + |x.x4 - x.x0| := by
            have h := tri5 1 (-(x.x1 - x.x0)) (-(x.x2 - x.x0))
              (-(x.x3 - x.x0)) (-(x.x4 - x.x0))
            simpa only [abs_neg] using h
        _ ≤ 64 * x.Q + 17 := by
            simp only [abs_one]
            omega
    rw [abs_mul] at h5
    norm_num at h5
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · calc |x.x1| = |x.x0 + (x.x1 - x.x0)| := by congr 1; ring
      _ ≤ |x.x0| + |x.x1 - x.x0| := abs_add_le _ _
      _ ≤ 20 * x.Q + 20 := by omega
  · calc |x.x2| = |x.x0 + (x.x2 - x.x0)| := by congr 1; ring
      _ ≤ |x.x0| + |x.x2 - x.x0| := abs_add_le _ _
      _ ≤ 20 * x.Q + 20 := by omega
  · calc |x.x3| = |x.x0 + (x.x3 - x.x0)| := by congr 1; ring
      _ ≤ |x.x0| + |x.x3 - x.x0| := abs_add_le _ _
      _ ≤ 20 * x.Q + 20 := by omega
  · calc |x.x4| = |x.x0 + (x.x4 - x.x0)| := by congr 1; ring
      _ ≤ |x.x0| + |x.x4 - x.x0| := abs_add_le _ _
      _ ≤ 20 * x.Q + 20 := by omega


/-- Lattice point from runner charges with core size `≡ 4 (mod 5)`. -/
noncomputable def latticeOfCharges (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (hcore : coreSizeOfCharges s % 5 = 4) : Lattice where
  x0 := (1 + s 0 - 3 * s 1 - 2 * s 2 - s 3) / 5
  x1 := (2 - 3 * s 0 - s 1 - 4 * s 2 - 2 * s 3) / 5
  x2 := (2 - 3 * s 0 - s 1 + s 2 - 2 * s 3) / 5
  x3 := (1 + s 0 + 2 * s 1 + 3 * s 2 + 4 * s 3) / 5
  x4 := (-1 + 4 * s 0 + 3 * s 1 + 2 * s 2 + s 3) / 5
  sum_eq := by
    have hC : (4 * s 0 + 3 * s 1 + 2 * s 2 + s 3 - 1) % 5 = 0 := by
      have h2 : 2 * coreSizeOfCharges s
          = ∑ r : Fin 5, (5 * s r * (s r - 1) + 2 * ((r : ℕ) + 1) * s r) := by
        unfold coreSizeOfCharges
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        exact two_mul_boundarySize 5 r (s r)
      have h2mod : (2 * coreSizeOfCharges s) % 5 = 3 := by omega
      rw [h2, Fin.sum_univ_five] at h2mod
      rw [Fin.sum_univ_five] at hs
      simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 5) : ℕ) = 2 from rfl,
        show ((3 : Fin 5) : ℕ) = 3 from rfl,
        show ((4 : Fin 5) : ℕ) = 4 from rfl] at h2mod
      norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h2mod
      have hlin : (2 * s 0 + 4 * s 1 + 6 * s 2 + 8 * s 3 + 10 * s 4) % 5 = 3 := by
        have heq : (5 * s 0 * (s 0 - 1) + 2 * s 0
              + (5 * s 1 * (s 1 - 1) + 4 * s 1)
              + (5 * s 2 * (s 2 - 1) + 6 * s 2)
              + (5 * s 3 * (s 3 - 1) + 8 * s 3)
              + (5 * s 4 * (s 4 - 1) + 10 * s 4))
            = 5 * (s 0 * (s 0 - 1) + s 1 * (s 1 - 1) + s 2 * (s 2 - 1)
                + s 3 * (s 3 - 1) + s 4 * (s 4 - 1) + 2 * s 4)
              + (2 * s 0 + 4 * s 1 + 6 * s 2 + 8 * s 3) := by ring
        rw [heq] at h2mod
        omega
      omega
    have hdvd : ∀ n : ℤ, n % 5 = 0 → 5 * (n / 5) = n := by
      intro n hn
      exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hn)
    have h0 : 5 * ((1 + s 0 - 3 * s 1 - 2 * s 2 - s 3) / 5)
        = 1 + s 0 - 3 * s 1 - 2 * s 2 - s 3 := by
      apply hdvd
      rw [Fin.sum_univ_five] at hs
      omega
    have h1 : 5 * ((2 - 3 * s 0 - s 1 - 4 * s 2 - 2 * s 3) / 5)
        = 2 - 3 * s 0 - s 1 - 4 * s 2 - 2 * s 3 := by
      apply hdvd
      rw [Fin.sum_univ_five] at hs
      omega
    have h2 : 5 * ((2 - 3 * s 0 - s 1 + s 2 - 2 * s 3) / 5)
        = 2 - 3 * s 0 - s 1 + s 2 - 2 * s 3 := by
      apply hdvd
      rw [Fin.sum_univ_five] at hs
      omega
    have h3 : 5 * ((1 + s 0 + 2 * s 1 + 3 * s 2 + 4 * s 3) / 5)
        = 1 + s 0 + 2 * s 1 + 3 * s 2 + 4 * s 3 := by
      apply hdvd
      rw [Fin.sum_univ_five] at hs
      omega
    have h4 : 5 * ((-1 + 4 * s 0 + 3 * s 1 + 2 * s 2 + s 3) / 5)
        = -1 + 4 * s 0 + 3 * s 1 + 2 * s 2 + s 3 := by
      apply hdvd
      omega
    omega

theorem five_mul_latticeOfCharges (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (hcore : coreSizeOfCharges s % 5 = 4) :
    5 * (latticeOfCharges s hs hcore).x0 = 1 + s 0 - 3 * s 1 - 2 * s 2 - s 3 ∧
    5 * (latticeOfCharges s hs hcore).x1 = 2 - 3 * s 0 - s 1 - 4 * s 2 - 2 * s 3 ∧
    5 * (latticeOfCharges s hs hcore).x2 = 2 - 3 * s 0 - s 1 + s 2 - 2 * s 3 ∧
    5 * (latticeOfCharges s hs hcore).x3 = 1 + s 0 + 2 * s 1 + 3 * s 2 + 4 * s 3 ∧
    5 * (latticeOfCharges s hs hcore).x4 = -1 + 4 * s 0 + 3 * s 1 + 2 * s 2 + s 3 := by
  have hC : (4 * s 0 + 3 * s 1 + 2 * s 2 + s 3 - 1) % 5 = 0 := by
    have h2 : 2 * coreSizeOfCharges s
        = ∑ r : Fin 5, (5 * s r * (s r - 1) + 2 * ((r : ℕ) + 1) * s r) := by
      unfold coreSizeOfCharges
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact two_mul_boundarySize 5 r (s r)
    have h2mod : (2 * coreSizeOfCharges s) % 5 = 3 := by omega
    rw [h2, Fin.sum_univ_five] at h2mod
    rw [Fin.sum_univ_five] at hs
    simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 5) : ℕ) = 2 from rfl,
        show ((3 : Fin 5) : ℕ) = 3 from rfl,
        show ((4 : Fin 5) : ℕ) = 4 from rfl] at h2mod
    norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h2mod
    have hlin : (2 * s 0 + 4 * s 1 + 6 * s 2 + 8 * s 3 + 10 * s 4) % 5 = 3 := by
      have heq : (5 * s 0 * (s 0 - 1) + 2 * s 0
            + (5 * s 1 * (s 1 - 1) + 4 * s 1)
            + (5 * s 2 * (s 2 - 1) + 6 * s 2)
            + (5 * s 3 * (s 3 - 1) + 8 * s 3)
            + (5 * s 4 * (s 4 - 1) + 10 * s 4))
          = 5 * (s 0 * (s 0 - 1) + s 1 * (s 1 - 1) + s 2 * (s 2 - 1)
              + s 3 * (s 3 - 1) + s 4 * (s 4 - 1) + 2 * s 4)
            + (2 * s 0 + 4 * s 1 + 6 * s 2 + 8 * s 3) := by ring
      rw [heq] at h2mod
      omega
    omega
  have hdvd : ∀ n : ℤ, n % 5 = 0 → 5 * (n / 5) = n := by
    intro n hn
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hn)
  rw [Fin.sum_univ_five] at hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold latticeOfCharges <;> apply hdvd <;> omega

theorem sVec_latticeOfCharges (s : Fin 5 → ℤ) (hs : ∑ r, s r = 0)
    (hcore : coreSizeOfCharges s % 5 = 4) :
    (latticeOfCharges s hs hcore).sVec = s := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := five_mul_latticeOfCharges s hs hcore
  rw [Fin.sum_univ_five] at hs
  funext r
  fin_cases r <;> simp [sVec] <;> omega

theorem latticeOfCharges_sVec (x : Lattice) :
    ∃ hs hcore, latticeOfCharges x.sVec hs hcore = x := by
  have hs : ∑ r, x.sVec r = 0 := x.sum_sVec
  have hcore : coreSizeOfCharges x.sVec % 5 = 4 := by
    rw [coreSizeOfCharges_sVec]
    omega
  refine ⟨hs, hcore, ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := five_mul_latticeOfCharges x.sVec hs hcore
  have hsum := x.sum_eq
  have e0 : x.sVec 0 = x.x0 + x.x4 := rfl
  have e1 : x.sVec 1 = -x.x0 + x.x1 + x.x4 := rfl
  have e2 : x.sVec 2 = -x.x1 + x.x2 := rfl
  have e3 : x.sVec 3 = -x.x2 + x.x3 - x.x4 := rfl
  have e4 : x.sVec 4 = -x.x3 - x.x4 := rfl
  rw [e0, e1, e2, e3] at h0 h1 h2 h3 h4
  apply Lattice.ext <;> omega

/-- Finite set of lattice points with `Q ≤ d`. -/
noncomputable def latticeFinset (d : ℕ) : Finset Lattice :=
  ((Finset.Icc (-(20 * (d : ℤ) + 20)) (20 * (d : ℤ) + 20) ×ˢ
    Finset.Icc (-(20 * (d : ℤ) + 20)) (20 * (d : ℤ) + 20) ×ˢ
    Finset.Icc (-(20 * (d : ℤ) + 20)) (20 * (d : ℤ) + 20) ×ˢ
    Finset.Icc (-(20 * (d : ℤ) + 20)) (20 * (d : ℤ) + 20) ×ˢ
    Finset.Icc (-(20 * (d : ℤ) + 20)) (20 * (d : ℤ) + 20)).filterMap
    (fun p ↦ if h : p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 = 1
      then some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, h⟩ else none)
    (by
      intro p q b hp hq
      split at hp <;> split at hq
      · have h : (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, by assumption⟩ : Lattice)
            = ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, by assumption⟩ := by
          simp only [Option.mem_def] at hp hq
          exact Option.some.inj (hp.trans hq.symm)
        have h0 := congrArg Lattice.x0 h
        have h1 := congrArg Lattice.x1 h
        have h2 := congrArg Lattice.x2 h
        have h3 := congrArg Lattice.x3 h
        have h4 := congrArg Lattice.x4 h
        simp only [] at h0 h1 h2 h3 h4
        exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
      all_goals simp_all
)).filter
    (fun x ↦ x.Q ≤ d)

theorem mem_latticeFinset {d : ℕ} {x : Lattice} :
    x ∈ latticeFinset d ↔ x.Q ≤ (d : ℤ) := by
  unfold latticeFinset
  simp only [Finset.mem_filter, Finset.mem_filterMap, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · rintro ⟨-, hQ⟩
    exact hQ
  · intro hQ
    have hb := x.abs_coord_le
    have hb0 := abs_le.mp hb.1
    have hb1 := abs_le.mp hb.2.1
    have hb2 := abs_le.mp hb.2.2.1
    have hb3 := abs_le.mp hb.2.2.2.1
    have hb4 := abs_le.mp hb.2.2.2.2
    have hQnn := x.Q_nonneg
    refine ⟨⟨(x.x0, x.x1, x.x2, x.x3, x.x4),
      ⟨⟨by linarith [hb0.1, hQ], by linarith [hb0.2, hQ]⟩,
        ⟨by linarith [hb1.1, hQ], by linarith [hb1.2, hQ]⟩,
        ⟨by linarith [hb2.1, hQ], by linarith [hb2.2, hQ]⟩,
        ⟨by linarith [hb3.1, hQ], by linarith [hb3.2, hQ]⟩,
        ⟨by linarith [hb4.1, hQ], by linarith [hb4.2, hQ]⟩⟩, ?_⟩, hQ⟩
    simp only [x.sum_eq, dif_pos]


end Lattice

end Opac005
