/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Term-by-term cancellation behind Dyson's mod 5 conjecture

Garvan (*A new approach to the Dyson rank conjectures*, arXiv:2012.06676, Theorem 2.4) proved two
Hecke–Rogers identities for the rank generating function `R(z; q)`:

* (2.18) `(zq)∞ (z⁻¹q)∞ (q)∞ R(z; q) = H₁₈(z; q)`,
* (2.20) `(1 + z)(z²q)∞ (z⁻²q)∞ (q)∞ R(z; q) = H₂₀(z; q)`,

where (with `E_A = (n² − 3j² + n − j)/2`, `E_B = (n² − 3j² + n + j)/2`)

* `2 H₁₈ = Σ_{n ≥ 0} [ Σ_{0 ≤ j ≤ n/2} (−1)^{n+j} (z^{n−3j} + z^{3j−n}) q^{E_A}
                        + Σ_{1 ≤ j ≤ n/2} (−1)^{n+j} (z^{n−3j+1} + z^{3j−n−1}) q^{E_B} ]`,
* `H₂₀ = Σ_{n ≥ 0} Σ_{|j| ≤ n/2} (−1)^{n+j} (z^{n+1} + z^{−n}) q^{E_A}`.

At a primitive fifth root of unity ζ the triple product gives
`(ζq)∞(ζ⁻¹q)∞(q)∞ = J₂₅,₁₀ + q(ζ² + ζ³) J₂₅,₅` and the same with ζ², so
`(1 + ζ) H₁₈ − H₂₀ = (1 + ζ)(ζ² + ζ³ − ζ − ζ⁴) q J₂₅,₅ R(ζ; q)`, and Dyson's mod 5 conjecture is
equivalent to the vanishing of the exponent-`≡ 0 (mod 5)` part of `(1 + ζ) H₁₈ − H₂₀`
(`research/RESEARCH.md` §33).

**This file proves that vanishing, term by term and already in `ℤ[z]/(z⁵ − 1)`**
(`hecke_orbit_cancel`): for every `e ≡ 0 (mod 5)` the coefficient of `q^e` in
`(1 + z) · 2H₁₈ − 2H₂₀` is zero. The lattice points pair off under the involutions
`ψ (n, j) = (2n − 3j, n − 2j)` (first sum of `H₁₈` and `j ≥ 0` part of `H₂₀`) and
`φ (n, j) = (2n − 3j + 1, n − 2j + 1)` (second sum and `j < 0` part), and each orbit's
contribution cancels (a finite check over residues mod 10).

The identities (2.18), (2.20) themselves are not formalised here; they are published results.
-/
import Mathlib

namespace OPAC001.HeckeOrbit

open Finset

/-- `ℤ[z]/(z⁵ − 1)`: the coefficient of `z^r` for `r : ZMod 5`. -/
abbrev W := ZMod 5 → ℤ

/-- The monomial `z^r`. -/
def mono5 (r : ZMod 5) : W := Pi.single r 1

/-- The monomial `z^a`. -/
def mono (a : ℤ) : W := mono5 (a : ZMod 5)

/-- `(−1)^k`, through `k mod 2`. -/
def sgn2 (r : ZMod 2) : ℤ := if r = 0 then 1 else -1

/-- `(−1)^k`. -/
def sgn (k : ℤ) : ℤ := sgn2 (k : ZMod 2)

/-- Multiplication by `1 + z`. -/
def onePlusZ : W →+ W where
  toFun X := fun r => X r + X (r - 1)
  map_zero' := by ext; simp
  map_add' X Y := by ext r; simp only [Pi.add_apply]; ring

theorem onePlusZ_mono (a : ℤ) : onePlusZ (mono a) = mono a + mono (a + 1) := by
  ext r
  simp only [onePlusZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, mono, mono5,
    Pi.single_apply]
  congr 1
  push_cast
  by_cases h : r = (a : ZMod 5) + 1
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (by rw [← h']; ring)

/-! ### The lattice regions -/

/-- `2 E_A`. -/
def eA (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - 3 * p.2 ^ 2 + p.1 - p.2

/-- `2 E_B`. -/
def eB (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - 3 * p.2 ^ 2 + p.1 + p.2

/-- A box containing every relevant lattice point of exponent `e`. -/
def box (e : ℕ) : Finset (ℤ × ℤ) := Icc (-(8 * (e : ℤ) + 8)) (8 * e + 8) ×ˢ Icc (-(8 * (e : ℤ) + 8)) (8 * e + 8)

/-- Points `0 ≤ j ≤ n/2` with `E_A = e`. -/
def regA (e : ℕ) : Finset (ℤ × ℤ) := (box e).filter fun p => 0 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eA p = 2 * e

/-- Points `1 ≤ j ≤ n/2` with `E_B = e`. -/
def regB (e : ℕ) : Finset (ℤ × ℤ) := (box e).filter fun p => 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eB p = 2 * e

/-- Points `|j| ≤ n/2` with `E_A = e` (the range of `H₂₀`). -/
def reg20 (e : ℕ) : Finset (ℤ × ℤ) := (box e).filter fun p => 2 * |p.2| ≤ p.1 ∧ eA p = 2 * e

theorem bound_A {n j : ℤ} {e : ℕ} (h0 : 0 ≤ j) (h1 : 2 * j ≤ n) (he : eA (n, j) = 2 * e) :
    n ≤ 8 * e + 8 := by
  simp only [eA] at he
  have h4 : 4 * j ^ 2 ≤ n ^ 2 := by nlinarith
  nlinarith

theorem bound_B {n j : ℤ} {e : ℕ} (h0 : 1 ≤ j) (h1 : 2 * j ≤ n) (he : eB (n, j) = 2 * e) :
    n ≤ 8 * e + 8 := by
  simp only [eB] at he
  have h4 : 4 * j ^ 2 ≤ n ^ 2 := by nlinarith
  nlinarith

theorem mem_regA {e : ℕ} {p : ℤ × ℤ} :
    p ∈ regA e ↔ 0 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eA p = 2 * e := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    have hb := bound_A (n := p.1) (j := p.2) h.1 h.2.1 h.2.2
    refine mem_filter.2 ⟨?_, h⟩
    simp only [box, mem_product, mem_Icc]
    omega

theorem mem_regB {e : ℕ} {p : ℤ × ℤ} :
    p ∈ regB e ↔ 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eB p = 2 * e := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    have hb := bound_B (n := p.1) (j := p.2) h.1 h.2.1 h.2.2
    refine mem_filter.2 ⟨?_, h⟩
    simp only [box, mem_product, mem_Icc]
    omega

/-! ### The coefficients of `q^e` -/

/-- `[q^e] 2H₁₈`, in `ℤ[z]/(z⁵ − 1)`. -/
def c18 (e : ℕ) : W :=
  (∑ p ∈ regA e, sgn (p.1 + p.2) • (mono (p.1 - 3 * p.2) + mono (3 * p.2 - p.1))) +
  ∑ p ∈ regB e, sgn (p.1 + p.2) • (mono (p.1 - 3 * p.2 + 1) + mono (3 * p.2 - p.1 - 1))

/-- `[q^e] H₂₀`, in `ℤ[z]/(z⁵ − 1)`. -/
def c20 (e : ℕ) : W := ∑ p ∈ reg20 e, sgn (p.1 + p.2) • (mono (p.1 + 1) + mono (-p.1))

/-- `H₂₀` splits into its `j ≥ 0` part (region A) and its `j < 0` part (region B, `j ↦ −j`). -/
theorem c20_split (e : ℕ) :
    c20 e = (∑ p ∈ regA e, sgn (p.1 + p.2) • (mono (p.1 + 1) + mono (-p.1))) +
      ∑ p ∈ regB e, sgn (p.1 + p.2) • (mono (p.1 + 1) + mono (-p.1)) := by
  unfold c20
  rw [← sum_filter_add_sum_filter_not (reg20 e) (fun p => 0 ≤ p.2)]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, reg20, mem_regA]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, h3⟩
      exact ⟨h3, by rw [abs_of_nonneg h3] at h1; exact h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      have hb := bound_A (n := p.1) (j := p.2) h1 h2 h3
      refine ⟨⟨?_, by rw [abs_of_nonneg h1]; exact h2, h3⟩, h1⟩
      simp only [box, mem_product, mem_Icc]; omega
  · refine sum_nbij' (fun p => (p.1, -p.2)) (fun p => (p.1, -p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, reg20, not_le] at hp
      obtain ⟨⟨_, h1, h2⟩, h3⟩ := hp
      rw [abs_of_neg h3] at h1
      refine mem_regB.2 ⟨by simp; omega, by simp; omega, ?_⟩
      simp only [eA, eB] at h2 ⊢; linarith
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_regB.1 hp
      have hb := bound_B (n := p.1) (j := p.2) h1 h2 h3
      simp only [mem_filter, reg20, not_le, box, mem_product, mem_Icc]
      refine ⟨⟨by simp; omega, ?_, ?_⟩, by simp; omega⟩
      · rw [abs_of_neg (by simp; omega)]; simp; omega
      · simp only [eA, eB] at h3 ⊢; linarith
    · intro p _; simp
    · intro p _; simp
    · intro p _
      simp only
      congr 1
      unfold sgn
      congr 1
      have : ((p.1 + p.2 : ℤ) : ZMod 2) - ((p.1 + -p.2 : ℤ) : ZMod 2) = 2 * (p.2 : ZMod 2) := by
        push_cast; ring
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this

/-! ### Orbit contributions -/

/-- Contribution of an A-point to `(1 + z)·2H₁₈ − 2H₂₀`. -/
def cA (n j : ℤ) : W :=
  sgn (n + j) • (mono (n - 3 * j) + mono (n - 3 * j + 1) + mono (3 * j - n) + mono (3 * j - n + 1)
    - 2 • (mono (n + 1) + mono (-n)))

/-- Contribution of a B-point. -/
def cB (n j : ℤ) : W :=
  sgn (n + j) • (mono (n - 3 * j + 1) + mono (n - 3 * j + 2) + mono (3 * j - n - 1) +
    mono (3 * j - n) - 2 • (mono (n + 1) + mono (-n)))

/-- The same contributions, through residues mod 10. -/
def c5 (x : ZMod 10) : ZMod 5 := ZMod.cast x
def c2 (x : ZMod 10) : ZMod 2 := ZMod.cast x

def cA10 (x y : ZMod 10) : W :=
  sgn2 (c2 (x + y)) • (mono5 (c5 x - 3 * c5 y) + mono5 (c5 x - 3 * c5 y + 1) +
    mono5 (3 * c5 y - c5 x) + mono5 (3 * c5 y - c5 x + 1) -
    2 • (mono5 (c5 x + 1) + mono5 (-c5 x)))

def cB10 (x y : ZMod 10) : W :=
  sgn2 (c2 (x + y)) • (mono5 (c5 x - 3 * c5 y + 1) + mono5 (c5 x - 3 * c5 y + 2) +
    mono5 (3 * c5 y - c5 x - 1) + mono5 (3 * c5 y - c5 x) -
    2 • (mono5 (c5 x + 1) + mono5 (-c5 x)))

theorem c5_int (k : ℤ) : c5 (k : ZMod 10) = (k : ZMod 5) :=
  ZMod.cast_intCast (show 5 ∣ 10 by norm_num) k

theorem c2_int (k : ℤ) : c2 (k : ZMod 10) = (k : ZMod 2) :=
  ZMod.cast_intCast (show 2 ∣ 10 by norm_num) k

theorem cA_eq (n j : ℤ) : cA n j = cA10 (n : ZMod 10) (j : ZMod 10) := by
  unfold cA cA10 sgn mono
  rw [← Int.cast_add, c2_int, c5_int, c5_int]
  push_cast; rfl

theorem cB_eq (n j : ℤ) : cB n j = cB10 (n : ZMod 10) (j : ZMod 10) := by
  unfold cB cB10 sgn mono
  rw [← Int.cast_add, c2_int, c5_int, c5_int]
  push_cast; rfl

/-- The finite check: an orbit of `ψ` with exponent `≡ 0 (mod 5)` contributes nothing. -/
theorem orbitA10 : ∀ x y : ZMod 10,
    (c5 x) ^ 2 - 3 * (c5 y) ^ 2 + c5 x - c5 y = 0 →
      cA10 x y + cA10 (2 * x - 3 * y) (x - 2 * y) = 0 := by
  decide +kernel

/-- The finite check for `φ`. -/
theorem orbitB10 : ∀ x y : ZMod 10,
    (c5 x) ^ 2 - 3 * (c5 y) ^ 2 + c5 x + c5 y = 0 →
      cB10 x y + cB10 (2 * x - 3 * y + 1) (x - 2 * y + 1) = 0 := by
  decide +kernel

theorem five_dvd_cast {k : ℤ} (h : (5 : ℤ) ∣ k) : (k : ZMod 5) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd k 5).2 (by exact_mod_cast h)

theorem orbitA {n j : ℤ} {e : ℕ} (he : eA (n, j) = 2 * e) (h5 : 5 ∣ e) :
    cA n j + cA (2 * n - 3 * j) (n - 2 * j) = 0 := by
  rw [cA_eq, cA_eq]
  push_cast
  apply orbitA10
  rw [c5_int, c5_int]
  have : ((eA (n, j) : ℤ) : ZMod 5) = 0 := by
    rw [he]; apply five_dvd_cast; obtain ⟨t, ht⟩ := h5; exact ⟨2 * t, by rw [ht]; push_cast; ring⟩
  simp only [eA] at this; push_cast at this; linear_combination this

theorem orbitB {n j : ℤ} {e : ℕ} (he : eB (n, j) = 2 * e) (h5 : 5 ∣ e) :
    cB n j + cB (2 * n - 3 * j + 1) (n - 2 * j + 1) = 0 := by
  rw [cB_eq, cB_eq]
  push_cast
  apply orbitB10
  rw [c5_int, c5_int]
  have : ((eB (n, j) : ℤ) : ZMod 5) = 0 := by
    rw [he]; apply five_dvd_cast; obtain ⟨t, ht⟩ := h5; exact ⟨2 * t, by rw [ht]; push_cast; ring⟩
  simp only [eB] at this; push_cast at this; linear_combination this

/-- An element of `W` with `X + X = 0` is zero. -/
theorem eq_zero_of_add_self {X : W} (h : X + X = 0) : X = 0 := by
  ext r; have := congrFun h r; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega

theorem sumA_zero {e : ℕ} (h5 : 5 ∣ e) : ∑ p ∈ regA e, cA p.1 p.2 = 0 := by
  refine sum_involution (fun p _ => (2 * p.1 - 3 * p.2, p.1 - 2 * p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    exact orbitA (mem_regA.1 hp).2.2 h5
  · intro p hp hne heq
    apply hne
    have h := orbitA (mem_regA.1 hp).2.2 h5
    have heq' : (2 * p.1 - 3 * p.2, p.1 - 2 * p.2) = p := heq
    rw [show 2 * p.1 - 3 * p.2 = p.1 from congrArg Prod.fst heq',
      show p.1 - 2 * p.2 = p.2 from congrArg Prod.snd heq'] at h
    exact eq_zero_of_add_self h
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_regA.1 hp
    refine mem_regA.2 ⟨by simp; omega, by simp; omega, ?_⟩
    simp only [eA] at h3 ⊢; linear_combination h3
  · intro p _; ext <;> simp <;> ring

theorem sumB_zero {e : ℕ} (h5 : 5 ∣ e) : ∑ p ∈ regB e, cB p.1 p.2 = 0 := by
  refine sum_involution (fun p _ => (2 * p.1 - 3 * p.2 + 1, p.1 - 2 * p.2 + 1)) ?_ ?_ ?_ ?_
  · intro p hp
    exact orbitB (mem_regB.1 hp).2.2 h5
  · intro p hp hne heq
    apply hne
    have h := orbitB (mem_regB.1 hp).2.2 h5
    have heq' : (2 * p.1 - 3 * p.2 + 1, p.1 - 2 * p.2 + 1) = p := heq
    rw [show 2 * p.1 - 3 * p.2 + 1 = p.1 from congrArg Prod.fst heq',
      show p.1 - 2 * p.2 + 1 = p.2 from congrArg Prod.snd heq'] at h
    exact eq_zero_of_add_self h
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_regB.1 hp
    refine mem_regB.2 ⟨by simp; omega, by simp; omega, ?_⟩
    simp only [eB] at h3 ⊢; linear_combination h3
  · intro p _; ext <;> simp <;> ring

/-- **Term-by-term cancellation.** For every `e ≡ 0 (mod 5)`, the coefficient of `q^e` in
`(1 + z) · 2H₁₈ − 2H₂₀` vanishes in `ℤ[z]/(z⁵ − 1)`. -/
theorem hecke_orbit_cancel (e : ℕ) (h5 : 5 ∣ e) : onePlusZ (c18 e) - 2 • c20 e = 0 := by
  have hA := sumA_zero h5
  have hB := sumB_zero h5
  rw [c20_split]
  unfold c18
  simp only [map_add, map_sum, map_zsmul, onePlusZ_mono]
  unfold cA at hA; unfold cB at hB
  have key : ∀ (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (g : ℤ × ℤ → W),
      ∑ x ∈ s, f x • (2 : ℕ) • g x = (2 : ℕ) • ∑ x ∈ s, f x • g x := by
    intro s f g; rw [smul_sum]; exact sum_congr rfl fun x _ => smul_comm _ _ _
  simp only [smul_sub, sum_sub_distrib, smul_add, sum_add_distrib, key] at hA hB ⊢
  have e1 : ∀ p : ℤ × ℤ, mono (p.1 - 3 * p.2 + 1 + 1) = mono (p.1 - 3 * p.2 + 2) := fun p => by
    ring_nf
  have e2 : ∀ p : ℤ × ℤ, mono (3 * p.2 - p.1 - 1 + 1) = mono (3 * p.2 - p.1) := fun p => by
    ring_nf
  simp only [e1, e2]
  linear_combination hA + hB

end OPAC001.HeckeOrbit
