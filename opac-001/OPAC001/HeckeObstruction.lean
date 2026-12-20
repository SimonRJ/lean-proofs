/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Why the Hecke–Rogers proof of Dyson mod 5 is not bijective

In `ℤ[z]/(z⁵ − 1)` write `u_k = 1 − z^k` and `v_k = z^{2k} − z^{4k}`. Pairing `m ↔ 1 − m` in
`j(z^k; q)` leaves, in exponents `≡ 0 (mod 5)`, `u_k · S₀ · (n ≡ 0 part) + v_k · S₂ · (n ≡ 4 part)`.
So any `ℤ[z]/(z⁵ − 1)`-combination `Σ α_k F_k` of the four families that removes the `n ≡ 0`
rank counts (`Σ α_k u_k = 0`) multiplies the `n ≡ 4` counts by `Σ α_k v_k`, which always lies in
the ideal `(P)`, `P = z² + 2z³ − 2z⁴ − 1` (`coeff_mem`). Since `1 − z ∉ (P)` (`not_dvd`),
the equidistribution `(1 − z) X = 0` can only be reached from `P X = 0` by cancelling a factor
(a division by 5); no such combination gives it directly.
-/
import Mathlib

namespace OPAC001.HeckeObstruction

/-- Multiplication in `ℤ[z]/(z⁵ − 1)` on coefficient vectors. -/
def mul (a b : Fin 5 → ℤ) : Fin 5 → ℤ := fun i =>
  ∑ j : Fin 5, a j * b (i - j)

def P : Fin 5 → ℤ := ![-1, 0, 1, 2, -2]
def u1 : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
def u2 : Fin 5 → ℤ := ![1, 0, -1, 0, 0]
def u3 : Fin 5 → ℤ := ![1, 0, 0, -1, 0]
def u4 : Fin 5 → ℤ := ![1, 0, 0, 0, -1]
def v1 : Fin 5 → ℤ := ![0, 0, 1, 0, -1]
def v2 : Fin 5 → ℤ := ![0, 0, 0, -1, 1]
def v3 : Fin 5 → ℤ := ![0, 1, -1, 0, 0]
def v4 : Fin 5 → ℤ := ![0, -1, 0, 1, 0]
def z3 : Fin 5 → ℤ := ![0, 0, 0, 1, 0]

theorem mul_apply (a b : Fin 5 → ℤ) (i : Fin 5) :
    mul a b i = a 0 * b (i - 0) + a 1 * b (i - 1) + a 2 * b (i - 2) + a 3 * b (i - 3) +
      a 4 * b (i - 4) := by
  unfold mul; rw [Fin.sum_univ_five]

/-- **The eliminated coefficient lies in `(P)`.** -/
theorem coeff_mem (α β γ δ : Fin 5 → ℤ)
    (h : mul α u1 + mul β u2 + mul γ u3 + mul δ u4 = 0) :
    mul α v1 + mul β v2 + mul γ v3 + mul δ v4 = mul (mul z3 γ - β) P := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3; have h4 := congrFun h 4
  simp only [Pi.add_apply, Pi.zero_apply, mul_apply] at h0 h1 h2 h3 h4
  funext i
  fin_cases i <;>
  simp only [Pi.add_apply, Pi.sub_apply, mul_apply] <;>
  simp (config := {decide := true}) [u1, u2, u3, u4, v1, v2, v3, v4, P, z3, show (-1 : Fin 5) = 4 from rfl,
    show (-2 : Fin 5) = 3 from rfl, show (-3 : Fin 5) = 2 from rfl, show (-4 : Fin 5) = 1 from rfl] at h0 h1 h2 h3 h4 ⊢ <;>
  linarith

/-- **`1 − z` is not a multiple of `P`.** -/
theorem not_dvd : ¬ ∃ c : Fin 5 → ℤ, mul c P = u1 := by
  rintro ⟨c, hc⟩
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
  have h3 := congrFun hc 3; have h4 := congrFun hc 4
  simp only [mul_apply] at h0 h1 h2 h3 h4
  simp (config := {decide := true}) [P, u1] at h0 h1 h2 h3 h4
  omega

/-- **A single division by 5 suffices**: `(−z + 2z² − z³) · P = 5 (1 − z)`. -/
theorem five_mul : mul ![0, -1, 2, -1, 0] P = fun i => 5 * u1 i := by
  funext i
  fin_cases i <;> simp only [mul_apply] <;>
  simp (config := {decide := true}) [P, u1, show (-1 : Fin 5) = 4 from rfl,
    show (-2 : Fin 5) = 3 from rfl, show (-3 : Fin 5) = 2 from rfl, show (-4 : Fin 5) = 1 from rfl]

end OPAC001.HeckeObstruction
