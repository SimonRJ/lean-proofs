module

public import Mathlib.Tactic

@[expose] public section

/-!
# Face masks

Faces of the explicit complex on `Fin 16` are encoded as natural-number
bitmasks (bit `v` set iff vertex `v` is in the face) for the finite
certificate checks in `Stanley06/Certificate.lean`.
-/

namespace Stanley06

/-- Bitmask of a face of `Fin 16`: bit `v` is set iff `v ∈ σ`. -/
def mask (σ : Finset (Fin 16)) : ℕ := Nat.ofBits (fun v => decide (v ∈ σ))

theorem testBit_mask (σ : Finset (Fin 16)) (v : Fin 16) :
    (mask σ).testBit v.val = decide (v ∈ σ) := by
  simp [mask, Nat.testBit_ofBits_lt _ _ v.isLt]

theorem mask_injective : Function.Injective mask := by
  intro σ τ h
  ext v
  have := congrArg (fun m => m.testBit v.val) h
  simpa [testBit_mask] using this

theorem mask_empty : mask ∅ = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  by_cases hi16 : i < 16
  · rw [testBit_mask ∅ ⟨i, hi16⟩] at hi
    simp at hi
  · have : (mask ∅).testBit i = false := by
      simp [mask, Nat.testBit_ofBits_ge _ _ (by omega : 16 ≤ i)]
    rw [this] at hi
    exact Bool.false_ne_true hi

theorem mask_insert_xor {v : Fin 16} {σ : Finset (Fin 16)} (hv : v ∉ σ) :
    mask (insert v σ) = mask σ ^^^ 2 ^ v.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 16
  · have h1 := testBit_mask (insert v σ) ⟨i, hi⟩
    have h2 := testBit_mask σ ⟨i, hi⟩
    rw [h1, h2]
    by_cases hiv : i = v.val
    · subst hiv
      simp [hv]
    · rw [Nat.testBit_two_pow_of_ne (Ne.symm hiv)]
      simp [Finset.mem_insert, Fin.ext_iff, hiv]
  · have h1 : (mask (insert v σ)).testBit i = false := by
      simp [mask, Nat.testBit_ofBits_ge _ _ (by omega : 16 ≤ i)]
    have h2 : (mask σ).testBit i = false := by
      simp [mask, Nat.testBit_ofBits_ge _ _ (by omega : 16 ≤ i)]
    have h3 : (2 ^ v.val).testBit i = false :=
      Nat.testBit_two_pow_of_ne (by omega)
    rw [h1, h2, h3]
    rfl

theorem mask_xor_erase {v : Fin 16} {σ : Finset (Fin 16)} (hv : v ∈ σ) :
    mask σ ^^^ 2 ^ v.val = mask (σ.erase v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 16
  · have h1 := testBit_mask σ ⟨i, hi⟩
    have h2 := testBit_mask (σ.erase v) ⟨i, hi⟩
    rw [h1, h2]
    by_cases hiv : i = v.val
    · subst hiv
      simp [hv]
    · rw [Nat.testBit_two_pow_of_ne (Ne.symm hiv)]
      simp [Finset.mem_erase, Fin.ext_iff, hiv]
  · have h1 : (mask σ).testBit i = false := by
      simp [mask, Nat.testBit_ofBits_ge _ _ (by omega : 16 ≤ i)]
    have h2 : (mask (σ.erase v)).testBit i = false := by
      simp [mask, Nat.testBit_ofBits_ge _ _ (by omega : 16 ≤ i)]
    have h3 : (2 ^ v.val).testBit i = false :=
      Nat.testBit_two_pow_of_ne (by omega)
    rw [h1, h2, h3]
    rfl


end Stanley06
