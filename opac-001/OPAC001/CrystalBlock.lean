/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Crystal moves keep adjacent two-factor strings

For two adjacent factors `P, P + 1` of the signature rule, the pluses at the end of factor `P`
cancel the minuses at the start of factor `P + 1` locally: `min (c P) (r (P+1) − c (P+1))` of
them. A move along the global string (`cmove`) never changes this number. So it never moves the
pair `(c P, c (P+1))` out of its own string in `B(r P) ⊗ B(r (P+1))`. This is what lets the
crystal rule run on a union of such strings (`OPAC001.GlaisherStar`).
-/
import OPAC001.Crystal

namespace OPAC001

/-- Below level `i`, a move at level `i + n` is a move at level `i`. -/
theorem cmove_prefix (r : ℕ → ℕ) :
    ∀ (n i : ℕ) (c : ℕ → ℕ) (K : ℕ), (∀ j < i + n, c j ≤ r j) →
      K ≤ (scan r c (i + n)).1 + (scan r c (i + n)).2 →
      ∃ k, k ≤ (scan r c i).1 + (scan r c i).2 ∧ ∀ x < i, cmove r (i + n) c K x = cmove r i c k x
  | 0, i, c, K, _, hK => ⟨K, hK, fun _ _ => rfl⟩
  | n + 1, i, c, K, hc, hK => by
    have hci : c (i + n) ≤ r (i + n) := hc (i + n) (by omega)
    obtain ⟨hkp, -⟩ := sstep_move (scan r c (i + n)).1 (scan r c (i + n)).2 (r (i + n) - c (i + n))
      (c (i + n)) K (by simpa only [scan_succ] using hK)
    obtain ⟨k, hk, hagree⟩ := cmove_prefix r n i c _ (fun j hj => hc j (by omega)) hkp
    refine ⟨k, hk, fun x hx => ?_⟩
    rw [show i + (n + 1) = (i + n) + 1 by ring, cmove_succ, Function.update_of_ne (by omega)]
    exact hagree x hx

/-- The two-level computation. -/
theorem cmove_block2 (r c : ℕ → ℕ) (P K : ℕ) (hc : ∀ j < P + 2, c j ≤ r j)
    (hK : K ≤ (scan r c (P + 2)).1 + (scan r c (P + 2)).2) :
    min (cmove r (P + 2) c K P) (r (P + 1) - cmove r (P + 2) c K (P + 1)) =
      min (c P) (r (P + 1) - c (P + 1)) := by
  have h1 := hc P (by omega)
  have h2 := hc (P + 1) (by omega)
  rw [show P + 2 = (P + 1) + 1 by ring, cmove_succ, Function.update_self,
    Function.update_of_ne (by omega), cmove_succ, Function.update_self]
  rw [show P + 2 = (P + 1) + 1 by ring, scan_succ, scan_succ] at hK
  rw [scan_succ]
  simp only [sstep] at hK ⊢
  generalize (scan r c P).1 = E0 at hK ⊢
  generalize (scan r c P).2 = F0 at hK ⊢
  omega

/-- **Adjacent factors keep their local cancellation.** -/
theorem cmove_block (r c : ℕ → ℕ) {d P K : ℕ} (hP : P + 2 ≤ d) (hc : ∀ j < d, c j ≤ r j)
    (hK : K ≤ (scan r c d).1 + (scan r c d).2) :
    min (cmove r d c K P) (r (P + 1) - cmove r d c K (P + 1)) =
      min (c P) (r (P + 1) - c (P + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = (P + 2) + n := ⟨d - (P + 2), by omega⟩
  obtain ⟨k, hk, hagree⟩ := cmove_prefix r n (P + 2) c K hc hK
  rw [hagree P (by omega), hagree (P + 1) (by omega)]
  exact cmove_block2 r c P k (fun j hj => hc j (by omega)) hk

end OPAC001
