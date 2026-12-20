/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Inert quotient coordinates for the `m = 7` starPerm residual

The `m = 7` version of `InertFive.lean`. The bump lemmas there (`rr_bump`, `cc_bump`,
`inBlock_bump`, `crystalAtO_bump`, `gE0_bump`, `gMs_bump`) hold for every `m` and are reused.
Specific to `m = 7`: the canonical-key thresholds of the two tables (10 for doubling, 15 for
tripling), the kernel checks that a lower Glaisher index with block quotient at least one is
always cycled (`cycled72`, `cycled73`), the residual predicate `Res7`, and the whole-region
theorem `res7_region`.
-/
import OPAC001.InertFive
import OPAC001.TopCycleSeven

namespace OPAC001
namespace InertSeven

open InertFive

/-! ### Canonical-key stabilisation for the two `m = 7` tables -/

theorem cm72_add (M : ℕ) (hM : 10 ≤ M) (e : ℕ × ℕ × ℕ) :
    sTable72.CM (M + 7) e ↔ sTable72.CM M e := by
  show CMt 7 2 (if 10 ≤ M + 7 then 10 + (M + 7 - 10) % 7 else M + 7) e ↔
    CMt 7 2 (if 10 ≤ M then 10 + (M - 10) % 7 else M) e
  rw [if_pos (by omega), if_pos hM, show (M + 7 - 10) % 7 = (M - 10) % 7 by omega]

theorem cm73_add (M : ℕ) (hM : 15 ≤ M) (e : ℕ × ℕ × ℕ) :
    sTable73.CM (M + 7) e ↔ sTable73.CM M e := by
  show CMt 7 3 (if 15 ≤ M + 7 then 15 + (M + 7 - 15) % 7 else M + 7) e ↔
    CMt 7 3 (if 15 ≤ M then 15 + (M - 15) % 7 else M) e
  rw [if_pos (by omega), if_pos hM, show (M + 7 - 15) % 7 = (M - 15) % 7 by omega]

/-! ### Frozen lower coordinates -/

theorem cycled72_t1 : ∀ rp < 6, ∀ rq < 6, ∀ cp ≤ rp, ∀ cq ≤ rq,
    sTable72.CM (7 * 1 + rp + 2 * rq) (rq, cp, cq) := by decide +kernel

theorem cycled72_t2 : ∀ rp < 6, ∀ rq < 6, ∀ cp ≤ rp, ∀ cq ≤ rq,
    sTable72.CM (7 * 2 + rp + 2 * rq) (rq, cp, cq) := by decide +kernel

theorem cycled73_t1 : ∀ rp < 6, ∀ rq < 6, ∀ cp ≤ rp, ∀ cq ≤ rq,
    sTable73.CM (7 * 1 + rp + 3 * rq) (rq, cp, cq) := by decide +kernel

theorem cycled73_t2 : ∀ rp < 6, ∀ rq < 6, ∀ cp ≤ rp, ∀ cq ≤ rq,
    sTable73.CM (7 * 2 + rp + 3 * rq) (rq, cp, cq) := by decide +kernel

theorem cycled73_t3 : ∀ rp < 6, ∀ rq < 6, ∀ cp ≤ rp, ∀ cq ≤ rq,
    sTable73.CM (7 * 3 + rp + 3 * rq) (rq, cp, cq) := by decide +kernel

/-- **Frozen lower coordinate (doubling, `m = 7`).** -/
theorem cycled72 {t rp rq cp cq : ℕ} (ht : 1 ≤ t) (hrp : rp < 6) (hrq : rq < 6) (hcp : cp ≤ rp)
    (hcq : cq ≤ rq) : sTable72.CM (7 * t + rp + 2 * rq) (rq, cp, cq) := by
  induction t, ht using Nat.le_induction with
  | base => exact cycled72_t1 rp hrp rq hrq cp hcp cq hcq
  | succ t ht ih =>
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact cycled72_t2 rp hrp rq hrq cp hcp cq hcq
    · rw [show 7 * (t + 1) + rp + 2 * rq = (7 * t + rp + 2 * rq) + 7 by ring]
      exact (cm72_add _ (by omega) _).2 ih

/-- **Frozen lower coordinate (tripling, `m = 7`).** -/
theorem cycled73 {t rp rq cp cq : ℕ} (ht : 1 ≤ t) (hrp : rp < 6) (hrq : rq < 6) (hcp : cp ≤ rp)
    (hcq : cq ≤ rq) : sTable73.CM (7 * t + rp + 3 * rq) (rq, cp, cq) := by
  induction t, ht using Nat.le_induction with
  | base => exact cycled73_t1 rp hrp rq hrq cp hcp cq hcq
  | succ t ht ih =>
    rcases Nat.lt_or_ge t 3 with h | h
    · rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
      · exact cycled73_t2 rp hrp rq hrq cp hcp cq hcq
      · exact cycled73_t3 rp hrp rq hrq cp hcp cq hcq
    · rw [show 7 * (t + 1) + rp + 3 * rq = (7 * t + rp + 3 * rq) + 7 by ring]
      exact (cm73_add _ (by omega) _).2 ih

/-! ### The residual predicate -/

/-- The data-level conditions under which the `m = 7` starPerm leaves a partition fixed. -/
def Res7 (d : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ i < d, ¬ InBlock 7 (a i + b i) (a i)) ∧
  (∀ q, cand2 d q → ¬ sTable72.CM (gMs 7 2 (sz a b) q) (gE0 7 2 a b q)) ∧
  (∀ q, cand3 d q → ¬ sTable73.CM (gMs 7 3 (sz a b) q) (gE0 7 3 a b q)) ∧
  ¬ CrystalAtO starOrder 7 d a b

/-- **Inert extension (`m = 7`).** -/
theorem res7_bump_iff {d j : ℕ} {a b : ℕ → ℕ} (h2 : ∀ q, cand2 d q → q ≠ j)
    (h3 : ∀ q, cand3 d q → q ≠ j) : Res7 d (bump 7 j a) b ↔ Res7 d a b := by
  have h7 : (0 : ℕ) < 7 := by norm_num
  unfold Res7
  refine and_congr (forall₂_congr fun k _ => not_congr (inBlock_bump h7 j a b k)) ?_
  refine and_congr (forall_congr' fun q => imp_congr_right fun hq => ?_) ?_
  · rw [gMs_bump, gE0_bump h7, if_neg (h2 q hq), add_zero]
  refine and_congr (forall_congr' fun q => imp_congr_right fun hq => ?_) ?_
  · rw [gMs_bump, gE0_bump h7, if_neg (h3 q hq), add_zero]
  · exact not_congr (crystalAtO_bump starOrder h7 d j a b)

theorem blockfixed_decomp7 {s x : ℕ} (h : ¬ InBlock 7 s x) (hx : x ≤ s) :
    s % 7 < 6 ∧ 7 * (s / 7) ≤ x ∧ x - 7 * (s / 7) ≤ s % 7 := by
  unfold InBlock at h; omega

/-- **Frozen lower coordinate, doubling (`m = 7`).** -/
theorem frozen72 {d p : ℕ} {a b : ℕ → ℕ} (h : Res7 d a b) (hp : cand2 d p) : sz a b p < 7 := by
  by_contra hs
  have hlt : p < d ∧ pq 2 p < d := by unfold cand2 at hp; unfold pq; omega
  obtain ⟨r1, l1, u1⟩ := blockfixed_decomp7 (h.1 p hlt.1) (Nat.le_add_right _ _)
  obtain ⟨r2, l2, u2⟩ := blockfixed_decomp7 (h.1 (pq 2 p) hlt.2) (Nat.le_add_right _ _)
  apply h.2.1 p hp
  have key := cycled72 (t := sz a b p / 7) (rp := sz a b p % 7) (rq := sz a b (pq 2 p) % 7)
    (cp := a p - 7 * (sz a b p / 7)) (cq := a (pq 2 p) - 7 * (sz a b (pq 2 p) / 7))
    (by simp only [sz] at hs ⊢; omega) r1 r2 u1 u2
  unfold gMs gE0
  convert key using 2
  omega

/-- **Frozen lower coordinate, tripling (`m = 7`).** -/
theorem frozen73 {d p : ℕ} {a b : ℕ → ℕ} (h : Res7 d a b) (hp : cand3 d p) : sz a b p < 7 := by
  by_contra hs
  have hlt : p < d ∧ pq 3 p < d := by unfold cand3 at hp; unfold pq; omega
  obtain ⟨r1, l1, u1⟩ := blockfixed_decomp7 (h.1 p hlt.1) (Nat.le_add_right _ _)
  obtain ⟨r2, l2, u2⟩ := blockfixed_decomp7 (h.1 (pq 3 p) hlt.2) (Nat.le_add_right _ _)
  apply h.2.2.1 p hp
  have key := cycled73 (t := sz a b p / 7) (rp := sz a b p % 7) (rq := sz a b (pq 3 p) % 7)
    (cp := a p - 7 * (sz a b p / 7)) (cq := a (pq 3 p) - 7 * (sz a b (pq 3 p) / 7))
    (by simp only [sz] at hs ⊢; omega) r1 r2 u1 u2
  unfold gMs gE0
  convert key using 2
  omega

/-- **Whole lattice regions (`m = 7`).** Arm data `7 t_j + c_j`: if `t` vanishes on lower indices
and is supported below `d`, residual membership does not depend on `t`. -/
theorem res7_region {d : ℕ} (c b : ℕ → ℕ) :
    ∀ (N : ℕ) (t : ℕ → ℕ), ∑ j ∈ Finset.range d, t j = N → Supp d t → (∀ j, Low d j → t j = 0) →
      (Res7 d (fun j => 7 * t j + c j) b ↔ Res7 d c b) := by
  intro N
  induction N with
  | zero =>
    intro t hs hsupp _
    have ht : t = fun _ => 0 := by
      funext j
      by_cases hj : j < d
      · exact (Finset.sum_eq_zero_iff.1 hs) j (Finset.mem_range.2 hj)
      · exact hsupp j (by omega)
    subst ht; simp
  | succ N ih =>
    intro t hs hsupp hlow
    obtain ⟨j, hj, htj⟩ : ∃ j ∈ Finset.range d, 0 < t j := by
      by_contra h; push_neg at h
      have : ∑ j ∈ Finset.range d, t j = 0 := Finset.sum_eq_zero fun j hj => by
        have := h j hj; omega
      omega
    let t' := Function.update t j (t j - 1)
    have hjl : ¬ Low d j := fun hl => by rw [hlow j hl] at htj; exact lt_irrefl _ htj
    have hfun : (fun k => 7 * t k + c k) = bump 7 j (fun k => 7 * t' k + c k) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [bump, t']; omega
      · simp [bump, t', hk]
    have hs' : ∑ k ∈ Finset.range d, t' k = N := by
      have h1 := Finset.sum_update_of_mem hj t (t j - 1)
      simp only [t'] at h1 ⊢
      rw [h1, Finset.sdiff_singleton_eq_erase]
      have h2 := Finset.add_sum_erase (Finset.range d) t hj
      omega
    have hsupp' : Supp d t' := fun k hk => by
      by_cases hkj : k = j
      · subst hkj; exact absurd (Finset.mem_range.1 hj) (by omega)
      · simp [t', hkj, hsupp k hk]
    have hlow' : ∀ k, Low d k → t' k = 0 := fun k hk => by
      by_cases hkj : k = j
      · subst hkj; exact absurd hk hjl
      · simp [t', hkj, hlow k hk]
    rw [hfun, res7_bump_iff (fun q hq hqj => hjl (by subst hqj; exact Or.inl hq))
      (fun q hq hqj => hjl (by subst hqj; exact Or.inr hq))]
    exact ih t' hs' hsupp' hlow'

/-! ### The exact residual criterion for `m = 7` -/

theorem not_sd7_of {n d : ℕ} {a b : ℕ → ℕ} (p : Nat.Partition n) (hp : sortedParts p = dlist d a b)
    (ha : Supp d a) (hb : Supp d b) (h : Res7 d a b) : ¬ SD7 p := by
  obtain ⟨hnb, h2, h3, hc⟩ := h
  unfold SD7 StarDomain BlockDomain GDomainS CrystalDomainO
  rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb]
  refine not_or.2 ⟨fun ⟨i, hi, hb'⟩ => hnb i hi hb', not_or.2 ⟨?_, not_or.2 ⟨?_, ?_⟩⟩⟩
  · rintro ⟨-, -, q, hq, hQ⟩; exact h2 q hq hQ
  · rintro ⟨-, -, q, hq, hQ⟩; exact h3 q hq hQ
  · rintro ⟨hc', -⟩; exact hc hc'

/-- **Exact residual criterion (`m = 7`).** For a partition with Durfee data `(d, a, b)`,
`starPerm` (`m = 7`) fixes it iff the data satisfies `Res7`. -/
theorem not_sd7_iff {n d : ℕ} {a b : ℕ → ℕ} (p : Nat.Partition n)
    (hp : sortedParts p = dlist d a b) (ha : Supp d a) (hb : Supp d b) :
    ¬ SD7 p ↔ Res7 d a b := by
  constructor
  · intro h
    unfold SD7 StarDomain BlockDomain GDomainS CrystalDomainO GSAny at h
    rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb] at h
    simp only [not_or] at h
    obtain ⟨hB, h2, h3, hC⟩ := h
    have hnb : ∀ i < d, ¬ InBlock 7 (a i + b i) (a i) := fun i hi hin => hB ⟨i, hi, hin⟩
    have h2' : ∀ q, cand2 d q → ¬ sTable72.CM (gMs 7 2 (sz a b) q) (gE0 7 2 a b q) :=
      fun q hq hQ => h2 ⟨hnb, trivial, q, hq, hQ⟩
    have h3' : ∀ q, cand3 d q → ¬ sTable73.CM (gMs 7 3 (sz a b) q) (gE0 7 3 a b q) := by
      intro q hq hQ
      refine h3 ⟨hnb, ?_, q, hq, hQ⟩
      rintro ⟨r, -, hr, hR⟩
      exact h2' r hr hR
    refine ⟨hnb, h2', h3', fun hc => hC ⟨hc, ?_⟩⟩
    unfold GDomainS
    rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb]
    exact ⟨fun ⟨_, _, q, hq, hQ⟩ => h2' q hq hQ, fun ⟨_, _, q, hq, hQ⟩ => h3' q hq hQ⟩
  · intro h
    exact not_sd7_of p hp ha hb h

end InertSeven
end OPAC001
