/-
Inert quotient coordinates for the `m = 5` starPerm residual (draft, not part of upstream).

Adding `5` to the arm multiplicity `a j` (so `s j = a j + b j` grows by `5`, the block quotient
`t j` grows by one) changes none of: block eligibility, the crystal data `rr`/`cc`, the reordered
crystal signature, the Glaisher `U`-coordinates `gE0`. It changes a Glaisher key `gMs` only when
`j` is the lower index of that pair, and then by exactly `5`.
-/
import OPAC001.GlaisherStarFive

namespace OPAC001
namespace InertFive

/-- Raise the arm multiplicity at `j` by `m`. -/
def bump (m j : ℕ) (a : ℕ → ℕ) : ℕ → ℕ := Function.update a j (a j + m)

theorem bump_same (m j : ℕ) (a : ℕ → ℕ) : bump m j a j = a j + m := by simp [bump]
theorem bump_ne (m j : ℕ) (a : ℕ → ℕ) {k : ℕ} (h : k ≠ j) : bump m j a k = a k := by
  simp [bump, h]

theorem base_add {m : ℕ} (hm : 0 < m) (s : ℕ) : base m (s + m) = base m s + m := by
  unfold base
  rw [show s + m + 1 = (s + 1) + m * 1 by ring, Nat.add_mul_div_left _ _ hm]
  ring

theorem inBlock_add {m : ℕ} (hm : 0 < m) (s x : ℕ) : InBlock m (s + m) (x + m) ↔ InBlock m s x := by
  unfold InBlock
  rw [show s + m + 1 = (s + 1) + m * 1 by ring, Nat.add_mul_div_left _ _ hm, mul_add]
  omega

theorem sz_bump (m j : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    sz (bump m j a) b k = sz a b k + if k = j then m else 0 := by
  by_cases h : k = j
  · subst h; simp [sz, bump_same]; ring
  · simp [sz, bump_ne m j a h, h]

/-- Block eligibility is unchanged at every index. -/
theorem inBlock_bump {m : ℕ} (hm : 0 < m) (j : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    InBlock m (bump m j a k + b k) (bump m j a k) ↔ InBlock m (a k + b k) (a k) := by
  by_cases h : k = j
  · subst h; rw [bump_same, show a k + m + b k = (a k + b k) + m by ring]; exact inBlock_add hm _ _
  · rw [bump_ne m j a h]

theorem rr_bump {m : ℕ} (hm : 0 < m) (j : ℕ) (a b : ℕ → ℕ) : rr m (bump m j a) b = rr m a b := by
  funext k
  by_cases h : k = j
  · subst h; unfold rr; rw [bump_same, show a k + m + b k = (a k + b k) + m by ring, base_add hm]
    omega
  · unfold rr; rw [bump_ne m j a h]

theorem cc_bump {m : ℕ} (hm : 0 < m) (j : ℕ) (a b : ℕ → ℕ) : cc m (bump m j a) b = cc m a b := by
  funext k
  by_cases h : k = j
  · subst h; unfold cc; rw [bump_same, show a k + m + b k = (a k + b k) + m by ring, base_add hm]
    omega
  · unfold cc; rw [bump_ne m j a h]

/-- The reordered crystal rule does not see the quotient coordinate. -/
theorem crystalAtO_bump (O : DOrder) {m : ℕ} (hm : 0 < m) (d j : ℕ) (a b : ℕ → ℕ) :
    CrystalAtO O m d (bump m j a) b ↔ CrystalAtO O m d a b := by
  have h1 : sigO O m d (bump m j a) b = sigO O m d a b := by
    unfold sigO rrO ccO; rw [rr_bump hm, cc_bump hm]
  unfold CrystalAtO
  rw [h1]
  exact and_congr_left' (forall₂_congr fun k _ => not_congr (inBlock_bump hm j a b k))

/-- The Glaisher `U`-coordinate is unchanged (block-fixed lower index). -/
theorem gE0_bump {m : ℕ} (hm : 0 < m) (c j : ℕ) (a b : ℕ → ℕ) (p : ℕ) :
    gE0 m c (bump m j a) b p = gE0 m c a b p := by
  unfold gE0
  have key : ∀ k, (bump m j a k - m * (sz (bump m j a) b k / m)) = a k - m * (sz a b k / m) ∧
      sz (bump m j a) b k % m = sz a b k % m := by
    intro k
    rw [sz_bump]
    by_cases h : k = j
    · subst h
      simp only [if_true, bump_same]
      rw [Nat.add_div_right _ hm, Nat.add_mod_right]
      constructor
      · rw [mul_add, mul_one]; omega
      · rfl
    · simp [h, bump_ne m j a h]
  rw [(key p).1, (key (pq c p)).1, (key (pq c p)).2]

/-- A Glaisher key moves only through its lower index, and then by exactly `m`. -/
theorem gMs_bump (m c j : ℕ) (a b : ℕ → ℕ) (p : ℕ) :
    gMs m c (sz (bump m j a) b) p = gMs m c (sz a b) p + if p = j then m else 0 := by
  unfold gMs
  rw [sz_bump, sz_bump]
  have : (sz a b (pq c p) + if pq c p = j then m else 0) % m = sz a b (pq c p) % m := by
    split_ifs <;> simp [Nat.add_mod_right]
  rw [this]; ring

/-! ### Canonical-key stabilisation for the two `m = 5` tables -/

theorem cm52_add (M : ℕ) (hM : 6 ≤ M) (e : ℕ × ℕ × ℕ) :
    sTable52.CM (M + 5) e ↔ sTable52.CM M e := by
  show CMt 5 2 (if 6 ≤ M + 5 then 6 + (M + 5 - 6) % 5 else M + 5) e ↔
    CMt 5 2 (if 6 ≤ M then 6 + (M - 6) % 5 else M) e
  rw [if_pos (by omega), if_pos hM, show (M + 5 - 6) % 5 = (M - 6) % 5 by omega]

theorem cm53_add (M : ℕ) (hM : 9 ≤ M) (e : ℕ × ℕ × ℕ) :
    sTable53.CM (M + 5) e ↔ sTable53.CM M e := by
  show CMt 5 3 (if 9 ≤ M + 5 then 9 + (M + 5 - 9) % 5 else M + 5) e ↔
    CMt 5 3 (if 9 ≤ M then 9 + (M - 9) % 5 else M) e
  rw [if_pos (by omega), if_pos hM, show (M + 5 - 9) % 5 = (M - 9) % 5 by omega]

/-! ### Frozen lower coordinates: a lower Glaisher index with quotient `t ≥ 1` is always cycled -/

/-- Finite kernel check of the two first quotient levels, doubling table. -/
theorem cycled52_small : ∀ t ∈ [1, 2], ∀ rp < 4, ∀ rq < 4, ∀ cp ≤ rp, ∀ cq ≤ rq,
    sTable52.CM (5 * t + rp + 2 * rq) (rq, cp, cq) := by decide +kernel

theorem cycled53_small : ∀ t ∈ [1, 2], ∀ rp < 4, ∀ rq < 4, ∀ cp ≤ rp, ∀ cq ≤ rq,
    sTable53.CM (5 * t + rp + 3 * rq) (rq, cp, cq) := by decide +kernel

/-- **Frozen lower coordinate (doubling).** Whenever the lower block quotient is at least one,
the local state is cycled by the doubling layer. -/
theorem cycled52 {t rp rq cp cq : ℕ} (ht : 1 ≤ t) (hrp : rp < 4) (hrq : rq < 4) (hcp : cp ≤ rp)
    (hcq : cq ≤ rq) : sTable52.CM (5 * t + rp + 2 * rq) (rq, cp, cq) := by
  induction t, ht using Nat.le_induction with
  | base => exact cycled52_small 1 (by simp) rp hrp rq hrq cp hcp cq hcq
  | succ t ht ih =>
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact cycled52_small 2 (by simp) rp hrp rq hrq cp hcp cq hcq
    · rw [show 5 * (t + 1) + rp + 2 * rq = (5 * t + rp + 2 * rq) + 5 by ring]
      exact (cm52_add _ (by omega) _).2 ih

theorem cycled53 {t rp rq cp cq : ℕ} (ht : 1 ≤ t) (hrp : rp < 4) (hrq : rq < 4) (hcp : cp ≤ rp)
    (hcq : cq ≤ rq) : sTable53.CM (5 * t + rp + 3 * rq) (rq, cp, cq) := by
  induction t, ht using Nat.le_induction with
  | base => exact cycled53_small 1 (by simp) rp hrp rq hrq cp hcp cq hcq
  | succ t ht ih =>
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact cycled53_small 2 (by simp) rp hrp rq hrq cp hcp cq hcq
    · rw [show 5 * (t + 1) + rp + 3 * rq = (5 * t + rp + 3 * rq) + 5 by ring]
      exact (cm53_add _ (by omega) _).2 ih


/-! ### The residual predicate and the inert-extension theorem -/

/-- The data-level conditions under which the `m = 5` starPerm leaves a partition fixed
(the hypotheses of `not_sd5_of`). -/
def Res5 (d : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ i < d, ¬ InBlock 5 (a i + b i) (a i)) ∧
  (∀ q, cand2 d q → ¬ sTable52.CM (gMs 5 2 (sz a b) q) (gE0 5 2 a b q)) ∧
  (∀ q, cand3 d q → ¬ sTable53.CM (gMs 5 3 (sz a b) q) (gE0 5 3 a b q)) ∧
  ¬ CrystalAtO starOrder 5 d a b

/-- **Inert extension.** If `j` is not the lower index of any doubling or tripling candidate pair,
raising `a j` by `5` (one more full block of part size `j + 1`) preserves residual membership in both
directions. -/
theorem res5_bump_iff {d j : ℕ} {a b : ℕ → ℕ} (h2 : ∀ q, cand2 d q → q ≠ j)
    (h3 : ∀ q, cand3 d q → q ≠ j) : Res5 d (bump 5 j a) b ↔ Res5 d a b := by
  have h5 : (0 : ℕ) < 5 := by norm_num
  unfold Res5
  refine and_congr (forall₂_congr fun k _ => not_congr (inBlock_bump h5 j a b k)) ?_
  refine and_congr (forall_congr' fun q => imp_congr_right fun hq => ?_) ?_
  · rw [gMs_bump, gE0_bump h5, if_neg (h2 q hq), add_zero]
  refine and_congr (forall_congr' fun q => imp_congr_right fun hq => ?_) ?_
  · rw [gMs_bump, gE0_bump h5, if_neg (h3 q hq), add_zero]
  · exact not_congr (crystalAtO_bump starOrder h5 d j a b)

/-- **Lower stabilisation.** At a lower index the residual condition depends only on the canonical
key: raising `a p` by `5` changes nothing once the pair's key is at least `6` (doubling) or `9`
(tripling). (Combined with `frozen2`/`frozen3` this case never occurs inside the residual set.) -/
theorem res5_bump_iff_lower {d p : ℕ} {a b : ℕ → ℕ}
    (h2 : ∀ q, cand2 d q → q = p → 6 ≤ gMs 5 2 (sz a b) q)
    (h3 : ∀ q, cand3 d q → q = p → 9 ≤ gMs 5 3 (sz a b) q) :
    Res5 d (bump 5 p a) b ↔ Res5 d a b := by
  have h5 : (0 : ℕ) < 5 := by norm_num
  unfold Res5
  refine and_congr (forall₂_congr fun k _ => not_congr (inBlock_bump h5 p a b k)) ?_
  refine and_congr (forall_congr' fun q => imp_congr_right fun hq => ?_) ?_
  · rw [gMs_bump, gE0_bump h5]
    split_ifs with hqp
    · exact not_congr (cm52_add _ (h2 q hq hqp) _)
    · rw [add_zero]
  refine and_congr (forall_congr' fun q => imp_congr_right fun hq => ?_) ?_
  · rw [gMs_bump, gE0_bump h5]
    split_ifs with hqp
    · exact not_congr (cm53_add _ (h3 q hq hqp) _)
    · rw [add_zero]
  · exact not_congr (crystalAtO_bump starOrder h5 d p a b)

theorem blockfixed_decomp {s x : ℕ} (h : ¬ InBlock 5 s x) (hx : x ≤ s) :
    s % 5 < 4 ∧ 5 * (s / 5) ≤ x ∧ x - 5 * (s / 5) ≤ s % 5 := by
  unfold InBlock at h; omega

/-- **Frozen lower coordinate, doubling.** In the residual set every doubling lower index has
block quotient `0`: `s p < 5`. -/
theorem frozen2 {d p : ℕ} {a b : ℕ → ℕ} (h : Res5 d a b) (hp : cand2 d p) : sz a b p < 5 := by
  by_contra hs
  have hlt : p < d ∧ pq 2 p < d := by unfold cand2 at hp; unfold pq; omega
  obtain ⟨r1, l1, u1⟩ := blockfixed_decomp (h.1 p hlt.1) (Nat.le_add_right _ _)
  obtain ⟨r2, l2, u2⟩ := blockfixed_decomp (h.1 (pq 2 p) hlt.2) (Nat.le_add_right _ _)
  apply h.2.1 p hp
  have key := cycled52 (t := sz a b p / 5) (rp := sz a b p % 5) (rq := sz a b (pq 2 p) % 5)
    (cp := a p - 5 * (sz a b p / 5)) (cq := a (pq 2 p) - 5 * (sz a b (pq 2 p) / 5))
    (by simp only [sz] at hs ⊢; omega) r1 r2 u1 u2
  unfold gMs gE0
  convert key using 2
  omega

/-- **Frozen lower coordinate, tripling.** -/
theorem frozen3 {d p : ℕ} {a b : ℕ → ℕ} (h : Res5 d a b) (hp : cand3 d p) : sz a b p < 5 := by
  by_contra hs
  have hlt : p < d ∧ pq 3 p < d := by unfold cand3 at hp; unfold pq; omega
  obtain ⟨r1, l1, u1⟩ := blockfixed_decomp (h.1 p hlt.1) (Nat.le_add_right _ _)
  obtain ⟨r2, l2, u2⟩ := blockfixed_decomp (h.1 (pq 3 p) hlt.2) (Nat.le_add_right _ _)
  apply h.2.2.1 p hp
  have key := cycled53 (t := sz a b p / 5) (rp := sz a b p % 5) (rq := sz a b (pq 3 p) % 5)
    (cp := a p - 5 * (sz a b p / 5)) (cq := a (pq 3 p) - 5 * (sz a b (pq 3 p) / 5))
    (by simp only [sz] at hs ⊢; omega) r1 r2 u1 u2
  unfold gMs gE0
  convert key using 2
  omega

end InertFive
end OPAC001

namespace OPAC001
namespace InertFive

/-- A Durfee index is *lower* if it is the lower index of a doubling or tripling candidate pair. -/
def Low (d j : ℕ) : Prop := cand2 d j ∨ cand3 d j

/-- **Whole lattice regions.** Arm data `5 t_j + c_j`: if `t` vanishes on lower indices and is
supported below `d`, residual membership does not depend on `t`. So a region is fixed by
`starPerm` everywhere as soon as its corner `t = 0` is. -/
theorem res5_region {d : ℕ} (c b : ℕ → ℕ) :
    ∀ (N : ℕ) (t : ℕ → ℕ), ∑ j ∈ Finset.range d, t j = N → Supp d t → (∀ j, Low d j → t j = 0) →
      (Res5 d (fun j => 5 * t j + c j) b ↔ Res5 d c b) := by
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
    have hfun : (fun k => 5 * t k + c k) = bump 5 j (fun k => 5 * t' k + c k) := by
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
    rw [hfun, res5_bump_iff (fun q hq hqj => hjl (by subst hqj; exact Or.inl hq))
      (fun q hq hqj => hjl (by subst hqj; exact Or.inr hq))]
    exact ih t' hs' hsupp' hlow'

end InertFive
end OPAC001
