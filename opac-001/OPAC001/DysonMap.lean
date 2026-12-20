/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Dyson's map and the functional equations (FE₁), (FE₂)

**Dyson's identity** (`dyson_card`): for `N + m + 1 = n`, the partitions of `N` with rank `≤ m + 2`
are equinumerous with the partitions of `n` with rank `≥ m`. The bijection (Dyson's map) deletes
the first column of `σ` (`ℓ` parts) and inserts a new largest part `ℓ + m + 1`.

In terms of `G c e = #{rank ≤ c}` this is `G c (E − c) + G (c − 3) (E − 1) = p (E − 1) + δ`
(`dyson_G`), the coefficient form of the functional equation of `R(z; q)/(1 − z)`. Convolving with
`j(z^k; q)` gives (FE₁) and (FE₂) for the families `F_k` (`fe1_Fk`, `fe2_Fk`), so Dyson's mod 5
conjecture holds unconditionally (`dysonRank5`).
-/
import OPAC001.DysonFive

namespace OPAC001.DysonMap

open Finset OPAC001.HeckeFE OPAC001.DysonFive

/-! ### Multiset helpers -/

theorem sup_mem_of_ne (s : Multiset ℕ) (h : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl h
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs; simp
    · rcases le_total a s.sup with h1 | h1
      · rw [sup_eq_right.2 h1]; exact Multiset.mem_cons_of_mem (ih hs)
      · rw [sup_eq_left.2 h1]; exact Multiset.mem_cons_self _ _

/-- Delete the first column: the parts `≥ 2`, each reduced by one. -/
def dm (s : Multiset ℕ) : Multiset ℕ := (s.filter (2 ≤ ·)).map (· - 1)

theorem ones_eq (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (Multiset.card (s.filter (fun x => ¬ 2 ≤ x))) 1 :=
  Multiset.eq_replicate.2 ⟨rfl, fun b hb => by
    obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hb; have := hpos b h1; omega⟩

theorem sum_sub1 (B : Multiset ℕ) (h : ∀ x ∈ B, 1 ≤ x) :
    (B.map (· - 1)).sum + Multiset.card B = B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

theorem sum_dm (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    (dm s).sum + Multiset.card s = s.sum := by
  have hs := Multiset.filter_add_not (fun x => 2 ≤ x) s
  have h1 := sum_sub1 (s.filter (2 ≤ ·)) fun x hx => by
    have := (Multiset.mem_filter.1 hx).2; omega
  have h2 := ones_eq s hpos
  have h3 : (s.filter (fun x => ¬ 2 ≤ x)).sum = Multiset.card (s.filter (fun x => ¬ 2 ≤ x)) := by
    rw [h2]; simp
  have hsum : s.sum = (s.filter (2 ≤ ·)).sum + (s.filter (fun x => ¬ 2 ≤ x)).sum := by
    rw [← Multiset.sum_add, hs]
  have hcard : Multiset.card s = Multiset.card (s.filter (2 ≤ ·)) +
      Multiset.card (s.filter (fun x => ¬ 2 ≤ x)) := by
    rw [← Multiset.card_add, hs]
  unfold dm
  omega

theorem mem_dm {s : Multiset ℕ} {x : ℕ} : x ∈ dm s ↔ ∃ y ∈ s, 2 ≤ y ∧ y - 1 = x := by
  unfold dm; simp only [Multiset.mem_map, Multiset.mem_filter, and_assoc]

theorem card_dm_le (s : Multiset ℕ) : Multiset.card (dm s) ≤ Multiset.card s := by
  unfold dm; rw [Multiset.card_map]; exact Multiset.card_le_card (Multiset.filter_le _ _)

theorem map_dm (s : Multiset ℕ) : (dm s).map (· + 1) = s.filter (2 ≤ ·) := by
  unfold dm
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (s.filter (2 ≤ ·))]
  refine Multiset.map_congr rfl fun x hx => ?_
  have := (Multiset.mem_filter.1 hx).2; simp only [Function.comp, id]; omega

/-- Restore a first column. -/
def em (t : Multiset ℕ) : Multiset ℕ := (t.erase t.sup).map (· + 1)

theorem dm_em (t : Multiset ℕ) (hpos : ∀ x ∈ t, 0 < x) : dm (em t + Multiset.replicate r 1) = t.erase t.sup := by
  unfold dm em
  rw [Multiset.filter_add, Multiset.filter_eq_self.2 (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      have := hpos b (Multiset.mem_of_mem_erase hb); omega),
    Multiset.filter_eq_nil.2 (fun a ha => by
      rw [Multiset.eq_of_mem_replicate ha]; omega), add_zero, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (t.erase t.sup)]
  exact Multiset.map_congr rfl fun x _ => by simp

theorem sum_add1 (E : Multiset ℕ) : (E.map (· + 1)).sum = E.sum + Multiset.card E := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring

theorem dm_pos {s : Multiset ℕ} {x : ℕ} (h : x ∈ dm s) : 0 < x := by
  obtain ⟨y, _, hy, rfl⟩ := mem_dm.1 h; omega

/-! ### Dyson's map -/

/-- Delete the first column and insert the part `n − Σ`, i.e. `ℓ + m + 1`. -/
def fwdM (n : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  if n - (dm s).sum = 0 then dm s else (n - (dm s).sum) ::ₘ dm s

section
variable {N n : ℕ} {m : ℤ}

theorem fwd_key (hNn : (N : ℤ) + m + 1 = n) (σ : Nat.Partition N) (hσ : rank σ ≤ m + 2) :
    (dm σ.parts).sum ≤ n ∧ ((n - (dm σ.parts).sum : ℕ) : ℤ) = Multiset.card σ.parts + m + 1 ∧
    (∀ x ∈ dm σ.parts, x ≤ n - (dm σ.parts).sum) ∧
    (σ.parts.sup : ℤ) ≤ Multiset.card σ.parts + m + 2 ∧
    (dm σ.parts).sum + Multiset.card σ.parts = N := by
  have h1 := sum_dm σ.parts (fun x hx => σ.parts_pos hx)
  rw [σ.parts_sum] at h1
  have h3 : (σ.parts.sup : ℤ) ≤ Multiset.card σ.parts + m + 2 := by unfold rank at hσ; linarith
  have h2 : (Multiset.card σ.parts : ℤ) + m + 1 ≥ 0 := by
    by_cases h0 : σ.parts = 0
    · have hN : N = 0 := by rw [← h1, h0]; simp [dm]
      have hc : Multiset.card σ.parts = 0 := by rw [h0]; rfl
      rw [hc]; omega
    · have hm := sup_mem_of_ne _ h0; have hp := σ.parts_pos hm; omega
  have hle : (dm σ.parts).sum ≤ n := by omega
  have ha : ((n - (dm σ.parts).sum : ℕ) : ℤ) = Multiset.card σ.parts + m + 1 := by omega
  refine ⟨hle, ha, fun x hx => ?_, h3, h1⟩
  obtain ⟨y, hy, hy2, rfl⟩ := mem_dm.1 hx
  have := Multiset.le_sup hy
  omega

def fwd (hNn : (N : ℤ) + m + 1 = n) (σ : Nat.Partition N) (hσ : rank σ ≤ m + 2) :
    Nat.Partition n where
  parts := fwdM n σ.parts
  parts_pos := by
    intro i hi; unfold fwdM at hi; split_ifs at hi with h
    · exact dm_pos hi
    · rcases Multiset.mem_cons.1 hi with rfl | hi
      · omega
      · exact dm_pos hi
  parts_sum := by
    obtain ⟨hle, -⟩ := fwd_key hNn σ hσ
    unfold fwdM; split_ifs with h
    · omega
    · rw [Multiset.sum_cons]; omega

theorem rank_fwd (hNn : (N : ℤ) + m + 1 = n) (σ : Nat.Partition N) (hσ : rank σ ≤ m + 2) :
    m ≤ rank (fwd hNn σ hσ) := by
  obtain ⟨hle, ha, hx, -, -⟩ := fwd_key hNn σ hσ
  have hc := card_dm_le σ.parts
  unfold rank fwd fwdM; simp only
  split_ifs with h
  · have : (0 : ℤ) ≤ ((dm σ.parts).sup : ℤ) := by positivity
    rw [h] at ha; push_cast at ha; omega
  · rw [Multiset.sup_cons, sup_eq_left.2 (Multiset.sup_le.2 hx), Multiset.card_cons]
    push_cast; omega

theorem bwd_key (hNn : (N : ℤ) + m + 1 = n) (π : Nat.Partition n) (hπ : m ≤ rank π) :
    (em π.parts).sum ≤ N ∧ (π.parts.erase π.parts.sup).sum + π.parts.sup = n ∧
    (em π.parts).sum = (π.parts.erase π.parts.sup).sum +
      Multiset.card (π.parts.erase π.parts.sup) := by
  have h3 : (em π.parts).sum = (π.parts.erase π.parts.sup).sum +
      Multiset.card (π.parts.erase π.parts.sup) := by unfold em; exact sum_add1 _
  by_cases h0 : π.parts = 0
  · have hn : n = 0 := by rw [← π.parts_sum, h0]; rfl
    refine ⟨?_, ?_, h3⟩
    · rw [h3, h0]; simp
    · rw [h0, hn]; simp
  · have hm := sup_mem_of_ne _ h0
    have hs := Multiset.sum_erase hm
    rw [π.parts_sum] at hs
    have hc := Multiset.card_erase_of_mem hm
    have hpos : 0 < Multiset.card π.parts := Multiset.card_pos.2 h0
    unfold rank at hπ
    refine ⟨?_, by omega, h3⟩
    rw [h3, hc, Nat.pred_eq_sub_one]; omega

def bwd (hNn : (N : ℤ) + m + 1 = n) (π : Nat.Partition n) (hπ : m ≤ rank π) :
    Nat.Partition N where
  parts := em π.parts + Multiset.replicate (N - (em π.parts).sum) 1
  parts_pos := by
    intro i hi; rcases Multiset.mem_add.1 hi with hi | hi
    · unfold em at hi; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.1 hi; omega
    · rw [Multiset.eq_of_mem_replicate hi]; omega
  parts_sum := by
    obtain ⟨h1, -⟩ := bwd_key hNn π hπ
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

theorem rank_bwd (hNn : (N : ℤ) + m + 1 = n) (π : Nat.Partition n) (hπ : m ≤ rank π) :
    rank (bwd hNn π hπ) ≤ m + 2 := by
  obtain ⟨h1, h2, h3⟩ := bwd_key hNn π hπ
  have hsup : (em π.parts + Multiset.replicate (N - (em π.parts).sum) 1).sup ≤ π.parts.sup + 1 := by
    refine Multiset.sup_le.2 fun x hx => ?_
    rcases Multiset.mem_add.1 hx with hx | hx
    · unfold em at hx; obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
      have := Multiset.le_sup (Multiset.mem_of_mem_erase hb); omega
    · rw [Multiset.eq_of_mem_replicate hx]; omega
  have hcard : Multiset.card (em π.parts) = Multiset.card (π.parts.erase π.parts.sup) := by
    unfold em; rw [Multiset.card_map]
  unfold rank bwd; simp only
  rw [Multiset.card_add, Multiset.card_replicate, hcard]
  push_cast; omega

theorem split_parts (σ : Nat.Partition N) :
    σ.parts.filter (2 ≤ ·) + Multiset.replicate (N - (σ.parts.filter (2 ≤ ·)).sum) 1 = σ.parts := by
  have hO := ones_eq σ.parts (fun x hx => σ.parts_pos hx)
  have hs := Multiset.filter_add_not (fun x => 2 ≤ x) σ.parts
  have hsum : N = (σ.parts.filter (2 ≤ ·)).sum + (σ.parts.filter (fun x => ¬ 2 ≤ x)).sum := by
    rw [← Multiset.sum_add, hs, σ.parts_sum]
  have h3 : (σ.parts.filter (fun x => ¬ 2 ≤ x)).sum =
      Multiset.card (σ.parts.filter (fun x => ¬ 2 ≤ x)) := by rw [hO]; simp
  rw [show N - (σ.parts.filter (2 ≤ ·)).sum = Multiset.card (σ.parts.filter (fun x => ¬ 2 ≤ x)) by
    omega, ← hO, hs]

theorem bwd_fwd (hNn : (N : ℤ) + m + 1 = n) (σ : Nat.Partition N) (hσ : rank σ ≤ m + 2) :
    bwd hNn (fwd hNn σ hσ) (rank_fwd hNn σ hσ) = σ := by
  obtain ⟨hle, ha, hx, h3, h1⟩ := fwd_key hNn σ hσ
  apply Nat.Partition.ext
  simp only [bwd, fwd, fwdM]
  split_ifs with h
  · have hd : dm σ.parts = 0 := by
      unfold dm
      rw [Multiset.map_eq_zero, Multiset.filter_eq_nil]
      intro y hy
      have := Multiset.le_sup hy
      rw [h] at ha; push_cast at ha; omega
    rw [hd] at h1 ⊢
    simp only [em, Multiset.sup_zero, Multiset.erase_zero, Multiset.map_zero, Multiset.sum_zero,
      zero_add, Nat.sub_zero] at h1 ⊢
    refine (Multiset.eq_replicate.2 ⟨h1, fun y hy => ?_⟩).symm
    have := Multiset.le_sup hy
    have := σ.parts_pos hy
    rw [h] at ha; push_cast at ha; omega
  · have hsup : ((n - (dm σ.parts).sum) ::ₘ dm σ.parts).sup = n - (dm σ.parts).sum := by
      rw [Multiset.sup_cons, sup_eq_left.2 (Multiset.sup_le.2 hx)]
    simp only [em, hsup, Multiset.erase_cons_head, map_dm]
    exact split_parts σ

theorem fwd_bwd (hNn : (N : ℤ) + m + 1 = n) (π : Nat.Partition n) (hπ : m ≤ rank π) :
    fwd hNn (bwd hNn π hπ) (rank_bwd hNn π hπ) = π := by
  obtain ⟨h1, h2, h3⟩ := bwd_key hNn π hπ
  apply Nat.Partition.ext
  have hd : dm (bwd hNn π hπ).parts = π.parts.erase π.parts.sup :=
    dm_em _ (fun x hx => π.parts_pos hx)
  have ha : n - (π.parts.erase π.parts.sup).sum = π.parts.sup := by omega
  simp only [fwd, fwdM, hd, ha]
  split_ifs with h
  · have h0 : π.parts = 0 := by
      by_contra h0
      have := π.parts_pos (sup_mem_of_ne _ h0); omega
    rw [h0]; rfl
  · have h0 : π.parts ≠ 0 := by intro h0; rw [h0] at h; exact h rfl
    exact Multiset.cons_erase (sup_mem_of_ne _ h0)

/-- **Dyson's identity**: for `N + m + 1 = n`, `N(≤ m + 2, N) = N(≥ m, n)`. -/
theorem dyson_card (hNn : (N : ℤ) + m + 1 = n) :
    (univ.filter fun σ : Nat.Partition N => rank σ ≤ m + 2).card =
      (univ.filter fun π : Nat.Partition n => m ≤ rank π).card :=
  card_bij' (fun σ hσ => fwd hNn σ (mem_filter.1 hσ).2) (fun π hπ => bwd hNn π (mem_filter.1 hπ).2)
    (fun σ _ => mem_filter.2 ⟨mem_univ _, rank_fwd hNn σ _⟩)
    (fun π _ => mem_filter.2 ⟨mem_univ _, rank_bwd hNn π _⟩)
    (fun σ _ => bwd_fwd hNn σ _) (fun π _ => fwd_bwd hNn π _)

end

/-! ### The identity for `G` -/

theorem rank_zero (p : Nat.Partition 0) : rank p = 0 := by unfold rank; simp

theorem Pt_zero : Pt 0 = 1 := by
  unfold Pt; rw [if_pos le_rfl]
  change ((univ : Finset (Nat.Partition 0)).card : ℤ) = 1
  simp

theorem Gr_zero (c : ℤ) : Gr c 0 = if 0 ≤ c then 1 else 0 := by
  unfold Gr; rw [if_pos le_rfl]
  change ((univ.filter fun p : Nat.Partition 0 => rank p ≤ c).card : ℤ) = _
  split_ifs with h
  · rw [filter_true_of_mem (fun p _ => by rw [rank_zero]; exact h)]; simp
  · rw [filter_false_of_mem (fun p _ => by rw [rank_zero]; exact h)]; simp

theorem rank_bounds {N : ℕ} (p : Nat.Partition N) (hN : 0 < N) :
    1 - (N : ℤ) ≤ rank p ∧ rank p ≤ N - 1 := by
  have h0 : p.parts ≠ 0 := by
    intro h; have := p.parts_sum; rw [h] at this; simp at this; omega
  have hm := sup_mem_of_ne _ h0
  have hp := p.parts_pos hm
  have hsup : p.parts.sup ≤ N := (Multiset.le_sum_of_mem hm).trans p.parts_sum.le
  have hc1 : 1 ≤ Multiset.card p.parts := Multiset.card_pos.2 h0
  have hcN : Multiset.card p.parts ≤ N := by
    have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
    rw [p.parts_sum] at this; simpa using this
  unfold rank; omega

theorem Gr_low' {c e : ℤ} (he : 0 < e) (h : c < 1 - e) : Gr c e = 0 := by
  unfold Gr; rw [if_pos he.le, filter_false_of_mem]
  · simp
  · intro p _
    have := (rank_bounds p (by omega)).1
    rw [Int.toNat_of_nonneg he.le] at this; omega

theorem Gr_high' {c e : ℤ} (he : 0 < e) (h : e - 1 ≤ c) : Gr c e = Pt e := by
  unfold Gr Pt; rw [if_pos he.le, if_pos he.le, filter_true_of_mem]
  intro p _
  have := (rank_bounds p (by omega)).2
  rw [Int.toNat_of_nonneg he.le] at this; omega

/-- **Dyson's identity in `G`-form** (the coefficients of the functional equation of
`R(z; q)/(1 − z)`): `G c (E − c) + G (c − 3) (E − 1) = p (E − 1) + [c = 0, E = 0] − [c = 2, E = 1]`. -/
theorem dyson_G (c E : ℤ) :
    Gr c (E - c) + Gr (c - 3) (E - 1) =
      Pt (E - 1) + (if c = 0 ∧ E = 0 then 1 else 0) - (if c = 2 ∧ E = 1 then 1 else 0) := by
  rcases le_or_lt E 0 with hE | hE
  · rw [Gr_neg (show E - 1 < 0 by omega), Pt_neg (show E - 1 < 0 by omega),
      if_neg (show ¬(c = 2 ∧ E = 1) by omega)]
    rcases lt_trichotomy (E - c) 0 with h | h | h
    · rw [Gr_neg h, if_neg (show ¬(c = 0 ∧ E = 0) by omega)]; ring
    · rw [h, Gr_zero]; split_ifs <;> omega
    · rw [Gr_low' h (by omega), if_neg (show ¬(c = 0 ∧ E = 0) by omega)]; ring
  · rw [if_neg (show ¬(c = 0 ∧ E = 0) by omega)]
    rcases lt_or_le E c with hc | hc
    · rw [Gr_neg (show E - c < 0 by omega)]
      rcases eq_or_lt_of_le (show 1 ≤ E by omega) with h1 | h1
      · subst h1
        rw [show (1 : ℤ) - 1 = 0 by norm_num, Gr_zero, Pt_zero]; split_ifs <;> omega
      · rw [Gr_high' (by omega) (by omega), if_neg (show ¬(c = 2 ∧ E = 1) by omega)]; ring
    · rw [if_neg (show ¬(c = 2 ∧ E = 1) by omega)]
      have key := dyson_card (N := (E - c).toNat) (n := (E - 1).toNat) (m := c - 2) (by omega)
      simp only [sub_add_cancel] at key
      have hcompl := filter_card_add_filter_neg_card_eq_card
        (s := (univ : Finset (Nat.Partition (E - 1).toNat))) (fun p => rank p ≤ c - 3)
      have hcg : (univ.filter fun p : Nat.Partition (E - 1).toNat => ¬ rank p ≤ c - 3) =
          univ.filter fun p => c - 2 ≤ rank p := filter_congr fun p _ => by omega
      rw [hcg, ← key] at hcompl
      unfold Gr Pt
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      omega

/-! ### Convolution with `j(z^k; q)`: the functional equations -/

theorem T_add (m k : ℤ) : T (m + k) = T m + T k + m * k := by
  unfold T
  have h1 : (m + k) * (m + k - 1) = m * (m - 1) + k * (k - 1) + 2 * (m * k) := by ring
  have h2 := Int.even_mul_pred_self m
  have h3 := Int.even_mul_pred_self k
  rw [Int.even_iff] at h2 h3
  rw [h1]
  generalize m * (m - 1) = a at *
  generalize k * (k - 1) = b at *
  generalize m * k = c at *
  omega

theorem two_T (m : ℤ) : 2 * T m = m * (m - 1) := by
  unfold T
  have h2 := Int.even_mul_pred_self m
  rw [Int.even_iff] at h2
  generalize m * (m - 1) = a at *
  omega

theorem sgn_sq (k : ℤ) : sgn k * sgn k = 1 := by unfold sgn; split_ifs <;> norm_num

theorem neg_of_big {e m : ℤ} (h : |e| + 1 < |m|) : e - T m < 0 := by
  have := T_ge m; have := le_abs_self e; omega

theorem sum_win_big (f : ℤ → ℤ) (e M : ℤ) (hf : ∀ m, |e| + 1 < |m| → f m = 0)
    (hM : |e| + 1 ≤ M) : ∑ m ∈ Icc (-M) M, f m = ∑ m ∈ win e, f m := by
  symm
  apply sum_subset
  · intro x hx; simp only [win, mem_Icc] at hx ⊢; omega
  · intro x hx hx'
    simp only [win, mem_Icc, not_and_or, not_le] at hx hx'
    apply hf
    have := abs_nonneg e
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem sum_shift (f : ℤ → ℤ) (A k M : ℤ) (hf : ∀ m, A < |m| → f m = 0) (hM : A + |k| ≤ M) :
    ∑ m ∈ Icc (-M) M, f (m + k) = ∑ m ∈ Icc (-M) M, f m := by
  have h2 := abs_nonneg k; have h3 := le_abs_self k; have h4 := neg_abs_le k
  refine sum_bij_ne_zero (fun a _ _ => a + k) ?_ ?_ ?_ ?_
  · intro a ha hne
    have hb : |a + k| ≤ A := by by_contra h; exact hne (hf _ (by omega))
    simp only [mem_Icc] at ha ⊢
    have h1 := abs_le.1 hb
    constructor <;> omega
  · intro a _ _ b _ _ h; simp only at h; linarith
  · intro b hb hne
    have hb' : |b| ≤ A := by by_contra h; exact hne (hf _ (by omega))
    simp only [mem_Icc] at hb ⊢
    have h1 := abs_le.1 hb'
    refine ⟨b - k, ⟨by omega, by omega⟩, by rw [sub_add_cancel]; exact hne, by ring⟩
  · intro a _ _; rfl

/-- `Fk` over any large symmetric window. -/
theorem Fk_big (k i e M : ℤ) (hM : |e| + 1 ≤ M) :
    Fk k i e = ∑ m ∈ Icc (-M) M, sgn m * Gr (i - k * m) (e - T m) := by
  unfold Fk
  exact (sum_win_big _ e M (fun m hm => by rw [Gr_neg (neg_of_big hm), mul_zero]) hM).symm

/-- The window used in `fe_gen`. -/
def Mw (k i E : ℤ) : ℤ := |E| + |i| + |k| + |T k| + 10

/-- **The functional equation of `F_k`, general `k`**, from `dyson_G`. -/
theorem fe_gen (k i E : ℤ) :
    Fk k i (E - i) = -(sgn k * Fk k (i - 3 + k ^ 2) (E - 1 + T k)) +
      ∑ m ∈ Icc (-Mw k i E) (Mw k i E), sgn m *
        ((if i - k * m = 0 ∧ E - k * m - T m = 0 then 1 else 0) -
          (if i - k * m = 2 ∧ E - k * m - T m = 1 then 1 else 0)) := by
  have hE := abs_nonneg E; have hi := abs_nonneg i; have hk := abs_nonneg k
  have hTk := abs_nonneg (T k)
  have hW1 : |E - i| + 1 ≤ Mw k i E := by
    unfold Mw; have := abs_sub E i; omega
  have hW2 : |E - 1 + T k| + 1 + |k| ≤ Mw k i E := by
    unfold Mw; have := abs_add (E - 1) (T k); have h1 := abs_sub E 1; rw [abs_one] at h1; omega
  rw [Fk_big k i (E - i) _ hW1]
  -- apply Dyson's identity termwise
  have hpt : ∀ m, sgn m * Gr (i - k * m) (E - i - T m) =
      sgn m * Pt (E - k * m - T m - 1) +
      sgn m * ((if i - k * m = 0 ∧ E - k * m - T m = 0 then 1 else 0) -
          (if i - k * m = 2 ∧ E - k * m - T m = 1 then 1 else 0)) -
      sgn m * Gr (i - k * m - 3) (E - k * m - T m - 1) := by
    intro m
    have := dyson_G (i - k * m) (E - k * m - T m)
    rw [show E - k * m - T m - (i - k * m) = E - i - T m by ring] at this
    rw [show E - i - T m = E - i - T m from rfl]
    linear_combination sgn m * this
  rw [sum_congr rfl fun m _ => hpt m, sum_sub_distrib, sum_add_distrib]
  -- the `p` part vanishes
  have hP : ∑ m ∈ Icc (-Mw k i E) (Mw k i E), sgn m * Pt (E - k * m - T m - 1) = 0 := by
    have hs : ∀ m, sgn m * Pt (E - k * m - T m - 1) =
        sgn k * (sgn (m + k) * Pt (E - 1 + T k - T (m + k))) := by
      intro m
      rw [sgn_add, T_add, show sgn k * (sgn m * sgn k * Pt (E - 1 + T k - (T m + T k + m * k))) =
        (sgn k * sgn k) * (sgn m * Pt (E - 1 + T k - (T m + T k + m * k))) by ring, sgn_sq, one_mul]
      congr 2; ring
    rw [sum_congr rfl fun m _ => hs m, ← mul_sum,
      sum_shift (fun u => sgn u * Pt (E - 1 + T k - T u)) (|E - 1 + T k| + 1) k _
        (fun u hu => by beta_reduce; rw [Pt_neg (neg_of_big hu), mul_zero]) hW2,
      sum_win_big _ (E - 1 + T k) _ (fun u hu => by rw [Pt_neg (neg_of_big hu), mul_zero])
        (by omega),
      pair_zero Pt (fun n hn => Pt_neg hn), mul_zero]
  -- the `G` part is `F_k` shifted
  have hG : ∑ m ∈ Icc (-Mw k i E) (Mw k i E), sgn m * Gr (i - k * m - 3) (E - k * m - T m - 1) =
      sgn k * Fk k (i - 3 + k ^ 2) (E - 1 + T k) := by
    have hs : ∀ m, sgn m * Gr (i - k * m - 3) (E - k * m - T m - 1) =
        sgn k * (sgn (m + k) * Gr (i - 3 + k ^ 2 - k * (m + k)) (E - 1 + T k - T (m + k))) := by
      intro m
      rw [sgn_add, T_add, show sgn k * (sgn m * sgn k *
          Gr (i - 3 + k ^ 2 - k * (m + k)) (E - 1 + T k - (T m + T k + m * k))) =
        (sgn k * sgn k) * (sgn m *
          Gr (i - 3 + k ^ 2 - k * (m + k)) (E - 1 + T k - (T m + T k + m * k))) by ring,
        sgn_sq, one_mul]
      congr 2 <;> ring
    rw [sum_congr rfl fun m _ => hs m, ← mul_sum,
      sum_shift (fun u => sgn u * Gr (i - 3 + k ^ 2 - k * u) (E - 1 + T k - T u))
        (|E - 1 + T k| + 1) k _
        (fun u hu => by beta_reduce; rw [Gr_neg (neg_of_big hu), mul_zero]) hW2,
      ← Fk_big k (i - 3 + k ^ 2) (E - 1 + T k) _ (by omega)]
  rw [hP, hG]; ring

theorem memW {k i E x : ℤ} (h : |x| ≤ |i| + 2) : x ∈ Icc (-Mw k i E) (Mw k i E) := by
  have := abs_nonneg E; have := abs_nonneg k; have := abs_nonneg (T k)
  have := le_abs_self x; have := neg_abs_le x
  simp only [mem_Icc, Mw]; constructor <;> omega

/-- **(FE₁) for `F₁`**, proved from Dyson's identity. -/
theorem fe1_Fk (i E : ℤ) : Fk 1 i (E - i) = Fk 1 (i - 2) (E - 1) - inh1 i E := by
  rw [fe_gen]
  have hs1 : sgn 1 = -1 := by unfold sgn; norm_num
  have hT1 : T 1 = 0 := by unfold T; norm_num
  rw [hs1, hT1, show i - 3 + 1 ^ 2 = i - 2 by ring, add_zero]
  simp only [mul_sub, sum_sub_distrib]
  have hA : ∑ m ∈ Icc (-Mw 1 i E) (Mw 1 i E),
      sgn m * (if i - 1 * m = 0 ∧ E - 1 * m - T m = 0 then 1 else 0) =
      sgn i * (if 2 * E = i ^ 2 + i then 1 else 0) := by
    rw [sum_eq_single_of_mem i (memW (by have := abs_nonneg i; omega))
      (fun b _ hb => by rw [if_neg (by omega), mul_zero])]
    congr 1
    have h2 : 2 * T i = i ^ 2 - i := by rw [two_T]; ring
    by_cases h : 2 * E = i ^ 2 + i
    · rw [if_pos ⟨by ring, by linarith⟩, if_pos h]
    · rw [if_neg (fun h' => h (by linarith [h'.2])), if_neg h]
  have hB : ∑ m ∈ Icc (-Mw 1 i E) (Mw 1 i E),
      sgn m * (if i - 1 * m = 2 ∧ E - 1 * m - T m = 1 then 1 else 0) =
      sgn i * (if 2 * E = i ^ 2 - 3 * i + 4 then 1 else 0) := by
    rw [sum_eq_single_of_mem (i - 2) (memW (by
        have := abs_sub i 2; rw [show |(2 : ℤ)| = 2 by norm_num] at this; omega))
      (fun b _ hb => by rw [if_neg (by omega), mul_zero])]
    rw [sgn_eq (show (i - 2 - i) % 2 = 0 by omega)]
    congr 1
    have h2 : 2 * T (i - 2) = i ^ 2 - 5 * i + 6 := by rw [two_T]; ring
    by_cases h : 2 * E = i ^ 2 - 3 * i + 4
    · rw [if_pos ⟨by ring, by linarith⟩, if_pos h]
    · rw [if_neg (fun h' => h (by linarith [h'.2])), if_neg h]
  rw [hA, hB]; unfold inh1; ring

/-- **(FE₂) for `F₂`**, proved from Dyson's identity. -/
theorem fe2_Fk (i E : ℤ) : Fk 2 i (E - i) = -Fk 2 (i + 1) E + inh2 i E := by
  rw [fe_gen]
  have hs2 : sgn 2 = 1 := by unfold sgn; norm_num
  have hT2 : T 2 = 1 := by unfold T; norm_num
  rw [hs2, hT2, show i - 3 + 2 ^ 2 = i + 1 by ring, show E - 1 + 1 = E by ring, one_mul]
  simp only [mul_sub, sum_sub_distrib]
  by_cases hi : i % 2 = 0
  · obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    have hh : 2 * h / 2 = h := by omega
    have hA : ∑ m ∈ Icc (-Mw 2 (2 * h) E) (Mw 2 (2 * h) E),
        sgn m * (if 2 * h - 2 * m = 0 ∧ E - 2 * m - T m = 0 then 1 else 0) =
        sgn h * (if h ^ 2 + 3 * h = 2 * E then 1 else 0) := by
      rw [sum_eq_single_of_mem h (memW (by
          rw [abs_mul, show |(2 : ℤ)| = 2 by norm_num]; have := abs_nonneg h; omega))
        (fun b _ hb => by rw [if_neg (by omega), mul_zero])]
      congr 1
      have h2 : 2 * T h = h ^ 2 - h := by rw [two_T]; ring
      by_cases hc : h ^ 2 + 3 * h = 2 * E
      · rw [if_pos ⟨by ring, by linarith⟩, if_pos hc]
      · rw [if_neg (fun h' => hc (by linarith [h'.2])), if_neg hc]
    have hB : ∑ m ∈ Icc (-Mw 2 (2 * h) E) (Mw 2 (2 * h) E),
        sgn m * (if 2 * h - 2 * m = 2 ∧ E - 2 * m - T m = 1 then 1 else 0) =
        -(sgn h * (if h ^ 2 + h = 2 * E then 1 else 0)) := by
      rw [sum_eq_single_of_mem (h - 1) (memW (by
          rw [abs_mul, show |(2 : ℤ)| = 2 by norm_num]
          have := abs_sub h 1; rw [abs_one] at this; have := abs_nonneg h; omega))
        (fun b _ hb => by rw [if_neg (by omega), mul_zero])]
      rw [sgn_eq_neg (show (h - 1 - h) % 2 = 1 by omega)]
      have h2 : 2 * T (h - 1) = h ^ 2 - 3 * h + 2 := by rw [two_T]; ring
      by_cases hc : h ^ 2 + h = 2 * E
      · rw [if_pos ⟨by ring, by linarith⟩, if_pos hc]; ring
      · rw [if_neg (fun h' => hc (by linarith [h'.2])), if_neg hc]; ring
    rw [hA, hB]; unfold inh2; rw [if_pos hi, hh]; ring
  · have hA : ∑ m ∈ Icc (-Mw 2 i E) (Mw 2 i E),
        sgn m * (if i - 2 * m = 0 ∧ E - 2 * m - T m = 0 then 1 else 0) = 0 :=
      sum_eq_zero fun m _ => by
        rw [if_neg (show ¬(i - 2 * m = 0 ∧ E - 2 * m - T m = 0) by omega), mul_zero]
    have hB : ∑ m ∈ Icc (-Mw 2 i E) (Mw 2 i E),
        sgn m * (if i - 2 * m = 2 ∧ E - 2 * m - T m = 1 then 1 else 0) = 0 :=
      sum_eq_zero fun m _ => by
        rw [if_neg (show ¬(i - 2 * m = 2 ∧ E - 2 * m - T m = 1) by omega), mul_zero]
    rw [hA, hB]; unfold inh2; rw [if_neg hi]; ring

/-- **Dyson's mod 5 rank conjecture, unconditionally.** For every `k`, the partitions of
`5k + 4` are equidistributed over the five rank classes mod 5. -/
theorem dysonRank5 : DysonRank5 := dysonRank5_of_fe fe1_Fk fe2_Fk

end OPAC001.DysonMap
