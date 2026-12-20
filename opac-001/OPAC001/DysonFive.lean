/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Dyson's mod 5 rank conjecture from Garvan's identities (2.18) and (2.20)

Let `G c e` be the number of partitions of `e` with rank `≤ c`, `T m = m(m − 1)/2`, and

  `F_k i e = Σ_m (−1)^m G (i − k m) (e − T m)`,

the coefficient of `z^i q^e` in `j(z^k; q) · Σ_c G_c z^c = j(z^k; q) R(z; q)/(1 − z)` with
`j(x; q) = Σ_m (−1)^m x^m q^{m(m−1)/2}`; by the triple product this is
`(1 + … + z^{k−1})(z^k q)∞ (z^{−k} q)∞ (q)∞ R(z; q)`. Garvan's identities (2.18) and (2.20) say
`2 F₁ = K` and `F₂ = L`, where `K`, `L` are the coefficients of his double sums `2H₁₈`, `H₂₀`
(`OPAC001.HeckeFE`).

**Theorem (`dysonRank5_of_garvan`).** `2 F₁ = K` and `F₂ = L` imply `DysonRank5`.

The proof is elementary: `(1 − z) F_k = j(z^k) R` term by term; at a fifth root of unity
`(1 + z) j(z) − j(z²)` collapses (pairing `m ↔ 1 − m`) to `(z² + 2z³ − 2z⁴ − 1)` times a sum over
`m ≡ 2 (mod 5)`, all with exponents `≡ 1 (mod 5)`; the exponent-`≡ 0` part of `(1 + z) 2H₁₈ − 2H₂₀`
vanishes (`OPAC001.HeckeOrbit.hecke_orbit_cancel`); induction on `k` then gives
`(z² + 2z³ − 2z⁴ − 1) · N(·, 5, 5k + 4) = 0` in `ℤ[z]/(z⁵ − 1)`, whose only solutions are constant.

Combined with `OPAC001.HeckeFE.eq_H18_of_fe1` and `eq_H20_of_fe2`, Dyson's mod 5 conjecture
follows from the functional equations of `F₁`, `F₂` (`dysonRank5_of_fe`).
-/
import OPAC001.Rank
import OPAC001.HeckeFE
import OPAC001.HeckeOrbit

namespace OPAC001.DysonFive

open Finset OPAC001.HeckeFE

/-! ### Rank counts -/

/-- `|rank p| ≤ n`. -/
theorem abs_rank_le {n : ℕ} (p : Nat.Partition n) : |rank p| ≤ n := by
  unfold rank
  have h1 : p.parts.sup ≤ n :=
    calc p.parts.sup ≤ p.parts.sum := Multiset.sup_le.2 fun a ha => Multiset.le_sum_of_mem ha
      _ = n := p.parts_sum
  have h2 : Multiset.card p.parts ≤ n := by
    have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
    rw [p.parts_sum] at this
    simpa using this
  rw [abs_le]
  constructor <;> omega

/-- Number of partitions of `e` with rank `c`. -/
def Nr (c e : ℤ) : ℤ :=
  if 0 ≤ e then ((univ.filter fun p : Nat.Partition e.toNat => rank p = c).card : ℤ) else 0

/-- Number of partitions of `e` with rank `≤ c`. -/
def Gr (c e : ℤ) : ℤ :=
  if 0 ≤ e then ((univ.filter fun p : Nat.Partition e.toNat => rank p ≤ c).card : ℤ) else 0

/-- Number of partitions of `e` with rank `≡ s (mod 5)`. -/
def N5 (s : ZMod 5) (e : ℤ) : ℤ :=
  if 0 ≤ e then ((univ.filter fun p : Nat.Partition e.toNat => ((rank p : ℤ) : ZMod 5) = s).card : ℤ)
  else 0

theorem Gr_sub (c e : ℤ) : Gr c e - Gr (c - 1) e = Nr c e := by
  unfold Gr Nr
  split_ifs with he
  · have := filter_card_add_filter_neg_card_eq_card (s := univ.filter fun p : Nat.Partition e.toNat =>
      rank p ≤ c) (fun p => rank p ≤ c - 1)
    rw [filter_filter, filter_filter] at this
    have e1 : (univ.filter fun p : Nat.Partition e.toNat => rank p ≤ c ∧ rank p ≤ c - 1) =
        univ.filter fun p => rank p ≤ c - 1 := filter_congr fun p _ => by constructor <;> intro h <;> omega
    have e2 : (univ.filter fun p : Nat.Partition e.toNat => rank p ≤ c ∧ ¬ rank p ≤ c - 1) =
        univ.filter fun p => rank p = c := filter_congr fun p _ => by constructor <;> intro h <;> omega
    rw [e1, e2] at this
    omega
  · ring

theorem Nr_eq_zero {c e : ℤ} (h : |e| < |c|) : Nr c e = 0 := by
  unfold Nr
  split_ifs with he
  · norm_cast
    rw [card_eq_zero]
    refine filter_eq_empty_iff.2 fun p _ hp => ?_
    have h' : |rank p| ≤ e := by
      have := abs_rank_le p; rwa [Int.toNat_of_nonneg he] at this
    have hee : |e| = e := abs_of_nonneg he
    rw [hp] at h'
    omega
  · rfl

/-- `N(s, 5, e) = Σ_{c ≡ s} N(c, e)`. -/
theorem sum_Nr_mod (e : ℤ) (s : ZMod 5) {S : ℤ} (hS : |e| ≤ S) :
    ∑ c ∈ (Icc (-S) S).filter (fun c : ℤ => (c : ZMod 5) = s), Nr c e = N5 s e := by
  unfold Nr N5
  split_ifs with he
  · rw [card_eq_sum_card_fiberwise (f := fun p : Nat.Partition e.toNat => rank p)
      (t := (Icc (-S) S).filter (fun c : ℤ => (c : ZMod 5) = s))]
    · push_cast
      refine sum_congr rfl fun c hc => ?_
      rw [filter_filter]
      congr 2
      refine filter_congr fun p _ => ?_
      constructor
      · intro h; exact ⟨by rw [h]; exact (mem_filter.1 hc).2, h⟩
      · intro h; exact h.2
    · intro p hp
      have h' : |rank p| ≤ e := by
        have := abs_rank_le p; rwa [Int.toNat_of_nonneg he] at this
      have hee : |e| = e := abs_of_nonneg he
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ, true_and, mem_Icc] at hp ⊢
      refine ⟨?_, hp⟩
      have := abs_le.1 h'
      constructor <;> linarith
  · simp

/-- Reducing a shifted rank count mod 5. -/
theorem red_Nr (a n : ℤ) (s : ZMod 5) {M : ℤ} (hM : |a| + |n| ≤ M) :
    ∑ i ∈ (Icc (-M) M).filter (fun i : ℤ => (i : ZMod 5) = s), Nr (i - a) n = N5 (s - a) n := by
  have himg : ∑ i ∈ (Icc (-M) M).filter (fun i : ℤ => (i : ZMod 5) = s), Nr (i - a) n =
      ∑ c ∈ ((Icc (-M) M).filter (fun i : ℤ => (i : ZMod 5) = s)).image (fun i => i - a), Nr c n :=
    (sum_image (f := fun c => Nr c n) (g := fun i : ℤ => i - a)
      fun x _ y _ h => by simp only at h; linarith).symm
  rw [himg, ← sum_Nr_mod n (s - a) (le_refl |n|)]
  symm
  have ha1 : -|a| ≤ a := neg_abs_le a
  have ha2 : a ≤ |a| := le_abs_self a
  apply sum_subset
  · intro c hc
    simp only [mem_filter, mem_Icc, mem_image] at hc ⊢
    refine ⟨c + a, ⟨⟨by omega, by omega⟩, by push_cast; rw [hc.2]; ring⟩, by ring⟩
  · intro c hc hcn
    simp only [mem_image, mem_filter, mem_Icc] at hc hcn
    obtain ⟨i, ⟨⟨h1, h2⟩, hi⟩, rfl⟩ := hc
    apply Nr_eq_zero
    by_contra hcon
    push_neg at hcon
    apply hcn
    exact ⟨abs_le.1 hcon, by push_cast; rw [hi]⟩

/-- If `n < 0` there are no partitions. -/
theorem Nr_neg {c e : ℤ} (he : e < 0) : Nr c e = 0 := by unfold Nr; rw [if_neg (by omega)]
theorem N5_neg {s : ZMod 5} {e : ℤ} (he : e < 0) : N5 s e = 0 := by unfold N5; rw [if_neg (by omega)]

/-- Reducing a shifted rank count mod 5 (any `n`). -/
theorem red_Nr' (a n : ℤ) (s : ZMod 5) {M : ℤ} (hM : 0 ≤ n → |a| + n ≤ M) :
    ∑ i ∈ (Icc (-M) M).filter (fun i : ℤ => (i : ZMod 5) = s), Nr (i - a) n = N5 (s - a) n := by
  rcases lt_or_le n 0 with hn | hn
  · rw [N5_neg hn]; exact sum_eq_zero fun i _ => Nr_neg hn
  · exact red_Nr a n s (by rw [abs_of_nonneg hn]; exact hM hn)

/-! ### The families `F_k` -/

/-- `T m = m(m − 1)/2`. -/
def T (m : ℤ) : ℤ := m * (m - 1) / 2

theorem T_one_sub (m : ℤ) : T (1 - m) = T m := by
  unfold T; rw [show (1 - m) * (1 - m - 1) = m * (m - 1) by ring]

theorem T_ge (m : ℤ) : |m| - 1 ≤ T m := by
  unfold T
  have : 2 * (|m| - 1) ≤ m * (m - 1) := by
    rcases abs_cases m with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h]; rcases le_or_lt m 1 with h1 | h1
      · nlinarith
      · nlinarith
    · rw [h]; nlinarith
  omega

/-- The summation window for `m`. -/
def win (e : ℤ) : Finset ℤ := Icc (-(|e| + 1)) (|e| + 1)

/-- `F_k i e = Σ_m (−1)^m G (i − k m) (e − T m)`: the coefficient of `z^i q^e` in
`j(z^k; q) R(z; q)/(1 − z)`. -/
def Fk (k i e : ℤ) : ℤ := ∑ m ∈ win e, sgn m * Gr (i - k * m) (e - T m)

theorem Fk_sub (k i e : ℤ) :
    Fk k i e - Fk k (i - 1) e = ∑ m ∈ win e, sgn m * Nr (i - k * m) (e - T m) := by
  unfold Fk; rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sub, show i - 1 - k * m = (i - k * m) - 1 by ring, Gr_sub]

/-! ### Supports of `K`, `L` -/

theorem regA_bd {e : ℤ} {p : ℤ × ℤ} (hp : p ∈ regA e) :
    0 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ≤ 8 * |e| + 8 := by
  obtain ⟨h1, h2, h3⟩ := mem_regA.1 hp
  have h1' : 2 * |p.2| ≤ p.1 := by rw [abs_of_nonneg h1]; exact h2
  obtain ⟨he, hn⟩ := bound20 h1' h3
  exact ⟨h1, h2, by rw [abs_of_nonneg he]; exact hn⟩

theorem regB_bd {e : ℤ} {p : ℤ × ℤ} (hp : p ∈ regB e) :
    1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ≤ 8 * |e| + 8 := by
  obtain ⟨h1, h2, h3⟩ := mem_regB.1 hp
  have hB : eA p.1 (-p.2) = 2 * e := by simp only [eA, eB] at h3 ⊢; linarith
  have h1' : 2 * |(-p.2)| ≤ p.1 := by rw [abs_neg, abs_of_nonneg (by omega)]; exact h2
  obtain ⟨he, hn⟩ := bound20 h1' hB
  exact ⟨h1, h2, by rw [abs_of_nonneg he]; exact hn⟩

theorem reg20_bd {e : ℤ} {p : ℤ × ℤ} (hp : p ∈ reg20 e) :
    2 * p.2 ≤ p.1 ∧ -(2 * p.2) ≤ p.1 ∧ p.1 ≤ 8 * |e| + 8 := by
  obtain ⟨h1, h2, h3⟩ := mem_reg20.1 hp
  have h1' : 2 * |p.2| ≤ p.1 := by
    rcases abs_cases p.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> omega
  obtain ⟨he, hn⟩ := bound20 h1' h3
  exact ⟨h1, h2, by rw [abs_of_nonneg he]; exact hn⟩

theorem big_cases {i e : ℤ} (h : 20 * |e| + 21 < |i|) :
    20 * |e| + 21 < i ∨ i < -(20 * |e| + 21) := by
  rcases abs_cases i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at h <;> omega

theorem K_eq_zero {i e : ℤ} (h : 20 * |e| + 21 < |i|) : K i e = 0 := by
  have hi := big_cases h
  have he := abs_nonneg e
  have hA1 : sA1 i e = 0 := sum_eq_zero fun p hp => by
    obtain ⟨hpA, hpi⟩ := mem_filter.1 hp; have := regA_bd hpA; exfalso; omega
  have hA2 : sA2 i e = 0 := sum_eq_zero fun p hp => by
    obtain ⟨hpA, hpi⟩ := mem_filter.1 hp; have := regA_bd hpA; exfalso; omega
  have hB1 : sB1 i e = 0 := sum_eq_zero fun p hp => by
    obtain ⟨hpA, hpi⟩ := mem_filter.1 hp; have := regB_bd hpA; exfalso; omega
  have hB2 : sB2 i e = 0 := sum_eq_zero fun p hp => by
    obtain ⟨hpA, hpi⟩ := mem_filter.1 hp; have := regB_bd hpA; exfalso; omega
  simp [K, hA1, hA2, hB1, hB2]

theorem L_eq_zero {i e : ℤ} (h : 20 * |e| + 21 < |i|) : L i e = 0 := by
  have hi := big_cases h
  have he := abs_nonneg e
  have hP : sP i e = 0 := sum_eq_zero fun p hp => by
    obtain ⟨hpA, hpi⟩ := mem_filter.1 hp; have := reg20_bd hpA; exfalso; omega
  have hM : sM i e = 0 := sum_eq_zero fun p hp => by
    obtain ⟨hpA, hpi⟩ := mem_filter.1 hp; have := reg20_bd hpA; exfalso; omega
  simp [L, hP, hM]

/-! ### Reduction mod 5 over a window -/

/-- The window for reductions. -/
def Bw (e : ℤ) : ℤ := 40 * |e| + 60

/-- `Σ_{i ≡ r} X i` over the window. -/
def red (X : ℤ → ℤ) (e : ℤ) (r : ZMod 5) : ℤ :=
  ∑ i ∈ (Icc (-Bw e) (Bw e)).filter (fun i : ℤ => (i : ZMod 5) = r), X i

theorem red_add (X Y : ℤ → ℤ) (e : ℤ) (r : ZMod 5) :
    red (fun i => X i + Y i) e r = red X e r + red Y e r := sum_add_distrib
theorem red_sub (X Y : ℤ → ℤ) (e : ℤ) (r : ZMod 5) :
    red (fun i => X i - Y i) e r = red X e r - red Y e r := sum_sub_distrib
theorem red_mul (c : ℤ) (X : ℤ → ℤ) (e : ℤ) (r : ZMod 5) :
    red (fun i => c * X i) e r = c * red X e r := (mul_sum _ _ _).symm
theorem red_congr {X Y : ℤ → ℤ} (h : ∀ i, X i = Y i) (e : ℤ) (r : ZMod 5) :
    red X e r = red Y e r := sum_congr rfl fun i _ => h i

theorem red_shift (X : ℤ → ℤ) (e : ℤ) (r : ZMod 5) (hX : ∀ i, Bw e - 2 < |i| → X i = 0) :
    red (fun i => X (i - 1)) e r = red X e (r - 1) := by
  unfold red
  refine sum_bij_ne_zero (fun a _ _ => a - 1) ?_ ?_ ?_ ?_
  · intro a ha hne
    simp only [mem_filter, mem_Icc] at ha ⊢
    have hb : |a - 1| ≤ Bw e - 2 := by by_contra h; exact hne (hX _ (by omega))
    have := abs_le.1 hb
    exact ⟨⟨by omega, by omega⟩, by push_cast; rw [ha.2]⟩
  · intro a _ _ b _ _ h; simp only at h; linarith
  · intro b hb hne
    simp only [mem_filter, mem_Icc] at hb
    have hb' : |b| ≤ Bw e - 2 := by by_contra h; exact hne (hX _ (by omega))
    have := abs_le.1 hb'
    refine ⟨b + 1, ?_, by simpa using hne, by ring⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by push_cast; rw [hb.2]; ring⟩
  · intro a _ _; rfl

theorem red_fiber (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℤ) (w : ℤ × ℤ → ℤ) (e : ℤ) (r : ZMod 5)
    (hb : ∀ p ∈ S, |g p| ≤ Bw e) :
    red (fun i => ∑ p ∈ S.filter (fun p => g p = i), w p) e r =
      ∑ p ∈ S, w p * (if r = ((g p : ℤ) : ZMod 5) then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter (fun p => r = ((g p : ℤ) : ZMod 5))]
  unfold red
  rw [← sum_fiberwise_of_maps_to (s := S.filter (fun p => r = ((g p : ℤ) : ZMod 5))) (g := g)
    (t := (Icc (-Bw e) (Bw e)).filter (fun i : ℤ => (i : ZMod 5) = r))]
  · refine sum_congr rfl fun i hi => ?_
    rw [filter_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [mem_filter]
    have hir := (mem_filter.1 hi).2
    constructor
    · rintro ⟨hpS, hg⟩; exact ⟨hpS, by rw [hg]; exact hir.symm, hg⟩
    · rintro ⟨hpS, -, hg⟩; exact ⟨hpS, hg⟩
  · intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    have := abs_le.1 (hb p hp.1)
    exact ⟨⟨this.1, this.2⟩, hp.2.symm⟩

/-! ### Bridge to `OPAC001.HeckeOrbit` -/

theorem sgn_HO (k : ℤ) : HeckeOrbit.sgn k = sgn k := by
  unfold HeckeOrbit.sgn HeckeOrbit.sgn2 sgn
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; omega
  · rw [if_neg h, if_neg]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; omega

theorem regA_HO (e : ℕ) : HeckeOrbit.regA e = regA (e : ℤ) := by
  ext p; rw [HeckeOrbit.mem_regA, mem_regA]; simp only [HeckeOrbit.eA, eA]

theorem regB_HO (e : ℕ) : HeckeOrbit.regB e = regB (e : ℤ) := by
  ext p; rw [HeckeOrbit.mem_regB, mem_regB]; simp only [HeckeOrbit.eB, eB]

theorem reg20_HO (e : ℕ) : HeckeOrbit.reg20 e = reg20 (e : ℤ) := by
  have hbox : HeckeOrbit.box e = box (e : ℤ) := by
    simp only [HeckeOrbit.box, HeckeFE.box, Nat.abs_cast]
  unfold HeckeOrbit.reg20 reg20
  rw [hbox]
  refine filter_congr fun p _ => ?_
  have h : 2 * |p.2| ≤ p.1 ↔ 2 * p.2 ≤ p.1 ∧ -(2 * p.2) ≤ p.1 := by
    rcases abs_cases p.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> omega
  simp only [HeckeOrbit.eA, eA]
  rw [h, and_assoc]

theorem mono_apply (a : ℤ) (r : ZMod 5) :
    HeckeOrbit.mono a r = if r = ((a : ℤ) : ZMod 5) then 1 else 0 := by
  simp only [HeckeOrbit.mono, HeckeOrbit.mono5, Pi.single_apply]

theorem red_K (e : ℕ) (r : ZMod 5) : red (fun i => K i e) e r = HeckeOrbit.c18 e r := by
  have hA1 : red (fun i => sA1 i e) e r =
      ∑ p ∈ regA (e : ℤ), sgn (p.1 + p.2) * (if r = ((p.1 - 3 * p.2 : ℤ) : ZMod 5) then 1 else 0) :=
    red_fiber (regA (e : ℤ)) (fun p => p.1 - 3 * p.2) (fun p => sgn (p.1 + p.2)) e r
      fun p hp => by
        dsimp only
        have := regA_bd hp; have := abs_nonneg (e : ℤ)
        rw [abs_le]; unfold Bw; constructor <;> omega
  have hA2 : red (fun i => sA2 i e) e r =
      ∑ p ∈ regA (e : ℤ), sgn (p.1 + p.2) * (if r = ((3 * p.2 - p.1 : ℤ) : ZMod 5) then 1 else 0) :=
    red_fiber (regA (e : ℤ)) (fun p => 3 * p.2 - p.1) (fun p => sgn (p.1 + p.2)) e r
      fun p hp => by
        dsimp only
        have := regA_bd hp; have := abs_nonneg (e : ℤ)
        rw [abs_le]; unfold Bw; constructor <;> omega
  have hB1 : red (fun i => sB1 i e) e r =
      ∑ p ∈ regB (e : ℤ), sgn (p.1 + p.2) *
        (if r = ((p.1 - 3 * p.2 + 1 : ℤ) : ZMod 5) then 1 else 0) :=
    red_fiber (regB (e : ℤ)) (fun p => p.1 - 3 * p.2 + 1) (fun p => sgn (p.1 + p.2)) e r
      fun p hp => by
        dsimp only
        have := regB_bd hp; have := abs_nonneg (e : ℤ)
        rw [abs_le]; unfold Bw; constructor <;> omega
  have hB2 : red (fun i => sB2 i e) e r =
      ∑ p ∈ regB (e : ℤ), sgn (p.1 + p.2) *
        (if r = ((3 * p.2 - p.1 - 1 : ℤ) : ZMod 5) then 1 else 0) :=
    red_fiber (regB (e : ℤ)) (fun p => 3 * p.2 - p.1 - 1) (fun p => sgn (p.1 + p.2)) e r
      fun p hp => by
        dsimp only
        have := regB_bd hp; have := abs_nonneg (e : ℤ)
        rw [abs_le]; unfold Bw; constructor <;> omega
  unfold K
  rw [red_add, red_add, red_add, hA1, hA2, hB1, hB2]
  simp only [HeckeOrbit.c18, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mono_apply, sgn_HO, regA_HO, regB_HO, mul_add, sum_add_distrib]
  ring

theorem red_L (e : ℕ) (r : ZMod 5) : red (fun i => L i e) e r = HeckeOrbit.c20 e r := by
  have hP : red (fun i => sP i e) e r =
      ∑ p ∈ reg20 (e : ℤ), sgn (p.1 + p.2) * (if r = ((p.1 + 1 : ℤ) : ZMod 5) then 1 else 0) :=
    red_fiber (reg20 (e : ℤ)) (fun p => p.1 + 1) (fun p => sgn (p.1 + p.2)) e r
      fun p hp => by
        dsimp only
        have := reg20_bd hp; have := abs_nonneg (e : ℤ)
        rw [abs_le]; unfold Bw; constructor <;> omega
  have hM : red (fun i => sM i e) e r =
      ∑ p ∈ reg20 (e : ℤ), sgn (p.1 + p.2) * (if r = ((-p.1 : ℤ) : ZMod 5) then 1 else 0) :=
    red_fiber (reg20 (e : ℤ)) (fun p => -p.1) (fun p => sgn (p.1 + p.2)) e r
      fun p hp => by
        dsimp only
        have := reg20_bd hp; have := abs_nonneg (e : ℤ)
        rw [abs_le]; unfold Bw; constructor <;> omega
  unfold L
  rw [red_add, hP, hM]
  simp only [HeckeOrbit.c20, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mono_apply, sgn_HO, reg20_HO, mul_add, sum_add_distrib]

theorem abs_shift {i B : ℤ} (h : B + 1 < |i|) : B < |i - 1| := by
  rcases abs_cases i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (i - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    omega

/-! ### Garvan's identities reduced mod 5 -/

/-- From `2 F₁ = K`, `F₂ = L` and `hecke_orbit_cancel`: the residue sums of
`(1 + z)(1 − z) F₁ − (1 − z) F₂` vanish at every `q^e` with `5 ∣ e`. -/
theorem garvan_red (h18 : ∀ i e, 2 * Fk 1 i e = K i e) (h20 : ∀ i e, Fk 2 i e = L i e)
    (e : ℕ) (h5 : 5 ∣ e) (r : ZMod 5) :
    red (fun i => (Fk 1 i e - Fk 1 (i - 1) e) + (Fk 1 (i - 1) e - Fk 1 (i - 1 - 1) e) -
      (Fk 2 i e - Fk 2 (i - 1) e)) e r = 0 := by
  have hae := abs_nonneg (e : ℤ)
  have hK : ∀ i, Bw e - 2 < |i| → K i e = 0 := fun i h => K_eq_zero (by unfold Bw at h; omega)
  have hsupp : ∀ i, Bw e - 2 < |i| → K i e + K (i - 1) e - 2 * L i e = 0 := by
    intro i h
    rw [hK i h, K_eq_zero (abs_shift (by unfold Bw at h; omega)),
      L_eq_zero (by unfold Bw at h; omega)]
    ring
  have hY : ∀ r, red (fun i => K i e + K (i - 1) e - 2 * L i e) e r = 0 := by
    intro r
    have hc := congrFun (HeckeOrbit.hecke_orbit_cancel e h5) r
    simp only [HeckeOrbit.onePlusZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hc
    rw [red_sub, red_add, red_mul, red_shift (fun i => K i e) e r hK, red_K, red_K, red_L]
    linarith
  have hdiff := red_sub (fun i => K i e + K (i - 1) e - 2 * L i e)
    (fun i => K (i - 1) e + K (i - 1 - 1) e - 2 * L (i - 1) e) e r
  rw [red_shift (fun i => K i e + K (i - 1) e - 2 * L i e) e r hsupp, hY, hY, sub_zero] at hdiff
  have hpt : ∀ i, (K i e + K (i - 1) e - 2 * L i e) -
      (K (i - 1) e + K (i - 1 - 1) e - 2 * L (i - 1) e) =
      2 * ((Fk 1 i e - Fk 1 (i - 1) e) + (Fk 1 (i - 1) e - Fk 1 (i - 1 - 1) e) -
        (Fk 2 i e - Fk 2 (i - 1) e)) := by
    intro i
    rw [← h18 i, ← h18 (i - 1), ← h18 (i - 1 - 1), ← h20 i, ← h20 (i - 1)]
    ring
  rw [red_congr hpt, red_mul] at hdiff
  linarith

/-- Reducing `Σ_m (−1)^m N (i − a m) (e − T m)` mod 5. -/
theorem red_sumN (e : ℤ) (a : ℤ → ℤ) (ha : ∀ m ∈ win e, |a m| ≤ 3 * |e| + 3) (r : ZMod 5) :
    red (fun i => ∑ m ∈ win e, sgn m * Nr (i - a m) (e - T m)) e r =
      ∑ m ∈ win e, sgn m * N5 (r - ((a m : ℤ) : ZMod 5)) (e - T m) := by
  unfold red
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_sum]
  congr 1
  apply red_Nr'
  intro _
  have h1 := ha m hm
  have h2 := T_ge m
  have hm' : |m| ≤ |e| + 1 := by
    simp only [win, mem_Icc] at hm; rw [abs_le]; constructor <;> omega
  have h4 := le_abs_self e
  have h5 := abs_nonneg m
  have h6 := abs_nonneg e
  unfold Bw; omega

/-- The summand `(−1)^m [N(r − m) + N(r − 1 − m) − N(r − 2m)](e − T m)`. -/
def fT (e : ℤ) (r : ZMod 5) (m : ℤ) : ℤ :=
  sgn m * (N5 (r - ((1 * m : ℤ) : ZMod 5)) (e - T m) + N5 (r - ((1 + 1 * m : ℤ) : ZMod 5)) (e - T m)
    - N5 (r - ((2 * m : ℤ) : ZMod 5)) (e - T m))

theorem fT_neg {e : ℤ} {r : ZMod 5} {m : ℤ} (h : e - T m < 0) : fT e r m = 0 := by
  unfold fT; rw [N5_neg h, N5_neg h, N5_neg h]; ring

theorem star (h18 : ∀ i e, 2 * Fk 1 i e = K i e) (h20 : ∀ i e, Fk 2 i e = L i e)
    (e : ℕ) (h5 : 5 ∣ e) (r : ZMod 5) : ∑ m ∈ win (e : ℤ), fT e r m = 0 := by
  have hg := garvan_red h18 h20 e h5 r
  have hD : ∀ i, (Fk 1 i e - Fk 1 (i - 1) e) + (Fk 1 (i - 1) e - Fk 1 (i - 1 - 1) e) -
      (Fk 2 i e - Fk 2 (i - 1) e) =
      (∑ m ∈ win (e : ℤ), sgn m * Nr (i - 1 * m) (e - T m)) +
      (∑ m ∈ win (e : ℤ), sgn m * Nr (i - (1 + 1 * m)) (e - T m)) -
      ∑ m ∈ win (e : ℤ), sgn m * Nr (i - 2 * m) (e - T m) := by
    intro i
    have h2 : ∑ m ∈ win (e : ℤ), sgn m * Nr (i - 1 - 1 * m) (e - T m) =
        ∑ m ∈ win (e : ℤ), sgn m * Nr (i - (1 + 1 * m)) (e - T m) :=
      sum_congr rfl fun m _ => by rw [show i - 1 - 1 * m = i - (1 + 1 * m) by ring]
    rw [Fk_sub, Fk_sub, Fk_sub, h2]
  have hb : ∀ (c d : ℤ), |c| ≤ 2 → |d| ≤ 1 → ∀ m ∈ win (e : ℤ), |d + c * m| ≤ 3 * |(e : ℤ)| + 3 := by
    intro c d hc hd m hm
    have hm' : |m| ≤ |(e : ℤ)| + 1 := by
      simp only [win, mem_Icc] at hm; rw [abs_le]; constructor <;> omega
    calc |d + c * m| ≤ |d| + |c * m| := abs_add _ _
      _ = |d| + |c| * |m| := by rw [abs_mul]
      _ ≤ 1 + 2 * (|(e : ℤ)| + 1) := by
          gcongr
      _ ≤ 3 * |(e : ℤ)| + 3 := by have := abs_nonneg (e : ℤ); linarith
  have hb1 : ∀ m ∈ win (e : ℤ), |1 * m| ≤ 3 * |(e : ℤ)| + 3 := fun m hm => by
    simpa using hb 1 0 (by norm_num) (by norm_num) m hm
  have hb2 : ∀ m ∈ win (e : ℤ), |1 + 1 * m| ≤ 3 * |(e : ℤ)| + 3 := fun m hm =>
    hb 1 1 (by norm_num) (by norm_num) m hm
  have hb3 : ∀ m ∈ win (e : ℤ), |2 * m| ≤ 3 * |(e : ℤ)| + 3 := fun m hm => by
    simpa using hb 2 0 (by norm_num) (by norm_num) m hm
  rw [red_congr hD, red_sub, red_add, red_sumN _ (fun m => 1 * m) hb1,
    red_sumN _ (fun m => 1 + 1 * m) hb2, red_sumN _ (fun m => 2 * m) hb3] at hg
  unfold fT
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  linarith

/-! ### Pairing `m ↔ 1 − m` -/

/-- `Φ = (z² + 2z³ − 2z⁴ − 1) · N(·, 5, n)` in `ℤ[z]/(z⁵ − 1)`, coefficient of `z^r`. -/
def Φ (n : ℤ) (r : ZMod 5) : ℤ := N5 (r - 2) n + 2 * N5 (r - 3) n - 2 * N5 (r - 4) n - N5 r n

theorem Φ_neg {n : ℤ} (h : n < 0) (r : ZMod 5) : Φ n r = 0 := by
  unfold Φ; rw [N5_neg h, N5_neg h, N5_neg h, N5_neg h]; ring

/-- The `m ≡ 2 (mod 5)` summand. -/
def u (e : ℤ) (r : ZMod 5) (m : ℤ) : ℤ := if m % 5 = 2 then sgn m * Φ (e - T m) r else 0

theorem cast5 {x : ℤ} (c : ℤ) (h : x % 5 = c) : ((x : ℤ) : ZMod 5) = ((c : ℤ) : ZMod 5) := by
  have h' : x % ((5 : ℕ) : ℤ) = c := by exact_mod_cast h
  rw [← ZMod.intCast_mod x 5, h']

theorem pair_pt (e : ℤ) (r : ZMod 5) (m : ℤ) :
    fT e r m + fT e r (1 - m) = u e r m + u e r (1 - m) := by
  have hs : sgn (1 - m) = -sgn m := sgn_eq_neg (by omega)
  unfold fT u Φ
  rw [T_one_sub, hs]
  have h5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h
  · rw [cast5 0 (show (1 * m) % 5 = 0 by omega), cast5 1 (show (1 + 1 * m) % 5 = 1 by omega),
      cast5 0 (show (2 * m) % 5 = 0 by omega), cast5 1 (show (1 * (1 - m)) % 5 = 1 by omega),
      cast5 2 (show (1 + 1 * (1 - m)) % 5 = 2 by omega),
      cast5 2 (show (2 * (1 - m)) % 5 = 2 by omega),
      if_neg (show ¬ (m % 5 = 2) by omega), if_neg (show ¬ ((1 - m) % 5 = 2) by omega)]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero]
    ring
  · rw [cast5 1 (show (1 * m) % 5 = 1 by omega), cast5 2 (show (1 + 1 * m) % 5 = 2 by omega),
      cast5 2 (show (2 * m) % 5 = 2 by omega), cast5 0 (show (1 * (1 - m)) % 5 = 0 by omega),
      cast5 1 (show (1 + 1 * (1 - m)) % 5 = 1 by omega),
      cast5 0 (show (2 * (1 - m)) % 5 = 0 by omega),
      if_neg (show ¬ (m % 5 = 2) by omega), if_neg (show ¬ ((1 - m) % 5 = 2) by omega)]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero]
    ring
  · rw [cast5 2 (show (1 * m) % 5 = 2 by omega), cast5 3 (show (1 + 1 * m) % 5 = 3 by omega),
      cast5 4 (show (2 * m) % 5 = 4 by omega), cast5 4 (show (1 * (1 - m)) % 5 = 4 by omega),
      cast5 0 (show (1 + 1 * (1 - m)) % 5 = 0 by omega),
      cast5 3 (show (2 * (1 - m)) % 5 = 3 by omega),
      if_pos h, if_neg (show ¬ ((1 - m) % 5 = 2) by omega)]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero]
    ring
  · rw [cast5 3 (show (1 * m) % 5 = 3 by omega), cast5 4 (show (1 + 1 * m) % 5 = 4 by omega),
      cast5 1 (show (2 * m) % 5 = 1 by omega), cast5 3 (show (1 * (1 - m)) % 5 = 3 by omega),
      cast5 4 (show (1 + 1 * (1 - m)) % 5 = 4 by omega),
      cast5 1 (show (2 * (1 - m)) % 5 = 1 by omega),
      if_neg (show ¬ (m % 5 = 2) by omega), if_neg (show ¬ ((1 - m) % 5 = 2) by omega)]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero]
    ring
  · rw [cast5 4 (show (1 * m) % 5 = 4 by omega), cast5 0 (show (1 + 1 * m) % 5 = 0 by omega),
      cast5 3 (show (2 * m) % 5 = 3 by omega), cast5 2 (show (1 * (1 - m)) % 5 = 2 by omega),
      cast5 3 (show (1 + 1 * (1 - m)) % 5 = 3 by omega),
      cast5 4 (show (2 * (1 - m)) % 5 = 4 by omega),
      if_neg (show ¬ (m % 5 = 2) by omega), if_pos (show (1 - m) % 5 = 2 by omega)]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero]
    ring

theorem sum_pair (A : ℤ) (f g : ℤ → ℤ) (h : ∀ m, f m + f (1 - m) = g m + g (1 - m)) :
    ∑ m ∈ Icc (-A) (A + 1), f m = ∑ m ∈ Icc (-A) (A + 1), g m := by
  have refl : ∀ v : ℤ → ℤ, ∑ m ∈ Icc (-A) (A + 1), v (1 - m) = ∑ m ∈ Icc (-A) (A + 1), v m := by
    intro v
    exact sum_nbij' (fun m => 1 - m) (fun m => 1 - m)
      (by intro a ha; simp only [mem_Icc] at ha ⊢; omega)
      (by intro a ha; simp only [mem_Icc] at ha ⊢; omega)
      (by intro a _; ring) (by intro a _; ring) (by intro a _; rfl)
  have h2 : ∑ m ∈ Icc (-A) (A + 1), (f m + f (1 - m)) =
      ∑ m ∈ Icc (-A) (A + 1), (g m + g (1 - m)) := sum_congr rfl fun m _ => h m
  rw [sum_add_distrib, sum_add_distrib, refl f, refl g] at h2
  linarith

theorem H_of_star (hstar : ∀ e : ℕ, 5 ∣ e → ∀ r, ∑ m ∈ win (e : ℤ), fT e r m = 0)
    (e : ℕ) (h5 : 5 ∣ e) (r : ZMod 5) :
    ∑ m ∈ (Icc (-((e : ℤ) + 1)) ((e : ℤ) + 1 + 1)).filter (fun m => m % 5 = 2),
      sgn m * Φ ((e : ℤ) - T m) r = 0 := by
  rw [sum_filter]
  change ∑ m ∈ Icc (-((e : ℤ) + 1)) ((e : ℤ) + 1 + 1), u e r m = 0
  rw [← sum_pair ((e : ℤ) + 1) (fT e r) (u e r) (pair_pt e r)]
  have hsub := sum_subset (f := fT (e : ℤ) r) (s₁ := win (e : ℤ))
    (s₂ := Icc (-((e : ℤ) + 1)) ((e : ℤ) + 1 + 1))
    (by intro x hx; simp only [win, mem_Icc, Nat.abs_cast] at hx ⊢; omega)
    (by
      intro x hx hx'
      simp only [win, mem_Icc, Nat.abs_cast] at hx hx'
      have hT := T_ge x
      have hx2 : |x| = x := abs_of_nonneg (by omega)
      exact fT_neg (by omega))
  rw [← hsub]
  exact hstar e h5 r

/-! ### Induction -/

theorem T_mod (b : ℤ) (h : b % 5 = 2) (hne : b ≠ 2) : 6 ≤ T b ∧ T b % 5 = 1 := by
  have hq : b = 5 * (b / 5) + 2 := by omega
  have hq0 : b / 5 ≠ 0 := by omega
  have h1 : b * (b - 1) = 25 * ((b / 5) * (b / 5)) + 15 * (b / 5) + 2 := by
    conv_lhs => rw [hq]
    ring
  have h3 : ((b / 5) * (b / 5) + b / 5) % 2 = 0 := by
    have := Int.even_mul_succ_self (b / 5)
    rw [Int.even_iff] at this
    rw [show (b / 5) * (b / 5) + b / 5 = (b / 5) * (b / 5 + 1) by ring]
    exact this
  have h4 : 1 ≤ (b / 5) * (b / 5) := by
    rcases lt_or_gt_of_ne hq0 with hl | hl <;> nlinarith
  have h5 : -(b / 5) ≤ (b / 5) * (b / 5) := by nlinarith
  unfold T
  generalize b * (b - 1) = t at h1 ⊢
  generalize (b / 5) * (b / 5) = s at h1 h3 h4 h5
  omega

theorem phi_zero (H : ∀ e : ℕ, 5 ∣ e → ∀ r,
      ∑ m ∈ (Icc (-((e : ℤ) + 1)) ((e : ℤ) + 1 + 1)).filter (fun m => m % 5 = 2),
        sgn m * Φ ((e : ℤ) - T m) r = 0) (k : ℕ) (r : ZMod 5) :
    Φ (5 * (k : ℤ) + 4) r = 0 := by
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
  have h := H (5 * k + 5) ⟨k + 1, by ring⟩ r
  push_cast at h
  rw [sum_eq_single_of_mem 2] at h
  · have hT : T 2 = 1 := by unfold T; norm_num
    have hs : sgn 2 = 1 := by unfold sgn; norm_num
    rw [hT, hs, one_mul, show (5 * (k : ℤ) + 5 - 1) = 5 * k + 4 by ring] at h
    exact h
  · simp only [mem_filter, mem_Icc]; omega
  · intro b hb hne
    obtain ⟨_, hb5⟩ := mem_filter.1 hb
    obtain ⟨hT6, hT5⟩ := T_mod b hb5 hne
    rcases lt_or_le (5 * (k : ℤ) + 5 - T b) 0 with hn | hn
    · rw [Φ_neg hn, mul_zero]
    · have hj0 : 0 ≤ (5 * (k : ℤ) + 5 - T b - 4) / 5 := by omega
      have hjj := Int.toNat_of_nonneg hj0
      have hjk : ((5 * (k : ℤ) + 5 - T b - 4) / 5).toNat < k := by omega
      rw [show 5 * (k : ℤ) + 5 - T b =
        5 * (((5 * (k : ℤ) + 5 - T b - 4) / 5).toNat : ℤ) + 4 by omega, ih _ hjk r, mul_zero]

/-! ### Conclusion -/

theorem const_of_phi (x : ZMod 5 → ℤ)
    (h : ∀ r, x (r - 2) + 2 * x (r - 3) - 2 * x (r - 4) - x r = 0) (a b : ZMod 5) :
    x a = x b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [show (0 : ZMod 5) - 2 = 3 from rfl, show (0 : ZMod 5) - 3 = 2 from rfl,
    show (0 : ZMod 5) - 4 = 1 from rfl, show (1 : ZMod 5) - 2 = 4 from rfl,
    show (1 : ZMod 5) - 3 = 3 from rfl, show (1 : ZMod 5) - 4 = 2 from rfl,
    show (2 : ZMod 5) - 2 = 0 from rfl, show (2 : ZMod 5) - 3 = 4 from rfl,
    show (2 : ZMod 5) - 4 = 3 from rfl, show (3 : ZMod 5) - 2 = 1 from rfl,
    show (3 : ZMod 5) - 3 = 0 from rfl, show (3 : ZMod 5) - 4 = 4 from rfl,
    show (4 : ZMod 5) - 2 = 2 from rfl, show (4 : ZMod 5) - 3 = 1 from rfl,
    show (4 : ZMod 5) - 4 = 0 from rfl] at h0 h1 h2 h3 h4
  have hall : ∀ c : ZMod 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by decide
  rcases hall a with rfl | rfl | rfl | rfl | rfl <;>
    rcases hall b with rfl | rfl | rfl | rfl | rfl <;> omega

theorem card_rankClass (n : ℕ) (a : ZMod 5) : ((rankClass 5 n a).card : ℤ) = N5 a n := by
  unfold N5 rankClass
  rw [if_pos (by positivity)]
  rfl

/-- **Dyson's mod 5 rank conjecture from Garvan's identities (2.18), (2.20)**, written as
`2 F₁ = K` and `F₂ = L` for the families `F_k` built from the rank counts. -/
theorem dysonRank5_of_garvan (h18 : ∀ i e, 2 * Fk 1 i e = K i e)
    (h20 : ∀ i e, Fk 2 i e = L i e) : DysonRank5 := by
  have H := H_of_star (star h18 h20)
  intro k a b
  have hc := const_of_phi (fun s => N5 s (5 * (k : ℤ) + 4))
    (fun r => by have := phi_zero H k r; unfold Φ at this; linarith) a b
  have ha := card_rankClass (5 * k + 4) a
  have hb := card_rankClass (5 * k + 4) b
  push_cast at ha hb
  simp only at hc
  exact_mod_cast ha.trans (hc.trans hb.symm)

/-! ### From the functional equations

`F₂(−1) = 0` and the vanishing of `F_k` in negative `q`-degree are proved here from the
definition of `F_k`, so Dyson's mod 5 conjecture follows from (FE₁) and (FE₂) alone. -/

theorem sgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn; split_ifs <;> omega

theorem sgn_ne_zero (a : ℤ) : sgn a ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

/-- Shifting an alternating sum of a function supported well inside the window. -/
theorem alt_shift (X : ℤ → ℤ) (s B : ℤ) (hX : ∀ i, B - |s| < |i| → X i = 0) :
    ∑ i ∈ Icc (-B) B, sgn i * X (i - s) = sgn s * ∑ i ∈ Icc (-B) B, sgn i * X i := by
  rw [mul_sum]
  have h2 := abs_nonneg s; have h3 := le_abs_self s; have h4 := neg_abs_le s
  refine sum_bij_ne_zero (fun a _ _ => a - s) ?_ ?_ ?_ ?_
  · intro a ha hne
    have hb : |a - s| ≤ B - |s| := by
      by_contra h; exact hne (by rw [hX _ (by omega), mul_zero])
    simp only [mem_Icc] at ha ⊢
    have h1 := abs_le.1 hb
    constructor <;> omega
  · intro a _ _ b _ _ h; simp only at h; linarith
  · intro b hb hne
    have hXb : X b ≠ 0 := fun h => hne (by rw [h]; ring)
    have hb' : |b| ≤ B - |s| := by
      by_contra h; exact hXb (hX _ (by omega))
    simp only [mem_Icc] at hb ⊢
    have h1 := abs_le.1 hb'
    refine ⟨b + s, ⟨by omega, by omega⟩, ?_, by ring⟩
    rw [show b + s - s = b by ring]
    exact mul_ne_zero (sgn_ne_zero _) hXb
  · intro a _ _
    simp only
    rw [show sgn a = sgn s * sgn (a - s) by rw [← sgn_add]; congr 1; ring]
    ring

/-- `p(e)`. -/
def Pt (e : ℤ) : ℤ := if 0 ≤ e then ((univ : Finset (Nat.Partition e.toNat)).card : ℤ) else 0

theorem Pt_neg {e : ℤ} (h : e < 0) : Pt e = 0 := by unfold Pt; rw [if_neg (by omega)]
theorem Gr_neg {c e : ℤ} (h : e < 0) : Gr c e = 0 := by unfold Gr; rw [if_neg (by omega)]

theorem Gr_high {c e : ℤ} (h : e ≤ c) : Gr c e = Pt e := by
  unfold Gr Pt
  split_ifs with he
  · rw [filter_true_of_mem]
    intro p _
    have := abs_rank_le p
    rw [Int.toNat_of_nonneg he] at this
    linarith [le_abs_self (rank p)]
  · rfl

theorem Gr_low {c e : ℤ} (h : c < -e) : Gr c e = 0 := by
  unfold Gr
  split_ifs with he
  · rw [filter_false_of_mem]
    · simp
    · intro p _
      have := abs_rank_le p
      rw [Int.toNat_of_nonneg he] at this
      have := neg_abs_le (rank p)
      omega
  · rfl

theorem T_nonneg (m : ℤ) : 0 ≤ T m := by
  unfold T
  have : 0 ≤ m * (m - 1) := by rcases le_or_lt m 0 with h | h <;> nlinarith
  exact Int.ediv_nonneg this (by norm_num)

/-- `Σ_m (−1)^m h(e − T m) = 0` (pairing `m ↔ 1 − m`). -/
theorem pair_zero (h : ℤ → ℤ) (hneg : ∀ n, n < 0 → h n = 0) (e : ℤ) :
    ∑ m ∈ win e, sgn m * h (e - T m) = 0 := by
  have hsub := sum_subset (f := fun m => sgn m * h (e - T m)) (s₁ := win e)
    (s₂ := Icc (-(|e| + 1)) (|e| + 1 + 1))
    (by intro x hx; simp only [win, mem_Icc] at hx ⊢; omega)
    (by
      intro x hx hx'
      simp only [win, mem_Icc] at hx hx'
      have hT := T_ge x
      have hx2 : |x| = x := abs_of_nonneg (by omega)
      have := le_abs_self e
      show sgn x * h (e - T x) = 0
      rw [hneg _ (by omega), mul_zero])
  rw [hsub, sum_pair (|e| + 1) _ (fun _ => 0)]
  · simp
  · intro m
    show sgn m * h (e - T m) + sgn (1 - m) * h (e - T (1 - m)) = 0 + 0
    rw [T_one_sub, sgn_eq_neg (show ((1 - m) - m) % 2 = 1 by omega)]
    ring

theorem Fk_neg {k i e : ℤ} (h : e < 0) : Fk k i e = 0 := by
  unfold Fk
  exact sum_eq_zero fun m _ => by
    rw [Gr_neg (show e - T m < 0 by have := T_nonneg m; omega), mul_zero]

theorem Fk_supp (k : ℤ) (hk : |k| ≤ 2) (i e : ℤ) (h : 3 * |e| + 3 < |i|) : Fk k i e = 0 := by
  rcases lt_or_le e 0 with he | he
  · exact Fk_neg he
  have hae : |e| = e := abs_of_nonneg he
  have hbd : ∀ m ∈ win e, |k * m| ≤ 2 * (|e| + 1) := by
    intro m hm
    have hm' : |m| ≤ |e| + 1 := by
      simp only [win, mem_Icc] at hm; rw [abs_le]; constructor <;> omega
    rw [abs_mul]; exact mul_le_mul hk hm' (abs_nonneg _) (by norm_num)
  rcases abs_cases i with ⟨hi, _⟩ | ⟨hi, _⟩
  · -- large `i`: every `G` is `p(e − T m)`
    have : Fk k i e = ∑ m ∈ win e, sgn m * Pt (e - T m) := by
      unfold Fk
      refine sum_congr rfl fun m hm => ?_
      have h1 := abs_le.1 (hbd m hm)
      have := T_nonneg m
      rw [Gr_high (by omega)]
    rw [this]; exact pair_zero Pt (fun n hn => Pt_neg hn) e
  · -- very negative `i`: every `G` vanishes
    unfold Fk
    refine sum_eq_zero fun m hm => ?_
    have h1 := abs_le.1 (hbd m hm)
    have := T_nonneg m
    rw [Gr_low (by omega), mul_zero]

/-- `F₂(−1) = 0`. -/
theorem alt_Fk2 (e : ℤ) : ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * Fk 2 i e = 0 := by
  rcases lt_or_le e 0 with he | he
  · exact sum_eq_zero fun i _ => by rw [Fk_neg he, mul_zero]
  have hae := abs_nonneg e
  have hsh := alt_shift (fun i => Fk 2 i e) 1 (8 * |e| + 9)
    (fun i hi => Fk_supp 2 (by norm_num) i e (by rw [abs_one] at hi; omega))
  have hs1 : sgn 1 = -1 := by unfold sgn; norm_num
  rw [hs1] at hsh
  simp only at hsh
  have hD : ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * (Fk 2 i e - Fk 2 (i - 1) e) =
      ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9),
        sgn i * ∑ m ∈ win e, sgn m * Nr (i - 2 * m) (e - T m) :=
    sum_congr rfl fun i _ => by rw [Fk_sub]
  have hin : ∀ m ∈ win e,
      ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * (sgn m * Nr (i - 2 * m) (e - T m)) =
        sgn m * ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * Nr i (e - T m) := by
    intro m hm
    have hm' : |m| ≤ |e| + 1 := by
      simp only [win, mem_Icc] at hm; rw [abs_le]; constructor <;> omega
    have hsh2 := alt_shift (fun c => Nr c (e - T m)) (2 * m) (8 * |e| + 9) (by
      intro c hc
      simp only
      rcases lt_or_le (e - T m) 0 with hn | hn
      · exact Nr_neg hn
      · apply Nr_eq_zero
        have := T_nonneg m
        have := le_abs_self e
        rw [abs_of_nonneg hn]
        rw [abs_mul, abs_two] at hc
        omega)
    have hs2 : sgn (2 * m) = 1 := by
      rw [sgn_eq (show (2 * m - 0) % 2 = 0 by omega)]; unfold sgn; norm_num
    rw [hs2, one_mul] at hsh2
    simp only at hsh2
    rw [← hsh2, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hL : ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * (Fk 2 i e - Fk 2 (i - 1) e) =
      2 * ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * Fk 2 i e := by
    simp only [mul_sub, sum_sub_distrib]; rw [hsh]; ring
  have hR : ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9),
      sgn i * ∑ m ∈ win e, sgn m * Nr (i - 2 * m) (e - T m) = 0 := by
    simp only [mul_sum]
    rw [sum_comm, sum_congr rfl hin]
    exact pair_zero (fun n => ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * Nr i n)
      (fun n hn => sum_eq_zero fun i _ => by rw [Nr_neg hn, mul_zero]) e
  linarith

/-- **Dyson's mod 5 rank conjecture from the functional equations (FE₁), (FE₂)** of
`F₁ = (zq)∞(z⁻¹q)∞(q)∞ R(z; q)` and `F₂ = (1 + z)(z²q)∞(z⁻²q)∞(q)∞ R(z; q)`, stated for the
families `F_k` built from the rank counts (`OPAC001.HeckeFE` gives the coefficient form). -/
theorem dysonRank5_of_fe
    (fe1 : ∀ i E, Fk 1 i (E - i) = Fk 1 (i - 2) (E - 1) - inh1 i E)
    (fe2 : ∀ i E, Fk 2 i (E - i) = -Fk 2 (i + 1) E + inh2 i E) : DysonRank5 :=
  dysonRank5_of_garvan (eq_H18_of_fe1 (Fk 1) (fun _ _ he => Fk_neg he) fe1)
    (eq_H20_of_fe2 (Fk 2) (fun _ _ he => Fk_neg he) alt_Fk2 fe2)

end OPAC001.DysonFive
