/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Glaisher groups: a natural cross-family rank cycle

Families of Durfee size `d` are linked by Glaisher's move: **two parts `i` ↔ one part `2i`**.
Write `s k` for the number of parts of size `k + 1` (arm and leg together). For a part size
`i = p + 1` with `d/4 < i ≤ d/2`, the chain of part `i` and the leftover piece of part `2i`
combine into `M = s p + 2 (s (2p+1) mod m)`. For the right values of `M`, the families
`(s p, s (2p+1)) = (M − 2r, m t + r)` (everything else fixed) have total value `0` at a
primitive `m`-th root of unity, because `1 − ζ q^i` divides `1 − ζ² q^{2i}`.

On the partitions the block rule fixes, such a group is a product `S′ × U(M)`: the leftover
box `S′` of the other coordinates, and a finite set `U(M)` of triples `(r, cᵢ, c₂ᵢ)`. When
`U(M)` is equidistributed, a fixed rank-raising `m`-cycle structure on it (a finite table,
checked by the kernel) rotates the `U`-coordinate and keeps `S′`.

The generic part (`GTable`) is proved for every `m`. The tables for `m = 5` and `m = 7` are
checked by `decide`. This file is the doubling layer of `research/RESEARCH.md`, section 12.
It does **not** solve OPAC-001.
-/
import OPAC001.Crystal

namespace OPAC001

open Finset

/-! ### The finite pair sets -/

/-- `(r, cᵢ, c₂ᵢ)` is in `U(M)`: the piece of part `2i` has `r` cells of slack, part `i` has
`M − 2r` parts, and both positions lie in the last, incomplete block. -/
def UMem (m M : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  e.1 ≤ m - 2 ∧ 2 * e.1 ≤ M ∧ (M - 2 * e.1) % m ≠ m - 1 ∧ e.2.1 ≤ (M - 2 * e.1) % m ∧
    e.2.2 ≤ e.1

instance (m M : ℕ) (e : ℕ × ℕ × ℕ) : Decidable (UMem m M e) := by
  unfold UMem; infer_instance

/-- The rank residue of an element of `U(M)`. -/
def ures (m M : ℕ) (e : ℕ × ℕ × ℕ) : ZMod m :=
  2 * (e.2.1 : ZMod m) - (((M - 2 * e.1) % m : ℕ) : ZMod m) + 2 * (e.2.2 : ZMod m) - (e.1 : ZMod m)

/-- A rank-raising `m`-cycle structure on `U(M)`, for every `M` with `Q M`. -/
structure GTable (m : ℕ) where
  Q : ℕ → Prop
  decQ : DecidablePred Q
  nxt : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  mem : ∀ M, Q M → ∀ e, UMem m M e → UMem m M (nxt M e)
  res : ∀ M, Q M → ∀ e, UMem m M e → ures m M (nxt M e) = ures m M e + 1
  per : ∀ M, Q M → ∀ e, UMem m M e → (nxt M)^[m] e = e

attribute [instance] GTable.decQ

/-! ### Data -/

/-- Number of parts of size `k + 1`. -/
abbrev sz (a b : ℕ → ℕ) (k : ℕ) : ℕ := a k + b k

/-- The combined value `M` for the pair of part sizes `p + 1` and `2p + 2`. -/
def gM (m : ℕ) (a b : ℕ → ℕ) (p : ℕ) : ℕ := sz a b p + 2 * (sz a b (2 * p + 1) % m)

/-- Admissible pairs: `d/4 < p + 1 ≤ d/2`. Their coordinates `{p, 2p+1}` are disjoint. -/
def cand (d p : ℕ) : Prop := d / 2 / 2 < p + 1 ∧ p + 1 ≤ d / 2

instance (d p : ℕ) : Decidable (cand d p) := by unfold cand; infer_instance

def GP (m : ℕ) (Q : ℕ → Prop) (d : ℕ) (a b : ℕ → ℕ) (p : ℕ) : Prop :=
  cand d p ∧ Q (gM m a b p)

instance (m : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) (a b : ℕ → ℕ) :
    DecidablePred (GP m Q d a b) := fun _ => by unfold GP; infer_instance

/-- The Glaisher condition: block-fixed, and some admissible pair qualifies. -/
def GAt (m : ℕ) (Q : ℕ → Prop) (d : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧ ∃ p, GP m Q d a b p

instance (m : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) (a b : ℕ → ℕ) :
    Decidable (GAt m Q d a b) :=
  decidable_of_iff ((∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧
      ∃ p ∈ Finset.range d, GP m Q d a b p)
    ⟨fun ⟨h1, p, _, hp⟩ => ⟨h1, p, hp⟩, fun ⟨h1, p, hp⟩ =>
      ⟨h1, p, Finset.mem_range.2 (by have := hp.1; unfold cand at this; omega), hp⟩⟩

def aI (m M : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := m * ((M - 2 * e.1) / m) + e.2.1
def bI (m M : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := (M - 2 * e.1) - aI m M e
def aJ (m t : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := m * t + e.2.2
def bJ (e : ℕ × ℕ × ℕ) : ℕ := e.1 - e.2.2

/-- Arm data with the `U`-coordinate set to `e`. -/
def gA (m : ℕ) (a : ℕ → ℕ) (p M t : ℕ) (e : ℕ × ℕ × ℕ) : ℕ → ℕ :=
  Function.update (Function.update a p (aI m M e)) (2 * p + 1) (aJ m t e)

/-- Leg data with the `U`-coordinate set to `e`. -/
def gB (m : ℕ) (b : ℕ → ℕ) (p M : ℕ) (e : ℕ × ℕ × ℕ) : ℕ → ℕ :=
  Function.update (Function.update b p (bI m M e)) (2 * p + 1) (bJ e)

/-- The current `U`-coordinate. -/
def gE0 (m : ℕ) (a b : ℕ → ℕ) (p : ℕ) : ℕ × ℕ × ℕ :=
  (sz a b (2 * p + 1) % m, a p - m * (sz a b p / m),
    a (2 * p + 1) - m * (sz a b (2 * p + 1) / m))

/-- **The Glaisher rule** on a weakly decreasing list. -/
def gMove {m : ℕ} (G : GTable m) (l : List ℕ) : List ℕ :=
  if h : GAt m G.Q (durf l) (armOf l) (legOf l) then
    dlist (durf l)
      (gA m (armOf l) (Nat.find h.2) (gM m (armOf l) (legOf l) (Nat.find h.2))
        (sz (armOf l) (legOf l) (2 * Nat.find h.2 + 1) / m)
        (G.nxt (gM m (armOf l) (legOf l) (Nat.find h.2)) (gE0 m (armOf l) (legOf l) (Nat.find h.2))))
      (gB m (legOf l) (Nat.find h.2) (gM m (armOf l) (legOf l) (Nat.find h.2))
        (G.nxt (gM m (armOf l) (legOf l) (Nat.find h.2)) (gE0 m (armOf l) (legOf l) (Nat.find h.2))))
  else l

theorem gMove_eq {m : ℕ} (G : GTable m) (l : List ℕ) (h : GAt m G.Q (durf l) (armOf l) (legOf l)) :
    gMove G l = dlist (durf l)
      (gA m (armOf l) (Nat.find h.2) (gM m (armOf l) (legOf l) (Nat.find h.2))
        (sz (armOf l) (legOf l) (2 * Nat.find h.2 + 1) / m)
        (G.nxt (gM m (armOf l) (legOf l) (Nat.find h.2)) (gE0 m (armOf l) (legOf l) (Nat.find h.2))))
      (gB m (legOf l) (Nat.find h.2) (gM m (armOf l) (legOf l) (Nat.find h.2))
        (G.nxt (gM m (armOf l) (legOf l) (Nat.find h.2)) (gE0 m (armOf l) (legOf l) (Nat.find h.2)))) := by
  unfold gMove; rw [dif_pos h]

theorem gMove_of_not {m : ℕ} (G : GTable m) {l : List ℕ}
    (h : ¬ GAt m G.Q (durf l) (armOf l) (legOf l)) : gMove G l = l := by
  unfold gMove; rw [dif_neg h]

/-! ### Arithmetic of one coordinate -/

theorem div_succ_of_mod_ne {m s : ℕ} (hm : 0 < m) (h : s % m ≠ m - 1) : (s + 1) / m = s / m := by
  have h1 := Nat.div_add_mod s m
  have h2 : s % m < m := Nat.mod_lt _ hm
  have h3 : s % m + 1 < m := by omega
  conv_lhs => rw [← h1]
  rw [show m * (s / m) + s % m + 1 = (s % m + 1) + m * (s / m) by ring,
    Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h3, zero_add]

theorem mod_ne_of_not_inBlock {m s x : ℕ} (hm : 0 < m) (hx : x ≤ s) (h : ¬ InBlock m s x) :
    s % m ≠ m - 1 := by
  intro he
  unfold InBlock at h
  have h1 := Nat.div_add_mod s m
  have : (s + 1) / m = s / m + 1 := by
    rw [show s + 1 = (s / m + 1) * m by rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega]
    exact Nat.mul_div_cancel _ hm
  rw [this] at h
  have : m * (s / m + 1) = s + 1 := by rw [Nat.mul_add, mul_one]; omega
  omega

theorem base_le_of_not_inBlock {m s x : ℕ} (hm : 0 < m) (hx : x ≤ s) (h : ¬ InBlock m s x) :
    m * (s / m) ≤ x := by
  have := div_succ_of_mod_ne hm (mod_ne_of_not_inBlock hm hx h)
  unfold InBlock at h; rw [this] at h; omega

theorem UMem.succ_lt {m M : ℕ} {e : ℕ × ℕ × ℕ} (hm : 0 < m) (he : UMem m M e) :
    e.1 + 1 < m := by
  obtain ⟨h1, -, h3, -, -⟩ := he
  by_contra hc
  have : m = 1 := by omega
  subst this; exact h3 (Nat.mod_one _)

theorem aI_le {m M : ℕ} {e : ℕ × ℕ × ℕ} (he : e.2.1 ≤ (M - 2 * e.1) % m) :
    aI m M e ≤ M - 2 * e.1 := by
  have := Nat.div_add_mod (M - 2 * e.1) m
  unfold aI; omega

/-! ### The generic rule -/

section generic

variable {m : ℕ} (G : GTable m)

theorem cand_disjoint {d p q : ℕ} (hp : cand d p) (hq : cand d q) :
    p ≠ 2 * q + 1 ∧ 2 * p + 1 ≠ q ∧ (p ≠ q → 2 * p + 1 ≠ 2 * q + 1) := by
  unfold cand at hp hq; omega

theorem cand_lt {d p : ℕ} (hp : cand d p) : 2 * p + 1 < d := by unfold cand at hp; omega

variable {d : ℕ} {a b : ℕ → ℕ} {p M t : ℕ} {e : ℕ × ℕ × ℕ}

theorem gA_of_ne {k : ℕ} (h1 : k ≠ p) (h2 : k ≠ 2 * p + 1) : gA m a p M t e k = a k := by
  unfold gA; rw [Function.update_of_ne h2, Function.update_of_ne h1]

theorem gB_of_ne {k : ℕ} (h1 : k ≠ p) (h2 : k ≠ 2 * p + 1) : gB m b p M e k = b k := by
  unfold gB; rw [Function.update_of_ne h2, Function.update_of_ne h1]

theorem gA_p : gA m a p M t e p = aI m M e := by
  unfold gA; rw [Function.update_of_ne (by omega), Function.update_self]

theorem gB_p : gB m b p M e p = bI m M e := by
  unfold gB; rw [Function.update_of_ne (by omega), Function.update_self]

theorem gA_q : gA m a p M t e (2 * p + 1) = aJ m t e := by unfold gA; rw [Function.update_self]

theorem gB_q : gB m b p M e (2 * p + 1) = bJ e := by unfold gB; rw [Function.update_self]

theorem supp_gA (ha : Supp d a) (hp : 2 * p + 1 < d) : Supp d (gA m a p M t e) :=
  fun k hk => by rw [gA_of_ne (by omega) (by omega)]; exact ha k hk

theorem supp_gB (hb : Supp d b) (hp : 2 * p + 1 < d) : Supp d (gB m b p M e) :=
  fun k hk => by rw [gB_of_ne (by omega) (by omega)]; exact hb k hk

theorem sz_g_p (he : UMem m M e) : sz (gA m a p M t e) (gB m b p M e) p = M - 2 * e.1 := by
  simp only [sz, gA_p, gB_p, bI]; have := aI_le he.2.2.2.1; omega

theorem sz_g_q (he : UMem m M e) :
    sz (gA m a p M t e) (gB m b p M e) (2 * p + 1) = m * t + e.1 := by
  simp only [sz, gA_q, gB_q, aJ, bJ]; have := he.2.2.2.2; omega

theorem sz_g_of_ne {k : ℕ} (h1 : k ≠ p) (h2 : k ≠ 2 * p + 1) :
    sz (gA m a p M t e) (gB m b p M e) k = sz a b k := by
  simp only [sz, gA_of_ne h1 h2, gB_of_ne h1 h2]

theorem gM_g (hm : 0 < m) (he : UMem m M e) : gM m (gA m a p M t e) (gB m b p M e) p = M := by
  unfold gM
  rw [sz_g_p he, sz_g_q he]
  have h1 : (m * t + e.1) % m = e.1 := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by have := he.1; omega)
  rw [h1]; have := he.2.1; omega

theorem t_g (hm : 0 < m) (he : UMem m M e) :
    sz (gA m a p M t e) (gB m b p M e) (2 * p + 1) / m = t := by
  rw [sz_g_q he, Nat.mul_add_div hm, Nat.div_eq_of_lt (by have := he.1; omega), add_zero]

theorem gE0_g (hm : 0 < m) (he : UMem m M e) : gE0 m (gA m a p M t e) (gB m b p M e) p = e := by
  unfold gE0
  rw [t_g hm he, sz_g_q he, sz_g_p he, gA_p, gA_q]
  have h1 : (m * t + e.1) % m = e.1 := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by have := he.1; omega)
  rw [h1]
  obtain ⟨e1, e2, e3⟩ := e
  simp only [aI, aJ]
  ext <;> simp

theorem notInBlock_g (hm : 0 < m) (he : UMem m M e)
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    ∀ j < d, ¬ InBlock m (gA m a p M t e j + gB m b p M e j) (gA m a p M t e j) := by
  intro j hj
  by_cases h1 : j = p
  · rw [h1]
    have hs := sz_g_p (a := a) (b := b) (p := p) (t := t) he
    simp only [sz] at hs
    rw [hs, gA_p]
    unfold InBlock
    rw [div_succ_of_mod_ne hm he.2.2.1]
    unfold aI; omega
  by_cases h2 : j = 2 * p + 1
  · rw [h2]
    have hs := sz_g_q (a := a) (b := b) (p := p) (t := t) he
    simp only [sz] at hs
    rw [hs, gA_q]
    unfold InBlock
    have : (m * t + e.1 + 1) / m = t := by
      rw [show m * t + e.1 + 1 = (e.1 + 1) + m * t by ring, Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt (he.succ_lt hm), zero_add]
    rw [this]; unfold aJ; omega
  · rw [gA_of_ne h1 h2, gB_of_ne h1 h2]; exact hnb j hj

/-- The data `(a, b)` is the data at its own `U`-coordinate. -/
theorem gA_self (hm : 0 < m) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (hp : 2 * p + 1 < d) :
    gA m a p (gM m a b p) (sz a b (2 * p + 1) / m) (gE0 m a b p) = a := by
  have hap : a p ≤ sz a b p := Nat.le_add_right _ _
  have haq : a (2 * p + 1) ≤ sz a b (2 * p + 1) := Nat.le_add_right _ _
  have h1 := base_le_of_not_inBlock hm hap (hnb p (by omega))
  have h2 := base_le_of_not_inBlock hm haq (hnb (2 * p + 1) hp)
  funext k
  by_cases k1 : k = p
  · subst k1; rw [gA_p]; unfold aI gE0 gM; simp only
    rw [show sz a b k + 2 * (sz a b (2 * k + 1) % m) - 2 * (sz a b (2 * k + 1) % m) = sz a b k by
      omega]
    omega
  by_cases k2 : k = 2 * p + 1
  · subst k2; rw [gA_q]; unfold aJ gE0; simp only; omega
  · exact gA_of_ne k1 k2

theorem gB_self (hm : 0 < m) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (hp : 2 * p + 1 < d) :
    gB m b p (gM m a b p) (gE0 m a b p) = b := by
  have hap : a p ≤ sz a b p := Nat.le_add_right _ _
  have haq : a (2 * p + 1) ≤ sz a b (2 * p + 1) := Nat.le_add_right _ _
  have h1 := base_le_of_not_inBlock hm hap (hnb p (by omega))
  have h2 := base_le_of_not_inBlock hm haq (hnb (2 * p + 1) hp)
  have h3 := Nat.div_add_mod (sz a b (2 * p + 1)) m
  have h4 := Nat.div_add_mod (sz a b p) m
  funext k
  by_cases k1 : k = p
  · subst k1; rw [gB_p]; unfold bI aI gE0 gM; simp only [sz] at *
    rw [show a k + b k + 2 * ((a (2 * k + 1) + b (2 * k + 1)) % m) -
        2 * ((a (2 * k + 1) + b (2 * k + 1)) % m) = a k + b k by omega]
    omega
  by_cases k2 : k = 2 * p + 1
  · subst k2; rw [gB_q]; unfold bJ gE0; simp only [sz] at *; omega
  · exact gB_of_ne k1 k2

theorem gE0_mem (hm : 0 < m) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) (hp : 2 * p + 1 < d) :
    UMem m (gM m a b p) (gE0 m a b p) := by
  have hap : a p ≤ sz a b p := Nat.le_add_right _ _
  have haq : a (2 * p + 1) ≤ sz a b (2 * p + 1) := Nat.le_add_right _ _
  have h1 := base_le_of_not_inBlock hm hap (hnb p (by omega))
  have h2 := base_le_of_not_inBlock hm haq (hnb (2 * p + 1) hp)
  have m1 := mod_ne_of_not_inBlock hm hap (hnb p (by omega))
  have m2 := mod_ne_of_not_inBlock hm haq (hnb (2 * p + 1) hp)
  have h3 := Nat.div_add_mod (sz a b (2 * p + 1)) m
  have h4 := Nat.div_add_mod (sz a b p) m
  have h5 : sz a b (2 * p + 1) % m < m := Nat.mod_lt _ hm
  unfold UMem gE0 gM; simp only
  rw [show sz a b p + 2 * (sz a b (2 * p + 1) % m) - 2 * (sz a b (2 * p + 1) % m) = sz a b p by
    omega]
  refine ⟨by omega, by omega, m1, by omega, by omega⟩

/-- The predicate selecting the pair is the same at every `U`-coordinate. -/
theorem GP_g (hm : 0 < m) (hp : cand d p) (he : UMem m M e) (hM : gM m a b p = M) (q : ℕ) :
    GP m G.Q d (gA m a p M t e) (gB m b p M e) q ↔ GP m G.Q d a b q := by
  unfold GP
  constructor
  · rintro ⟨hq, hQ⟩
    refine ⟨hq, ?_⟩
    by_cases hqp : q = p
    · subst hqp; rw [gM_g hm he] at hQ; rwa [hM]
    · obtain ⟨d1, d2, d3⟩ := cand_disjoint hq hp
      have e1 : gM m (gA m a p M t e) (gB m b p M e) q = gM m a b q := by
        unfold gM; rw [sz_g_of_ne hqp d1, sz_g_of_ne (by omega) (d3 hqp)]
      rwa [e1] at hQ
  · rintro ⟨hq, hQ⟩
    refine ⟨hq, ?_⟩
    by_cases hqp : q = p
    · subst hqp; rw [gM_g hm he]; rwa [hM] at hQ
    · obtain ⟨d1, d2, d3⟩ := cand_disjoint hq hp
      have e1 : gM m (gA m a p M t e) (gB m b p M e) q = gM m a b q := by
        unfold gM; rw [sz_g_of_ne hqp d1, sz_g_of_ne (by omega) (d3 hqp)]
      rwa [e1]

/-- One step at `U`-coordinate `e`. -/
theorem gMove_at (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hg : GAt m G.Q d a b)
    (he : UMem m (gM m a b (Nat.find hg.2)) e) :
    gMove G (dlist d (gA m a (Nat.find hg.2) (gM m a b (Nat.find hg.2))
        (sz a b (2 * Nat.find hg.2 + 1) / m) e) (gB m b (Nat.find hg.2) (gM m a b (Nat.find hg.2)) e)) =
      dlist d (gA m a (Nat.find hg.2) (gM m a b (Nat.find hg.2))
        (sz a b (2 * Nat.find hg.2 + 1) / m) (G.nxt (gM m a b (Nat.find hg.2)) e))
        (gB m b (Nat.find hg.2) (gM m a b (Nat.find hg.2)) (G.nxt (gM m a b (Nat.find hg.2)) e)) := by
  set p := Nat.find hg.2 with hpdef
  set M := gM m a b p with hMdef
  set t := sz a b (2 * p + 1) / m with htdef
  have hpc : GP m G.Q d a b p := Nat.find_spec hg.2
  have hlt := cand_lt hpc.1
  have hA := supp_gA (m := m) (e := e) (M := M) (t := t) ha hlt
  have hB := supp_gB (m := m) (e := e) (M := M) hb hlt
  have hiff := GP_g G hm hpc.1 he hMdef.symm (t := t)
  have hg' : GAt m G.Q d (gA m a p M t e) (gB m b p M e) :=
    ⟨notInBlock_g hm he hg.1, p, (hiff p).2 hpc⟩
  have h0 : GAt m G.Q (durf (dlist d (gA m a p M t e) (gB m b p M e)))
      (armOf (dlist d (gA m a p M t e) (gB m b p M e)))
      (legOf (dlist d (gA m a p M t e) (gB m b p M e))) := by
    rw [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]; exact hg'
  have hfind : Nat.find h0.2 = p := by
    rw [Nat.find_eq_iff]
    simp only [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
    refine ⟨(hiff p).2 hpc, fun q hq => ?_⟩
    rw [hiff q]; exact Nat.find_min hg.2 hq
  rw [gMove_eq G _ h0, hfind, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
  rw [gM_g hm he, t_g hm he, gE0_g hm he]
  congr 1
  · funext k; unfold gA
    by_cases k2 : k = 2 * p + 1
    · subst k2; simp only [Function.update_self]
    · rw [Function.update_of_ne k2, Function.update_of_ne k2]
      by_cases k1 : k = p
      · subst k1; simp only [Function.update_self]
      · rw [Function.update_of_ne k1, Function.update_of_ne k1, Function.update_of_ne k2,
          Function.update_of_ne k1]
  · funext k; unfold gB
    by_cases k2 : k = 2 * p + 1
    · subst k2; simp only [Function.update_self]
    · rw [Function.update_of_ne k2, Function.update_of_ne k2]
      by_cases k1 : k = p
      · subst k1; simp only [Function.update_self]
      · rw [Function.update_of_ne k1, Function.update_of_ne k1, Function.update_of_ne k2,
          Function.update_of_ne k1]

theorem gMove_iterate_dlist (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hg : GAt m G.Q d a b)
    (k : ℕ) :
    (gMove G)^[k] (dlist d a b) =
      dlist d (gA m a (Nat.find hg.2) (gM m a b (Nat.find hg.2)) (sz a b (2 * Nat.find hg.2 + 1) / m)
          ((G.nxt (gM m a b (Nat.find hg.2)))^[k] (gE0 m a b (Nat.find hg.2))))
        (gB m b (Nat.find hg.2) (gM m a b (Nat.find hg.2))
          ((G.nxt (gM m a b (Nat.find hg.2)))^[k] (gE0 m a b (Nat.find hg.2)))) := by
  have hpc : GP m G.Q d a b (Nat.find hg.2) := Nat.find_spec hg.2
  have hlt := cand_lt hpc.1
  have hmem : ∀ k, UMem m (gM m a b (Nat.find hg.2))
      ((G.nxt (gM m a b (Nat.find hg.2)))^[k] (gE0 m a b (Nat.find hg.2))) := by
    intro k
    induction k with
    | zero => exact gE0_mem hm hg.1 hlt
    | succ k ih => rw [Function.iterate_succ_apply']; exact G.mem _ hpc.2 _ ih
  induction k with
  | zero => simp only [Function.iterate_zero, id, gA_self hm hg.1 hlt, gB_self hm hg.1 hlt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, gMove_at G hm ha hb hg (hmem k),
      Function.iterate_succ_apply']

/-- The sum of `w k * f k` after changing `f` at one index. -/
theorem sum_update_int (w f : ℕ → ℕ) {d i : ℕ} (hi : i < d) (v : ℕ) :
    (∑ k ∈ range d, ((w k * Function.update f i v k : ℕ) : ℤ)) =
      ∑ k ∈ range d, ((w k * f k : ℕ) : ℤ) + ((w i * v : ℕ) : ℤ) - ((w i * f i : ℕ) : ℤ) := by
  have hmem : i ∈ range d := Finset.mem_range.2 hi
  rw [Finset.sum_eq_add_sum_diff_singleton hmem, Finset.sum_eq_add_sum_diff_singleton hmem
    (fun k => ((w k * f k : ℕ) : ℤ))]
  rw [Function.update_self]
  have : ∑ k ∈ range d \ {i}, ((w k * Function.update f i v k : ℕ) : ℤ) =
      ∑ k ∈ range d \ {i}, ((w k * f k : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (by simpa using (Finset.mem_sdiff.1 hk).2)]
  rw [this]; ring

theorem sz_g_eq (he : UMem m M e) :
    (fun k => gA m a p M t e k + gB m b p M e k) =
      Function.update (Function.update (sz a b) p (M - 2 * e.1)) (2 * p + 1) (m * t + e.1) := by
  funext k
  by_cases k2 : k = 2 * p + 1
  · rw [k2, Function.update_self]; exact sz_g_q he
  · rw [Function.update_of_ne k2]
    by_cases k1 : k = p
    · rw [k1, Function.update_self]; exact sz_g_p he
    · rw [Function.update_of_ne k1]; exact sz_g_of_ne k1 k2

/-- The size is the same at every `U`-coordinate. -/
theorem sum_g (hp : 2 * p + 1 < d) (he : UMem m M e) (hM : gM m a b p = M)
    (ht : sz a b (2 * p + 1) / m = t) :
    ∑ k ∈ range d, (k + 1) * (gA m a p M t e k + gB m b p M e k) =
      ∑ k ∈ range d, (k + 1) * sz a b k := by
  have h := congrFun (sz_g_eq (a := a) (b := b) (p := p) (t := t) he)
  simp only at h
  have key : (∑ k ∈ range d, (((k + 1) * (gA m a p M t e k + gB m b p M e k) : ℕ) : ℤ)) =
      ∑ k ∈ range d, (((k + 1) * sz a b k : ℕ) : ℤ) := by
    simp only [h]
    rw [sum_update_int (fun k => k + 1) _ hp, sum_update_int (fun k => k + 1) _ (by omega : p < d)]
    rw [Function.update_of_ne (by omega : 2 * p + 1 ≠ p)]
    have h1 := Nat.div_add_mod (sz a b (2 * p + 1)) m
    have h2 := he.2.1
    rw [← hM] at h2 ⊢; rw [← ht]
    unfold gM at h2 ⊢
    generalize sz a b (2 * p + 1) / m = Q at h1 ⊢
    generalize sz a b (2 * p + 1) % m = R at h1 h2 ⊢
    generalize sz a b (2 * p + 1) = X at h1 ⊢
    generalize sz a b p = Y at h2 ⊢
    push_cast [Nat.cast_sub h2]
    have h1' : (X : ℤ) = m * Q + R := by exact_mod_cast h1.symm
    rw [h1']; ring
  exact_mod_cast key

/-- The rank residue of the `U`-coordinate. -/
theorem X_res (he : UMem m M e) :
    ((((aI m M e : ℕ) : ℤ) - (bI m M e : ℕ) + (aJ m t e : ℕ) - (bJ e : ℕ) : ℤ) : ZMod m) =
      ures m M e := by
  have h1 := aI_le he.2.2.2.1
  have h2 := he.2.2.2.2
  unfold bI bJ
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  unfold ures aI aJ
  rw [ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_self]
  ring

theorem lrank_g (hp : 2 * p + 1 < d) :
    (lrank (dlist d (gA m a p M t e) (gB m b p M e)) : ℤ) =
      (∑ k ∈ range d, (a k : ℤ)) - (∑ k ∈ range d, (b k : ℤ)) +
        ((((aI m M e : ℕ) : ℤ) - (bI m M e : ℕ) + (aJ m t e : ℕ) - (bJ e : ℕ)) -
          ((a p : ℤ) - (b p : ℤ) + (a (2 * p + 1) : ℤ) - (b (2 * p + 1) : ℤ))) := by
  rw [lrank_dlist, Nat.cast_sum, Nat.cast_sum]
  have hA := sum_update_int (fun _ => 1) (Function.update a p (aI m M e)) hp (aJ m t e)
  have hA2 := sum_update_int (fun _ => 1) a (by omega : p < d) (aI m M e)
  have hB := sum_update_int (fun _ => 1) (Function.update b p (bI m M e)) hp (bJ e)
  have hB2 := sum_update_int (fun _ => 1) b (by omega : p < d) (bI m M e)
  simp only [one_mul] at hA hA2 hB hB2
  rw [Function.update_of_ne (by omega : 2 * p + 1 ≠ p)] at hA hB
  unfold gA gB
  rw [hA, hA2, hB, hB2]
  ring

end generic

section partitions

variable {m : ℕ} (G : GTable m)

/-- **Order `m`.** -/
theorem gMove_iterate_self (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : (gMove G)^[m] l = l := by
  by_cases h : GAt m G.Q (durf l) (armOf l) (legOf l)
  · have hpc : GP m G.Q (durf l) (armOf l) (legOf l) (Nat.find h.2) := Nat.find_spec h.2
    have hlt := cand_lt hpc.1
    conv_lhs => rw [← dlist_data hs hpos]
    rw [gMove_iterate_dlist G hm (armOf_supp l) (legOf_supp l) h m,
      G.per _ hpc.2 _ (gE0_mem hm h.1 hlt), gA_self hm h.1 hlt, gB_self hm h.1 hlt,
      dlist_data hs hpos]
  · have : ∀ j, (gMove G)^[j] l = l := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, gMove_of_not G h]
    exact this m

theorem gMove_valid (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (gMove G l).Sorted (· ≥ ·) ∧ (∀ x ∈ gMove G l, 0 < x) ∧ (gMove G l).sum = l.sum := by
  by_cases h : GAt m G.Q (durf l) (armOf l) (legOf l)
  · have hpc : GP m G.Q (durf l) (armOf l) (legOf l) (Nat.find h.2) := Nat.find_spec h.2
    have hlt := cand_lt hpc.1
    have he := G.mem _ hpc.2 _ (gE0_mem hm h.1 hlt)
    rw [gMove_eq G l h]
    refine ⟨dlist_sorted _ _ _, fun x hx => dlist_pos hx, ?_⟩
    conv_rhs => rw [← dlist_data hs hpos]
    rw [dlist_sum, dlist_sum, sum_g hlt he rfl rfl]
  · rw [gMove_of_not G h]; exact ⟨hs, hpos, rfl⟩

/-- **Rank.** On its domain the Glaisher rule raises Dyson's rank by `1` modulo `m`. -/
theorem lrank_gMove (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : GAt m G.Q (durf l) (armOf l) (legOf l)) :
    ((lrank (gMove G l) : ℤ) : ZMod m) = ((lrank l : ℤ) : ZMod m) + 1 := by
  have hpc : GP m G.Q (durf l) (armOf l) (legOf l) (Nat.find h.2) := Nat.find_spec h.2
  have hlt := cand_lt hpc.1
  have he0 := gE0_mem hm h.1 hlt
  have he := G.mem _ hpc.2 _ he0
  have hres := G.res _ hpc.2 _ he0
  have e0 : l = dlist (durf l)
      (gA m (armOf l) (Nat.find h.2) (gM m (armOf l) (legOf l) (Nat.find h.2))
        (sz (armOf l) (legOf l) (2 * Nat.find h.2 + 1) / m) (gE0 m (armOf l) (legOf l) (Nat.find h.2)))
      (gB m (legOf l) (Nat.find h.2) (gM m (armOf l) (legOf l) (Nat.find h.2))
        (gE0 m (armOf l) (legOf l) (Nat.find h.2))) := by
    rw [gA_self hm h.1 hlt, gB_self hm h.1 hlt, dlist_data hs hpos]
  rw [gMove_eq G l h]
  conv_rhs => rw [e0]
  rw [lrank_g hlt, lrank_g hlt]
  have x1 := X_res (t := sz (armOf l) (legOf l) (2 * Nat.find h.2 + 1) / m) he
  have x0 := X_res (t := sz (armOf l) (legOf l) (2 * Nat.find h.2 + 1) / m) he0
  push_cast at x1 x0 ⊢
  linear_combination x1 - x0 + hres

/-- The Glaisher rule on partitions of `n`. -/
def gFun (hm : 0 < m) (n : ℕ) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (gMove G (sortedParts p))
    (gMove_valid G hm (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(gMove_valid G hm (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_gFun (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    sortedParts (gFun G hm n p) = gMove G (sortedParts p) :=
  sortedParts_toPartition (gMove_valid G hm (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem sortedParts_gFun_iterate (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    sortedParts ((gFun G hm n)^[j] p) = (gMove G)^[j] (sortedParts p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sortedParts_gFun, ih]

theorem gFun_iterate_self (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) : (gFun G hm n)^[m] p = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_gFun_iterate,
    gMove_iterate_self G hm (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

/-- **The Glaisher permutation** of the partitions of `n`. -/
def gPerm (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) where
  toFun := gFun G hm n
  invFun := (gFun G hm n)^[m - 1]
  left_inv p := by
    show (gFun G hm n)^[m - 1] (gFun G hm n p) = p
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
      gFun_iterate_self]
  right_inv p := by
    show gFun G hm n ((gFun G hm n)^[m - 1] p) = p
    rw [← Function.iterate_succ_apply' (gFun G hm n) (m - 1) p, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, gFun_iterate_self]

/-- The partitions the Glaisher rule moves. -/
def GDomain {n : ℕ} (p : Nat.Partition n) : Prop :=
  GAt m G.Q (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p))

instance {n : ℕ} : DecidablePred (GDomain G (n := n)) := fun _ =>
  inferInstanceAs (Decidable (GAt _ _ _ _ _))

theorem gPerm_pow (hm : 0 < m) (n : ℕ) : gPerm G hm n ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  exact gFun_iterate_self G hm p

theorem rank_gPerm (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomain G p) :
    ((rank (gPerm G hm n p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  show ((rank (gFun G hm n p) : ℤ) : ZMod m) = _
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_gFun]
  exact lrank_gMove G hm (sortedParts_sorted p) (sortedParts_pos p) h

theorem gPerm_of_not (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : ¬ GDomain G p) :
    gPerm G hm n p = p := by
  show gFun G hm n p = p
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_gFun, gMove_of_not G h, coe_sortedParts]

theorem gDomain_gPerm (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomain G p) :
    GDomain G (gPerm G hm n p) := by
  show GDomain G (gFun G hm n p)
  unfold GDomain at h ⊢
  rw [sortedParts_gFun]
  set l := sortedParts p
  have e1 := gMove_iterate_dlist G hm (armOf_supp l) (legOf_supp l) h 1
  rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p)] at e1
  have hpc : GP m G.Q (durf l) (armOf l) (legOf l) (Nat.find h.2) := Nat.find_spec h.2
  have hlt := cand_lt hpc.1
  have he := G.mem _ hpc.2 _ (gE0_mem hm h.1 hlt)
  rw [Function.iterate_one] at e1
  rw [e1, durf_dlist, armOf_dlist _ (supp_gA (armOf_supp l) hlt),
    legOf_dlist _ (supp_gB (legOf_supp l) hlt)]
  have hiff := GP_g G hm hpc.1 he rfl (t := sz (armOf l) (legOf l) (2 * Nat.find h.2 + 1) / m)
  exact ⟨notInBlock_g hm he h.1, _, (hiff _).2 hpc⟩

theorem gDomain_gPerm_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    GDomain G p ↔ GDomain G (gPerm G hm n p) := by
  refine ⟨gDomain_gPerm G hm, fun h => ?_⟩
  by_contra hp
  rw [gPerm_of_not G hm hp] at h
  exact hp h

/-- **Equidistribution on the Glaisher domain, for every `n`.** -/
theorem gDomain_equidistributed (hm : 0 < m) (n : ℕ) (x y : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // GDomain G p} =>
        ((rank p.1 : ℤ) : ZMod m) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // GDomain G p} =>
        ((rank p.1 : ℤ) : ZMod m) = y).card := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let σ : Equiv.Perm {p : Nat.Partition n // GDomain G p} :=
    (gPerm G hm n).subtypePerm (gDomain_gPerm_iff G hm)
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ
    (fun p => rank_gPerm G hm p.2) x y

theorem not_blockDomain_of_gDomain {n : ℕ} {p : Nat.Partition n} (h : GDomain G p) :
    ¬ BlockDomain m p := fun ⟨i, hi, hb⟩ => h.1 i hi hb

end partitions

/-! ### Finite tables -/

/-- All triples `(r, cᵢ, c₂ᵢ)` with `r ≤ m − 2`, `cᵢ < m`, `c₂ᵢ ≤ r`, in lexicographic order. -/
def boxList (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (m - 1)).flatMap fun r => (List.range m).flatMap fun ci =>
    (List.range (r + 1)).map fun c2 => (r, ci, c2)

theorem mem_boxList {m M : ℕ} {e : ℕ × ℕ × ℕ} (hm : 0 < m) (he : UMem m M e) :
    e ∈ boxList m := by
  have h0 := he.succ_lt hm
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨h1, -, -, h4, h5⟩ := he
  have h6 : (M - 2 * e1) % m < m := Nat.mod_lt _ hm
  simp only at h0 h1 h4 h5 h6
  simp only [boxList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨e1, by omega, e2, by omega, e3, by omega, rfl, rfl, rfl⟩

/-- The elements of `U(K)` with residue `ρ`, in lexicographic order. -/
def classList (m K : ℕ) (ρ : ZMod m) : List (ℕ × ℕ × ℕ) :=
  (boxList m).filter fun e => decide (UMem m K e) && decide (ures m K e = ρ)

/-- The `k`-th element of residue `ρ` goes to the `k`-th element of residue `ρ + 1`. -/
def tab (m K : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (classList m K (ures m K e + 1)).getD ((classList m K (ures m K e)).idxOf e) e

/-- The finite check for one key `K`. -/
def TabOK (m K : ℕ) : Prop :=
  ∀ e ∈ boxList m, UMem m K e →
    UMem m K (tab m K e) ∧ ures m K (tab m K e) = ures m K e + 1 ∧ (tab m K)^[m] e = e

instance (m K : ℕ) : Decidable (TabOK m K) := by unfold TabOK; infer_instance

/-! ### `m = 5`: pairs with `M = 2` or `M ≥ 5` -/

/-- Representative key: `U(M)` depends only on `M mod 5` once `M ≥ 6`. -/
def canon5 (M : ℕ) : ℕ := if 6 ≤ M then 6 + (M - 6) % 5 else M

theorem canon5_mem {M : ℕ} (e : ℕ × ℕ × ℕ) : UMem 5 M e ↔ UMem 5 (canon5 M) e := by
  unfold canon5 UMem
  split_ifs with h
  · constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨h1, by omega, by omega, by omega, h5⟩
  · exact Iff.rfl

theorem canon5_res {M : ℕ} {e : ℕ × ℕ × ℕ} (he : UMem 5 M e) : ures 5 M e = ures 5 (canon5 M) e := by
  unfold canon5
  split_ifs with h
  · unfold ures
    have h1 := he.1
    rw [show (M - 2 * e.1) % 5 = (6 + (M - 6) % 5 - 2 * e.1) % 5 by omega]
  · rfl

theorem tabOK5 : ∀ K ∈ [2, 5, 6, 7, 8, 9, 10], TabOK 5 K := by decide +kernel

/-- **The Glaisher table for `m = 5`.** -/
def gTable5 : GTable 5 where
  Q M := M = 2 ∨ 5 ≤ M
  decQ := fun _ => inferInstance
  nxt M := tab 5 (canon5 M)
  mem M hM e he := by
    have hk : canon5 M ∈ [2, 5, 6, 7, 8, 9, 10] := by
      unfold canon5; split_ifs <;> simp <;> omega
    have he' := (canon5_mem e).1 he
    exact (canon5_mem _).2 (tabOK5 _ hk e (mem_boxList (by norm_num) he') he').1
  res M hM e he := by
    have hk : canon5 M ∈ [2, 5, 6, 7, 8, 9, 10] := by
      unfold canon5; split_ifs <;> simp <;> omega
    have he' := (canon5_mem e).1 he
    obtain ⟨h1, h2, -⟩ := tabOK5 _ hk e (mem_boxList (by norm_num) he') he'
    rw [canon5_res he, canon5_res ((canon5_mem _).2 h1), h2]
  per M hM e he := by
    have hk : canon5 M ∈ [2, 5, 6, 7, 8, 9, 10] := by
      unfold canon5; split_ifs <;> simp <;> omega
    have he' := (canon5_mem e).1 he
    exact (tabOK5 _ hk e (mem_boxList (by norm_num) he') he').2.2

/-! ### `m = 7`: pairs with `M = 4` or `M ≥ 9` -/

/-- Representative key: `U(M)` depends only on `M mod 7` once `M ≥ 10`. -/
def canon7 (M : ℕ) : ℕ := if 10 ≤ M then 10 + (M - 10) % 7 else M

theorem canon7_mem {M : ℕ} (e : ℕ × ℕ × ℕ) : UMem 7 M e ↔ UMem 7 (canon7 M) e := by
  unfold canon7 UMem
  split_ifs with h
  · constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨h1, by omega, by omega, by omega, h5⟩
  · exact Iff.rfl

theorem canon7_res {M : ℕ} {e : ℕ × ℕ × ℕ} (he : UMem 7 M e) : ures 7 M e = ures 7 (canon7 M) e := by
  unfold canon7
  split_ifs with h
  · unfold ures
    have h1 := he.1
    rw [show (M - 2 * e.1) % 7 = (10 + (M - 10) % 7 - 2 * e.1) % 7 by omega]
  · rfl

theorem tabOK7_4 : TabOK 7 4 := by decide +kernel
theorem tabOK7_9 : TabOK 7 9 := by decide +kernel
theorem tabOK7_10 : TabOK 7 10 := by decide +kernel
theorem tabOK7_11 : TabOK 7 11 := by decide +kernel
theorem tabOK7_12 : TabOK 7 12 := by decide +kernel
theorem tabOK7_13 : TabOK 7 13 := by decide +kernel
theorem tabOK7_14 : TabOK 7 14 := by decide +kernel
theorem tabOK7_15 : TabOK 7 15 := by decide +kernel
theorem tabOK7_16 : TabOK 7 16 := by decide +kernel

theorem tabOK7 : ∀ K ∈ [4, 9, 10, 11, 12, 13, 14, 15, 16], TabOK 7 K := by
  intro K hK
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [tabOK7_4, tabOK7_9, tabOK7_10, tabOK7_11, tabOK7_12, tabOK7_13, tabOK7_14, tabOK7_15,
    tabOK7_16]

/-- **The Glaisher table for `m = 7`.** -/
def gTable7 : GTable 7 where
  Q M := M = 4 ∨ 9 ≤ M
  decQ := fun _ => inferInstance
  nxt M := tab 7 (canon7 M)
  mem M hM e he := by
    have hk : canon7 M ∈ [4, 9, 10, 11, 12, 13, 14, 15, 16] := by
      unfold canon7; split_ifs <;> simp <;> omega
    have he' := (canon7_mem e).1 he
    exact (canon7_mem _).2 (tabOK7 _ hk e (mem_boxList (by norm_num) he') he').1
  res M hM e he := by
    have hk : canon7 M ∈ [4, 9, 10, 11, 12, 13, 14, 15, 16] := by
      unfold canon7; split_ifs <;> simp <;> omega
    have he' := (canon7_mem e).1 he
    obtain ⟨h1, h2, -⟩ := tabOK7 _ hk e (mem_boxList (by norm_num) he') he'
    rw [canon7_res he, canon7_res ((canon7_mem _).2 h1), h2]
  per M hM e he := by
    have hk : canon7 M ∈ [4, 9, 10, 11, 12, 13, 14, 15, 16] := by
      unfold canon7; split_ifs <;> simp <;> omega
    have he' := (canon7_mem e).1 he
    exact (tabOK7 _ hk e (mem_boxList (by norm_num) he') he').2.2

/-! ### Block rule, Glaisher rule and crystal rule together -/

section stage3

variable {m : ℕ} (G : GTable m)

theorem gAt_congr {d : ℕ} {a b a' b' : ℕ → ℕ} (hs : ∀ j, a' j + b' j = a j + b j)
    (hnb' : ∀ j < d, ¬ InBlock m (a' j + b' j) (a' j)) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    GAt m G.Q d a' b' ↔ GAt m G.Q d a b := by
  have hM : ∀ q, gM m a' b' q = gM m a b q := fun q => by unfold gM sz; rw [hs, hs]
  unfold GAt GP
  simp only [hM]
  exact ⟨fun ⟨_, h⟩ => ⟨hnb, h⟩, fun ⟨_, h⟩ => ⟨hnb', h⟩⟩

/-- The crystal rule never moves a partition into or out of the Glaisher domain. -/
theorem gDomain_crystalPerm_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    GDomain G p ↔ GDomain G (crystalPerm m n hm p) := by
  by_cases hc : CrystalDomain m p
  · show _ ↔ GDomain G (crystalFun m n p)
    unfold GDomain
    rw [sortedParts_crystalFun]
    set l := sortedParts p
    have e1 := crystalMove_iterate_dlist hm (armOf_supp l) (legOf_supp l) hc 1
    rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p),
      Function.iterate_one] at e1
    set k := rot m (sig m (durf l) (armOf l) (legOf l)).2
    have hA := supp_armAt (m := m) (b := legOf l) (armOf_supp l) k
    have hB := supp_legAt (m := m) (a := armOf l) (legOf_supp l) k
    rw [e1, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
    refine (gAt_congr G (fun j => ?_) (notInBlock_at hc.1 k) hc.1).symm
    by_cases hj : j < durf l
    · exact armAt_add_legAt hc.1 k hj
    · simp only [armAt, legAt]
      split_ifs with h1 <;> first | rfl | exact absurd h1 hj
  · rw [crystalPerm_of_not hm hc]

/-- The crystal rule, acting only outside the Glaisher domain. -/
def crystalPermG (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  Equiv.Perm.ofSubtype ((crystalPerm m n hm).subtypePerm (p := fun q => ¬ GDomain G q)
    (fun q => (gDomain_crystalPerm_iff G hm q).not))

theorem crystalPermG_of_g (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomain G p) :
    crystalPermG G hm n p = p :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using h)

theorem crystalPermG_of_not_g (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : ¬ GDomain G p) :
    crystalPermG G hm n p = crystalPerm m n hm p := by
  unfold crystalPermG
  rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun q => ¬ GDomain G q) _ h]
  rfl

/-- **Block rule, then Glaisher rule, then crystal rule.** -/
def stage3Perm (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  (blockPerm m n hm).trans ((gPerm G hm n).trans (crystalPermG G hm n))

/-- Where `stage3Perm` acts. -/
def Stage3Domain {n : ℕ} (p : Nat.Partition n) : Prop :=
  BlockDomain m p ∨ GDomain G p ∨ (CrystalDomain m p ∧ ¬ GDomain G p)

instance {n : ℕ} : DecidablePred (Stage3Domain G (n := n)) := fun p =>
  inferInstanceAs (Decidable (BlockDomain m p ∨ GDomain G p ∨ (CrystalDomain m p ∧ ¬ GDomain G p)))

theorem stage3_of_block (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : BlockDomain m p) :
    stage3Perm G hm n p = blockPerm m n hm p := by
  have h1 := blockDomain_blockPerm hm h
  have h2 : ¬ GDomain G (blockPerm m n hm p) := fun hg => not_blockDomain_of_gDomain G hg h1
  show crystalPermG G hm n (gPerm G hm n (blockPerm m n hm p)) = _
  rw [gPerm_of_not G hm h2, crystalPermG_of_not_g G hm h2,
    crystalPerm_of_not hm (fun hc => not_blockDomain_of_crystalDomain hc h1)]

theorem stage3_of_g (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomain G p) :
    stage3Perm G hm n p = gPerm G hm n p := by
  show crystalPermG G hm n (gPerm G hm n (blockPerm m n hm p)) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_gDomain G h),
    crystalPermG_of_g G hm (gDomain_gPerm G hm h)]

theorem stage3_of_crystal (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : CrystalDomain m p)
    (hg : ¬ GDomain G p) : stage3Perm G hm n p = crystalPerm m n hm p := by
  show crystalPermG G hm n (gPerm G hm n (blockPerm m n hm p)) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_crystalDomain h), gPerm_of_not G hm hg,
    crystalPermG_of_not_g G hm hg]

theorem stage3_of_not (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : ¬ Stage3Domain G p) :
    stage3Perm G hm n p = p := by
  unfold Stage3Domain at h
  push_neg at h
  obtain ⟨hb, hg, hc⟩ := h
  show crystalPermG G hm n (gPerm G hm n (blockPerm m n hm p)) = _
  rw [blockPerm_of_not hm hb, gPerm_of_not G hm hg, crystalPermG_of_not_g G hm hg,
    crystalPerm_of_not hm (fun h' => hg (hc h'))]

theorem stage3Domain_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    Stage3Domain G p ↔ Stage3Domain G (stage3Perm G hm n p) := by
  constructor
  · rintro (h | h | ⟨h, hg⟩)
    · rw [stage3_of_block G hm h]; exact Or.inl (blockDomain_blockPerm hm h)
    · rw [stage3_of_g G hm h]; exact Or.inr (Or.inl (gDomain_gPerm G hm h))
    · rw [stage3_of_crystal G hm h hg]
      exact Or.inr (Or.inr ⟨crystalDomain_crystalPerm hm h,
        fun h' => hg ((gDomain_crystalPerm_iff G hm p).2 h')⟩)
  · intro h
    by_contra hp
    rw [stage3_of_not G hm hp] at h
    exact hp h

theorem iterate_stays {α : Type*} {f : α → α} {P : α → Prop} (hf : ∀ x, P x → P (f x)) {x : α}
    (hx : P x) : ∀ k, P (f^[k] x) := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih

/-- **Order `m`.** -/
theorem stage3Perm_pow (hm : 0 < m) (n : ℕ) : stage3Perm G hm n ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  by_cases hb : BlockDomain m p
  · have hs := iterate_stays (f := blockPerm m n hm) (fun x hx => blockDomain_blockPerm hm hx) hb
    have key : ∀ k, (stage3Perm G hm n)^[k] p = (blockPerm m n hm)^[k] p := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          stage3_of_block G hm (hs k)]
    rw [key, Equiv.Perm.iterate_eq_pow, blockPerm_pow, Equiv.Perm.one_apply]
  by_cases hg : GDomain G p
  · have hs := iterate_stays (f := gPerm G hm n) (fun x hx => gDomain_gPerm G hm hx) hg
    have key : ∀ k, (stage3Perm G hm n)^[k] p = (gPerm G hm n)^[k] p := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          stage3_of_g G hm (hs k)]
    rw [key, Equiv.Perm.iterate_eq_pow, gPerm_pow, Equiv.Perm.one_apply]
  by_cases hc : CrystalDomain m p
  · have hs := iterate_stays (f := crystalPerm m n hm)
      (P := fun x => CrystalDomain m x ∧ ¬ GDomain G x)
      (fun x hx => ⟨crystalDomain_crystalPerm hm hx.1,
        fun h' => hx.2 ((gDomain_crystalPerm_iff G hm x).2 h')⟩) ⟨hc, hg⟩
    have key : ∀ k, (stage3Perm G hm n)^[k] p = (crystalPerm m n hm)^[k] p := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          stage3_of_crystal G hm (hs k).1 (hs k).2]
    rw [key, Equiv.Perm.iterate_eq_pow, crystalPerm_pow, Equiv.Perm.one_apply]
  · have hn : ¬ Stage3Domain G p := by
      rintro (h | h | ⟨h, _⟩) <;> contradiction
    have key : ∀ k, (stage3Perm G hm n)^[k] p = p := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, stage3_of_not G hm hn]
    exact key m

/-- **Rank.** For odd `m`, on its domain `stage3Perm` raises Dyson's rank by `1` mod `m`. -/
theorem rank_stage3Perm (hm : Odd m) {n : ℕ} {p : Nat.Partition n} (h : Stage3Domain G p) :
    ((rank (stage3Perm G hm.pos n p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  rcases h with h | h | ⟨h, hg⟩
  · rw [stage3_of_block G hm.pos h]; exact rank_blockPerm hm h
  · rw [stage3_of_g G hm.pos h]; exact rank_gPerm G hm.pos h
  · rw [stage3_of_crystal G hm.pos h hg]; exact rank_crystalPerm hm h

/-- **Equidistribution on the union of the three domains, for every `n`.** -/
theorem stage3Domain_equidistributed (hm : Odd m) (n : ℕ) (x y : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // Stage3Domain G p} =>
        ((rank p.1 : ℤ) : ZMod m) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // Stage3Domain G p} =>
        ((rank p.1 : ℤ) : ZMod m) = y).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  let σ : Equiv.Perm {p : Nat.Partition n // Stage3Domain G p} :=
    (stage3Perm G hm.pos n).subtypePerm (stage3Domain_iff G hm.pos)
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod m) = ((rank q.1 : ℤ) : ZMod m) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact rank_stage3Perm G hm q.2
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ hσ x y

end stage3

/-- **For `m = 5`:** an explicit rank 5-cycle on the partitions moved by the block, Glaisher and
crystal rules, for every `n`. -/
theorem stage3_five_equidistributed (n : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // Stage3Domain gTable5 p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // Stage3Domain gTable5 p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card :=
  stage3Domain_equidistributed gTable5 (by decide) n x y

/-- **For `m = 7`.** -/
theorem stage3_seven_equidistributed (n : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // Stage3Domain gTable7 p} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // Stage3Domain gTable7 p} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card :=
  stage3Domain_equidistributed gTable7 (by decide) n x y

end OPAC001
