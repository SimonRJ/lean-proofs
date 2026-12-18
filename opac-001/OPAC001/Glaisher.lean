/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Glaisher groups: natural cross-family rank cycles

Families of Durfee size `d` are linked by Glaisher-type moves: **`c` parts `i` ↔ one part
`c·i`** (`c = 2`: doubling, `c = 3`: tripling). Write `s k` for the number of parts of size
`k + 1` (arm and leg together). For an admissible part size `i = p + 1`, the chain of part `i`
and the leftover piece of part `c·i` combine into `M = s p + c (s (c·i − 1) mod m)`. For the
right values of `M` the families `(s p, s (c·i − 1)) = (M − c r, m t + r)` (everything else
fixed) have total value `0` at a primitive `m`-th root of unity `ζ`, because `1 − ζ q^i`
divides `1 − ζ^c q^{c i}` when `ζ^c ≠ ζ^{±1}`.

On the partitions the block rule fixes, such a group is a product `S′ × U(M)`: the leftover box
`S′` of the other coordinates, and a finite set `U(M)` of triples `(r, cᵢ, c_{ci})`. When `U(M)`
is equidistributed, a fixed rank-raising `m`-cycle structure on it (a finite table, checked by
the kernel) rotates the `U`-coordinate and keeps `S′`.

A *layer* (`GLayer`) fixes `c`, the admissible part sizes, a table, and a guard that keeps
layers disjoint. The generic part is proved for every `m` and every layer; `glaisherPerm`
combines the block rule, a doubling layer, a tripling layer and the crystal rule. Sections
12–13 of `research/RESEARCH.md` explain the construction. This file does **not** solve
OPAC-001.
-/
import OPAC001.Crystal

namespace OPAC001

open Finset

/-! ### The finite pair sets -/

/-- `(r, cᵢ, c_{ci})` is in `U(M)`: the piece of part `c·i` has `r` cells of slack, part `i`
has `M − c r` parts, and both positions lie in the last, incomplete block. -/
def UMem (m c M : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  e.1 ≤ m - 2 ∧ c * e.1 ≤ M ∧ (M - c * e.1) % m ≠ m - 1 ∧ e.2.1 ≤ (M - c * e.1) % m ∧
    e.2.2 ≤ e.1

instance (m c M : ℕ) (e : ℕ × ℕ × ℕ) : Decidable (UMem m c M e) := by
  unfold UMem; infer_instance

/-- The rank residue of an element of `U(M)`. -/
def ures (m c M : ℕ) (e : ℕ × ℕ × ℕ) : ZMod m :=
  2 * (e.2.1 : ZMod m) - (((M - c * e.1) % m : ℕ) : ZMod m) + 2 * (e.2.2 : ZMod m) -
    (e.1 : ZMod m)

/-- A rank-raising `m`-cycle structure on `U(M)`, for every `M` with `Q M`. -/
structure GTable (m c : ℕ) where
  Q : ℕ → Prop
  decQ : DecidablePred Q
  nxt : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  mem : ∀ M, Q M → ∀ e, UMem m c M e → UMem m c M (nxt M e)
  res : ∀ M, Q M → ∀ e, UMem m c M e → ures m c M (nxt M e) = ures m c M e + 1
  per : ∀ M, Q M → ∀ e, UMem m c M e → (nxt M)^[m] e = e

attribute [instance] GTable.decQ

/-! ### Data -/

/-- Number of parts of size `k + 1`. -/
abbrev sz (a b : ℕ → ℕ) (k : ℕ) : ℕ := a k + b k

/-- The index of part size `c·(p + 1)`. -/
def pq (c p : ℕ) : ℕ := c * (p + 1) - 1

theorem lt_pq {c : ℕ} (hc : 2 ≤ c) (p : ℕ) : p < pq c p := by
  unfold pq; have := Nat.mul_le_mul_right (p + 1) hc; omega

theorem pq_succ {c : ℕ} (hc : 2 ≤ c) (p : ℕ) : pq c p + 1 = c * (p + 1) := by
  unfold pq; have := Nat.mul_le_mul_right (p + 1) hc; omega

/-- The combined value `M` for the pair `(p, pq c p)`, from the multiplicities `s`. -/
def gMs (m c : ℕ) (s : ℕ → ℕ) (p : ℕ) : ℕ := s p + c * (s (pq c p) % m)

/-- A Glaisher layer. -/
structure GLayer (m : ℕ) where
  c : ℕ
  hc : 2 ≤ c
  T : GTable m c
  cand : ℕ → ℕ → Prop
  decCand : ∀ d, DecidablePred (cand d)
  guard : ℕ → (ℕ → ℕ) → Prop
  decGuard : ∀ d s, Decidable (guard d s)
  lt : ∀ {d p}, cand d p → pq c p < d
  disj : ∀ {d p p'}, cand d p → cand d p' → p ≠ p' → p ≠ pq c p' ∧ pq c p ≠ pq c p'
  guard_upd : ∀ {d p} (s : ℕ → ℕ) (x y : ℕ), cand d p →
    (guard d (Function.update (Function.update s p x) (pq c p) y) ↔ guard d s)

attribute [instance] GLayer.decCand GLayer.decGuard

def GP {m : ℕ} (L : GLayer m) (d : ℕ) (a b : ℕ → ℕ) (p : ℕ) : Prop :=
  L.cand d p ∧ L.T.Q (gMs m L.c (sz a b) p)

instance {m : ℕ} (L : GLayer m) (d : ℕ) (a b : ℕ → ℕ) : DecidablePred (GP L d a b) :=
  fun _ => by unfold GP; infer_instance

/-- The layer condition: block-fixed, the guard holds, and some admissible pair qualifies. -/
def GAt {m : ℕ} (L : GLayer m) (d : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧ L.guard d (sz a b) ∧ ∃ p, GP L d a b p

instance {m : ℕ} (L : GLayer m) (d : ℕ) (a b : ℕ → ℕ) : Decidable (GAt L d a b) :=
  decidable_of_iff ((∀ j < d, ¬ InBlock m (a j + b j) (a j)) ∧ L.guard d (sz a b) ∧
      ∃ p ∈ Finset.range d, GP L d a b p)
    ⟨fun ⟨h1, h2, p, _, hp⟩ => ⟨h1, h2, p, hp⟩, fun ⟨h1, h2, p, hp⟩ =>
      ⟨h1, h2, p, Finset.mem_range.2 (lt_trans (lt_pq L.hc p) (L.lt hp.1)), hp⟩⟩

def aI (m c M : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := m * ((M - c * e.1) / m) + e.2.1
def bI (m c M : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := (M - c * e.1) - aI m c M e
def aJ (m t : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := m * t + e.2.2
def bJ (e : ℕ × ℕ × ℕ) : ℕ := e.1 - e.2.2

/-- Arm data with the `U`-coordinate set to `e`. -/
def gA (m c : ℕ) (a : ℕ → ℕ) (p M t : ℕ) (e : ℕ × ℕ × ℕ) : ℕ → ℕ :=
  Function.update (Function.update a p (aI m c M e)) (pq c p) (aJ m t e)

/-- Leg data with the `U`-coordinate set to `e`. -/
def gB (m c : ℕ) (b : ℕ → ℕ) (p M : ℕ) (e : ℕ × ℕ × ℕ) : ℕ → ℕ :=
  Function.update (Function.update b p (bI m c M e)) (pq c p) (bJ e)

/-- The current `U`-coordinate. -/
def gE0 (m c : ℕ) (a b : ℕ → ℕ) (p : ℕ) : ℕ × ℕ × ℕ :=
  (sz a b (pq c p) % m, a p - m * (sz a b p / m), a (pq c p) - m * (sz a b (pq c p) / m))

/-- **The Glaisher rule of a layer** on a weakly decreasing list. -/
def gMove {m : ℕ} (L : GLayer m) (l : List ℕ) : List ℕ :=
  if h : GAt L (durf l) (armOf l) (legOf l) then
    dlist (durf l)
      (gA m L.c (armOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))))
      (gB m L.c (legOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))))
  else l

theorem gMove_eq {m : ℕ} (L : GLayer m) (l : List ℕ) (h : GAt L (durf l) (armOf l) (legOf l)) :
    gMove L l = dlist (durf l)
      (gA m L.c (armOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))))
      (gB m L.c (legOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (L.T.nxt (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
          (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2)))) := by
  unfold gMove; rw [dif_pos h]

theorem gMove_of_not {m : ℕ} (L : GLayer m) {l : List ℕ}
    (h : ¬ GAt L (durf l) (armOf l) (legOf l)) : gMove L l = l := by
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

theorem UMem.succ_lt {m c M : ℕ} {e : ℕ × ℕ × ℕ} (hm : 0 < m) (he : UMem m c M e) :
    e.1 + 1 < m := by
  obtain ⟨h1, -, h3, -, -⟩ := he
  by_contra hc
  have : m = 1 := by omega
  subst this; exact h3 (Nat.mod_one _)

theorem aI_le {m c M : ℕ} {e : ℕ × ℕ × ℕ} (he : e.2.1 ≤ (M - c * e.1) % m) :
    aI m c M e ≤ M - c * e.1 := by
  have := Nat.div_add_mod (M - c * e.1) m
  unfold aI; omega

/-! ### The generic rule -/

section generic

variable {m c : ℕ} {d : ℕ} {a b : ℕ → ℕ} {p M t : ℕ} {e : ℕ × ℕ × ℕ}

theorem gA_of_ne {k : ℕ} (h1 : k ≠ p) (h2 : k ≠ pq c p) : gA m c a p M t e k = a k := by
  unfold gA; rw [Function.update_of_ne h2, Function.update_of_ne h1]

theorem gB_of_ne {k : ℕ} (h1 : k ≠ p) (h2 : k ≠ pq c p) : gB m c b p M e k = b k := by
  unfold gB; rw [Function.update_of_ne h2, Function.update_of_ne h1]

theorem gA_p (hc : 2 ≤ c) : gA m c a p M t e p = aI m c M e := by
  unfold gA; rw [Function.update_of_ne (lt_pq hc p).ne, Function.update_self]

theorem gB_p (hc : 2 ≤ c) : gB m c b p M e p = bI m c M e := by
  unfold gB; rw [Function.update_of_ne (lt_pq hc p).ne, Function.update_self]

theorem gA_q : gA m c a p M t e (pq c p) = aJ m t e := by unfold gA; rw [Function.update_self]

theorem gB_q : gB m c b p M e (pq c p) = bJ e := by unfold gB; rw [Function.update_self]

theorem supp_gA (hc : 2 ≤ c) (ha : Supp d a) (hp : pq c p < d) : Supp d (gA m c a p M t e) :=
  fun k hk => by
    have := lt_pq hc p
    rw [gA_of_ne (by omega) (by omega)]; exact ha k hk

theorem supp_gB (hc : 2 ≤ c) (hb : Supp d b) (hp : pq c p < d) : Supp d (gB m c b p M e) :=
  fun k hk => by
    have := lt_pq hc p
    rw [gB_of_ne (by omega) (by omega)]; exact hb k hk

theorem sz_g_p (hc : 2 ≤ c) (he : UMem m c M e) :
    sz (gA m c a p M t e) (gB m c b p M e) p = M - c * e.1 := by
  simp only [sz, gA_p hc, gB_p hc, bI]; have := aI_le he.2.2.2.1; omega

theorem sz_g_q (he : UMem m c M e) :
    sz (gA m c a p M t e) (gB m c b p M e) (pq c p) = m * t + e.1 := by
  simp only [sz, gA_q, gB_q, aJ, bJ]; have := he.2.2.2.2; omega

theorem sz_g_of_ne {k : ℕ} (h1 : k ≠ p) (h2 : k ≠ pq c p) :
    sz (gA m c a p M t e) (gB m c b p M e) k = sz a b k := by
  simp only [sz, gA_of_ne h1 h2, gB_of_ne h1 h2]

theorem sz_g_eq (hc : 2 ≤ c) (he : UMem m c M e) :
    sz (gA m c a p M t e) (gB m c b p M e) =
      Function.update (Function.update (sz a b) p (M - c * e.1)) (pq c p) (m * t + e.1) := by
  funext k
  by_cases k2 : k = pq c p
  · rw [k2, Function.update_self]; exact sz_g_q he
  · rw [Function.update_of_ne k2]
    by_cases k1 : k = p
    · rw [k1, Function.update_self]; exact sz_g_p hc he
    · rw [Function.update_of_ne k1]; exact sz_g_of_ne k1 k2

theorem gM_g (hc : 2 ≤ c) (hm : 0 < m) (he : UMem m c M e) :
    gMs m c (sz (gA m c a p M t e) (gB m c b p M e)) p = M := by
  unfold gMs
  rw [sz_g_p hc he, sz_g_q he]
  have h1 : (m * t + e.1) % m = e.1 := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by have := he.succ_lt hm; omega)
  rw [h1]; have := he.2.1; omega

theorem t_g (hm : 0 < m) (he : UMem m c M e) :
    sz (gA m c a p M t e) (gB m c b p M e) (pq c p) / m = t := by
  rw [sz_g_q he, Nat.mul_add_div hm, Nat.div_eq_of_lt (by have := he.succ_lt hm; omega),
    add_zero]

theorem gE0_g (hc : 2 ≤ c) (hm : 0 < m) (he : UMem m c M e) :
    gE0 m c (gA m c a p M t e) (gB m c b p M e) p = e := by
  unfold gE0
  rw [t_g hm he, sz_g_q he, sz_g_p hc he, gA_p hc, gA_q]
  have h1 : (m * t + e.1) % m = e.1 := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by have := he.succ_lt hm; omega)
  rw [h1]
  obtain ⟨e1, e2, e3⟩ := e
  simp only [aI, aJ]
  ext <;> simp

theorem notInBlock_g (hc : 2 ≤ c) (hm : 0 < m) (he : UMem m c M e)
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    ∀ j < d, ¬ InBlock m (gA m c a p M t e j + gB m c b p M e j) (gA m c a p M t e j) := by
  intro j hj
  by_cases h1 : j = p
  · rw [h1]
    have hs := sz_g_p (a := a) (b := b) (p := p) (t := t) hc he
    simp only [sz] at hs
    rw [hs, gA_p hc]
    unfold InBlock
    rw [div_succ_of_mod_ne hm he.2.2.1]
    unfold aI; omega
  by_cases h2 : j = pq c p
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
theorem gA_self (hc : 2 ≤ c) (hm : 0 < m) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j))
    (hp : pq c p < d) :
    gA m c a p (gMs m c (sz a b) p) (sz a b (pq c p) / m) (gE0 m c a b p) = a := by
  have hlt := lt_pq hc p
  have hap : a p ≤ sz a b p := Nat.le_add_right _ _
  have haq : a (pq c p) ≤ sz a b (pq c p) := Nat.le_add_right _ _
  have h1 := base_le_of_not_inBlock hm hap (hnb p (by omega))
  have h2 := base_le_of_not_inBlock hm haq (hnb (pq c p) hp)
  funext k
  by_cases k1 : k = p
  · rw [k1, gA_p hc]; unfold aI gE0 gMs; simp only
    rw [show sz a b p + c * (sz a b (pq c p) % m) - c * (sz a b (pq c p) % m) = sz a b p by
      omega]
    omega
  by_cases k2 : k = pq c p
  · rw [k2, gA_q]; unfold aJ gE0; simp only; omega
  · exact gA_of_ne k1 k2

theorem gB_self (hc : 2 ≤ c) (hm : 0 < m) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j))
    (hp : pq c p < d) : gB m c b p (gMs m c (sz a b) p) (gE0 m c a b p) = b := by
  have hlt := lt_pq hc p
  have hap : a p ≤ sz a b p := Nat.le_add_right _ _
  have haq : a (pq c p) ≤ sz a b (pq c p) := Nat.le_add_right _ _
  have h1 := base_le_of_not_inBlock hm hap (hnb p (by omega))
  have h2 := base_le_of_not_inBlock hm haq (hnb (pq c p) hp)
  have h3 := Nat.div_add_mod (sz a b (pq c p)) m
  have h4 := Nat.div_add_mod (sz a b p) m
  funext k
  by_cases k1 : k = p
  · rw [k1, gB_p hc]; unfold bI aI gE0 gMs; simp only [sz] at *
    rw [show a p + b p + c * ((a (pq c p) + b (pq c p)) % m) -
        c * ((a (pq c p) + b (pq c p)) % m) = a p + b p by omega]
    omega
  by_cases k2 : k = pq c p
  · rw [k2, gB_q]; unfold bJ gE0; simp only [sz] at *; omega
  · exact gB_of_ne k1 k2

theorem gE0_mem (hc : 2 ≤ c) (hm : 0 < m) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j))
    (hp : pq c p < d) : UMem m c (gMs m c (sz a b) p) (gE0 m c a b p) := by
  have hlt := lt_pq hc p
  have hap : a p ≤ sz a b p := Nat.le_add_right _ _
  have haq : a (pq c p) ≤ sz a b (pq c p) := Nat.le_add_right _ _
  have h1 := base_le_of_not_inBlock hm hap (hnb p (by omega))
  have h2 := base_le_of_not_inBlock hm haq (hnb (pq c p) hp)
  have m1 := mod_ne_of_not_inBlock hm hap (hnb p (by omega))
  have m2 := mod_ne_of_not_inBlock hm haq (hnb (pq c p) hp)
  have h3 := Nat.div_add_mod (sz a b (pq c p)) m
  have h4 := Nat.div_add_mod (sz a b p) m
  have h5 : sz a b (pq c p) % m < m := Nat.mod_lt _ hm
  unfold UMem gE0 gMs; simp only
  rw [show sz a b p + c * (sz a b (pq c p) % m) - c * (sz a b (pq c p) % m) = sz a b p by
    omega]
  refine ⟨by omega, by omega, m1, by omega, by omega⟩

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

/-- The size is the same at every `U`-coordinate. -/
theorem sum_g (hc : 2 ≤ c) (hp : pq c p < d) (he : UMem m c M e) (hM : gMs m c (sz a b) p = M)
    (ht : sz a b (pq c p) / m = t) :
    ∑ k ∈ range d, (k + 1) * (gA m c a p M t e k + gB m c b p M e k) =
      ∑ k ∈ range d, (k + 1) * sz a b k := by
  have hlt := lt_pq hc p
  have h := congrFun (sz_g_eq (a := a) (b := b) (p := p) (t := t) hc he)
  simp only [sz] at h
  have key : (∑ k ∈ range d, (((k + 1) * (gA m c a p M t e k + gB m c b p M e k) : ℕ) : ℤ)) =
      ∑ k ∈ range d, (((k + 1) * sz a b k : ℕ) : ℤ) := by
    simp only [h]
    rw [sum_update_int (fun k => k + 1) _ hp, sum_update_int (fun k => k + 1) _ (by omega : p < d)]
    rw [Function.update_of_ne (lt_pq hc p).ne', pq_succ hc]
    have h1 := Nat.div_add_mod (sz a b (pq c p)) m
    have h2 := he.2.1
    rw [← hM] at h2 ⊢; rw [← ht]
    unfold gMs at h2 ⊢
    generalize sz a b (pq c p) / m = Q at h1 ⊢
    generalize sz a b (pq c p) % m = R at h1 h2 ⊢
    generalize sz a b (pq c p) = X at h1 ⊢
    generalize sz a b p = Y at h2 ⊢
    push_cast [Nat.cast_sub h2]
    have h1' : (X : ℤ) = m * Q + R := by exact_mod_cast h1.symm
    rw [h1']; ring
  exact_mod_cast key

/-- The rank residue of the `U`-coordinate. -/
theorem X_res (he : UMem m c M e) :
    ((((aI m c M e : ℕ) : ℤ) - (bI m c M e : ℕ) + (aJ m t e : ℕ) - (bJ e : ℕ) : ℤ) : ZMod m) =
      ures m c M e := by
  have h1 := aI_le he.2.2.2.1
  have h2 := he.2.2.2.2
  unfold bI bJ
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  unfold ures aI aJ
  rw [ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_self]
  ring

theorem lrank_g (hc : 2 ≤ c) (hp : pq c p < d) :
    (lrank (dlist d (gA m c a p M t e) (gB m c b p M e)) : ℤ) =
      (∑ k ∈ range d, (a k : ℤ)) - (∑ k ∈ range d, (b k : ℤ)) +
        ((((aI m c M e : ℕ) : ℤ) - (bI m c M e : ℕ) + (aJ m t e : ℕ) - (bJ e : ℕ)) -
          ((a p : ℤ) - (b p : ℤ) + (a (pq c p) : ℤ) - (b (pq c p) : ℤ))) := by
  have hlt := lt_pq hc p
  rw [lrank_dlist, Nat.cast_sum, Nat.cast_sum]
  have hA := sum_update_int (fun _ => 1) (Function.update a p (aI m c M e)) hp (aJ m t e)
  have hA2 := sum_update_int (fun _ => 1) a (by omega : p < d) (aI m c M e)
  have hB := sum_update_int (fun _ => 1) (Function.update b p (bI m c M e)) hp (bJ e)
  have hB2 := sum_update_int (fun _ => 1) b (by omega : p < d) (bI m c M e)
  simp only [one_mul] at hA hA2 hB hB2
  rw [Function.update_of_ne hlt.ne'] at hA hB
  unfold gA gB
  rw [hA, hA2, hB, hB2]
  ring

end generic

section layer

variable {m : ℕ} (L : GLayer m) {d : ℕ} {a b : ℕ → ℕ} {p M t : ℕ} {e : ℕ × ℕ × ℕ}

/-- The pair-selecting predicate is the same at every `U`-coordinate. -/
theorem GP_g (hm : 0 < m) (hp : L.cand d p) (he : UMem m L.c M e)
    (hM : gMs m L.c (sz a b) p = M) (q : ℕ) :
    GP L d (gA m L.c a p M t e) (gB m L.c b p M e) q ↔ GP L d a b q := by
  unfold GP
  by_cases hqp : q = p
  · subst hqp; rw [gM_g L.hc hm he, hM]
  · have key : L.cand d q → gMs m L.c (sz (gA m L.c a p M t e) (gB m L.c b p M e)) q =
        gMs m L.c (sz a b) q := fun hq => by
      obtain ⟨d1, d2⟩ := L.disj hq hp hqp
      obtain ⟨d3, -⟩ := L.disj hp hq (Ne.symm hqp)
      unfold gMs; rw [sz_g_of_ne hqp d1, sz_g_of_ne (Ne.symm d3) d2]
    constructor
    · rintro ⟨hq, hQ⟩; exact ⟨hq, by rwa [key hq] at hQ⟩
    · rintro ⟨hq, hQ⟩; exact ⟨hq, by rwa [key hq]⟩

theorem guard_g (hp : L.cand d p) (he : UMem m L.c M e) :
    L.guard d (sz (gA m L.c a p M t e) (gB m L.c b p M e)) ↔ L.guard d (sz a b) := by
  rw [sz_g_eq L.hc he]; exact L.guard_upd _ _ _ hp

/-- One step at `U`-coordinate `e`. -/
theorem gMove_at (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hg : GAt L d a b)
    (he : UMem m L.c (gMs m L.c (sz a b) (Nat.find hg.2.2)) e) :
    gMove L (dlist d (gA m L.c a (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
        (sz a b (pq L.c (Nat.find hg.2.2)) / m) e)
        (gB m L.c b (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2)) e)) =
      dlist d (gA m L.c a (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          (sz a b (pq L.c (Nat.find hg.2.2)) / m) (L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)) e))
        (gB m L.c b (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          (L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)) e)) := by
  set p := Nat.find hg.2.2 with hpdef
  set M := gMs m L.c (sz a b) p with hMdef
  set t := sz a b (pq L.c p) / m with htdef
  have hpc : GP L d a b p := Nat.find_spec hg.2.2
  have hlt := L.lt hpc.1
  have hA := supp_gA (m := m) (e := e) (M := M) (t := t) L.hc ha hlt
  have hB := supp_gB (m := m) (e := e) (M := M) L.hc hb hlt
  have hiff := GP_g L hm hpc.1 he hMdef.symm (t := t)
  have hg' : GAt L d (gA m L.c a p M t e) (gB m L.c b p M e) :=
    ⟨notInBlock_g L.hc hm he hg.1, (guard_g L hpc.1 he).2 hg.2.1, p, (hiff p).2 hpc⟩
  have h0 : GAt L (durf (dlist d (gA m L.c a p M t e) (gB m L.c b p M e)))
      (armOf (dlist d (gA m L.c a p M t e) (gB m L.c b p M e)))
      (legOf (dlist d (gA m L.c a p M t e) (gB m L.c b p M e))) := by
    rw [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]; exact hg'
  have hfind : Nat.find h0.2.2 = p := by
    rw [Nat.find_eq_iff]
    simp only [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
    refine ⟨(hiff p).2 hpc, fun q hq => ?_⟩
    rw [hiff q]; exact Nat.find_min hg.2.2 hq
  rw [gMove_eq L _ h0, hfind, durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB]
  rw [gM_g L.hc hm he, t_g hm he, gE0_g L.hc hm he]
  have hne := (lt_pq L.hc p).ne'
  congr 1
  · funext k; unfold gA
    by_cases k2 : k = pq L.c p
    · subst k2; simp only [Function.update_self]
    · rw [Function.update_of_ne k2, Function.update_of_ne k2]
      by_cases k1 : k = p
      · subst k1; simp only [Function.update_self]
      · rw [Function.update_of_ne k1, Function.update_of_ne k1, Function.update_of_ne k2,
          Function.update_of_ne k1]
  · funext k; unfold gB
    by_cases k2 : k = pq L.c p
    · subst k2; simp only [Function.update_self]
    · rw [Function.update_of_ne k2, Function.update_of_ne k2]
      by_cases k1 : k = p
      · subst k1; simp only [Function.update_self]
      · rw [Function.update_of_ne k1, Function.update_of_ne k1, Function.update_of_ne k2,
          Function.update_of_ne k1]

theorem gMove_iterate_dlist (hm : 0 < m) (ha : Supp d a) (hb : Supp d b) (hg : GAt L d a b)
    (k : ℕ) :
    (gMove L)^[k] (dlist d a b) =
      dlist d (gA m L.c a (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          (sz a b (pq L.c (Nat.find hg.2.2)) / m)
          ((L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)))^[k] (gE0 m L.c a b (Nat.find hg.2.2))))
        (gB m L.c b (Nat.find hg.2.2) (gMs m L.c (sz a b) (Nat.find hg.2.2))
          ((L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)))^[k] (gE0 m L.c a b (Nat.find hg.2.2)))) := by
  have hpc : GP L d a b (Nat.find hg.2.2) := Nat.find_spec hg.2.2
  have hlt := L.lt hpc.1
  have hmem : ∀ k, UMem m L.c (gMs m L.c (sz a b) (Nat.find hg.2.2))
      ((L.T.nxt (gMs m L.c (sz a b) (Nat.find hg.2.2)))^[k] (gE0 m L.c a b (Nat.find hg.2.2))) := by
    intro k
    induction k with
    | zero => exact gE0_mem L.hc hm hg.1 hlt
    | succ k ih => rw [Function.iterate_succ_apply']; exact L.T.mem _ hpc.2 _ ih
  induction k with
  | zero => simp only [Function.iterate_zero, id, gA_self L.hc hm hg.1 hlt, gB_self L.hc hm hg.1 hlt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, gMove_at L hm ha hb hg (hmem k),
      Function.iterate_succ_apply']

end layer

section partitions

variable {m : ℕ} (L : GLayer m)

/-- **Order `m`.** -/
theorem gMove_iterate_self (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : (gMove L)^[m] l = l := by
  by_cases h : GAt L (durf l) (armOf l) (legOf l)
  · have hpc : GP L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
    have hlt := L.lt hpc.1
    conv_lhs => rw [← dlist_data hs hpos]
    rw [gMove_iterate_dlist L hm (armOf_supp l) (legOf_supp l) h m,
      L.T.per _ hpc.2 _ (gE0_mem L.hc hm h.1 hlt), gA_self L.hc hm h.1 hlt,
      gB_self L.hc hm h.1 hlt, dlist_data hs hpos]
  · have : ∀ j, (gMove L)^[j] l = l := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, gMove_of_not L h]
    exact this m

theorem gMove_valid (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (gMove L l).Sorted (· ≥ ·) ∧ (∀ x ∈ gMove L l, 0 < x) ∧ (gMove L l).sum = l.sum := by
  by_cases h : GAt L (durf l) (armOf l) (legOf l)
  · have hpc : GP L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
    have hlt := L.lt hpc.1
    have he := L.T.mem _ hpc.2 _ (gE0_mem L.hc hm h.1 hlt)
    rw [gMove_eq L l h]
    refine ⟨dlist_sorted _ _ _, fun x hx => dlist_pos hx, ?_⟩
    conv_rhs => rw [← dlist_data hs hpos]
    rw [dlist_sum, dlist_sum, sum_g L.hc hlt he rfl rfl]
  · rw [gMove_of_not L h]; exact ⟨hs, hpos, rfl⟩

/-- **Rank.** On its domain the Glaisher rule raises Dyson's rank by `1` modulo `m`. -/
theorem lrank_gMove (hm : 0 < m) {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : GAt L (durf l) (armOf l) (legOf l)) :
    ((lrank (gMove L l) : ℤ) : ZMod m) = ((lrank l : ℤ) : ZMod m) + 1 := by
  have hpc : GP L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
  have hlt := L.lt hpc.1
  have he0 := gE0_mem L.hc hm h.1 hlt
  have he := L.T.mem _ hpc.2 _ he0
  have hres := L.T.res _ hpc.2 _ he0
  have e0 : l = dlist (durf l)
      (gA m L.c (armOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
        (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2)))
      (gB m L.c (legOf l) (Nat.find h.2.2) (gMs m L.c (sz (armOf l) (legOf l)) (Nat.find h.2.2))
        (gE0 m L.c (armOf l) (legOf l) (Nat.find h.2.2))) := by
    rw [gA_self L.hc hm h.1 hlt, gB_self L.hc hm h.1 hlt, dlist_data hs hpos]
  rw [gMove_eq L l h]
  conv_rhs => rw [e0]
  rw [lrank_g L.hc hlt, lrank_g L.hc hlt]
  have x1 := X_res (t := sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m) he
  have x0 := X_res (t := sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m) he0
  push_cast at x1 x0 ⊢
  linear_combination x1 - x0 + hres

/-- The Glaisher rule on partitions of `n`. -/
def gFun (hm : 0 < m) (n : ℕ) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (gMove L (sortedParts p))
    (gMove_valid L hm (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(gMove_valid L hm (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_gFun (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    sortedParts (gFun L hm n p) = gMove L (sortedParts p) :=
  sortedParts_toPartition (gMove_valid L hm (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem sortedParts_gFun_iterate (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    sortedParts ((gFun L hm n)^[j] p) = (gMove L)^[j] (sortedParts p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sortedParts_gFun, ih]

theorem gFun_iterate_self (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) : (gFun L hm n)^[m] p = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_gFun_iterate,
    gMove_iterate_self L hm (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

/-- **The Glaisher permutation** of a layer. -/
def gPerm (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) where
  toFun := gFun L hm n
  invFun := (gFun L hm n)^[m - 1]
  left_inv p := by
    show (gFun L hm n)^[m - 1] (gFun L hm n p) = p
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
      gFun_iterate_self]
  right_inv p := by
    show gFun L hm n ((gFun L hm n)^[m - 1] p) = p
    rw [← Function.iterate_succ_apply' (gFun L hm n) (m - 1) p, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, gFun_iterate_self]

/-- The partitions a layer moves. -/
def GDomain {n : ℕ} (p : Nat.Partition n) : Prop :=
  GAt L (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p))

instance {n : ℕ} : DecidablePred (GDomain L (n := n)) := fun _ =>
  inferInstanceAs (Decidable (GAt _ _ _ _))

theorem gPerm_pow (hm : 0 < m) (n : ℕ) : gPerm L hm n ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  exact gFun_iterate_self L hm p

theorem rank_gPerm (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomain L p) :
    ((rank (gPerm L hm n p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  show ((rank (gFun L hm n p) : ℤ) : ZMod m) = _
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_gFun]
  exact lrank_gMove L hm (sortedParts_sorted p) (sortedParts_pos p) h

theorem gPerm_of_not (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : ¬ GDomain L p) :
    gPerm L hm n p = p := by
  show gFun L hm n p = p
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_gFun, gMove_of_not L h, coe_sortedParts]

theorem gDomain_gPerm (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomain L p) :
    GDomain L (gPerm L hm n p) := by
  show GDomain L (gFun L hm n p)
  unfold GDomain at h ⊢
  rw [sortedParts_gFun]
  set l := sortedParts p
  have e1 := gMove_iterate_dlist L hm (armOf_supp l) (legOf_supp l) h 1
  rw [Function.iterate_one, dlist_data (sortedParts_sorted p) (sortedParts_pos p)] at e1
  have hpc : GP L (durf l) (armOf l) (legOf l) (Nat.find h.2.2) := Nat.find_spec h.2.2
  have hlt := L.lt hpc.1
  have he := L.T.mem _ hpc.2 _ (gE0_mem L.hc hm h.1 hlt)
  rw [Function.iterate_one] at e1
  rw [e1, durf_dlist, armOf_dlist _ (supp_gA L.hc (armOf_supp l) hlt),
    legOf_dlist _ (supp_gB L.hc (legOf_supp l) hlt)]
  have hiff := GP_g L hm hpc.1 he rfl (t := sz (armOf l) (legOf l) (pq L.c (Nat.find h.2.2)) / m)
  exact ⟨notInBlock_g L.hc hm he h.1, (guard_g L hpc.1 he).2 h.2.1, _, (hiff _).2 hpc⟩

theorem gDomain_gPerm_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    GDomain L p ↔ GDomain L (gPerm L hm n p) := by
  refine ⟨gDomain_gPerm L hm, fun h => ?_⟩
  by_contra hp
  rw [gPerm_of_not L hm hp] at h
  exact hp h

/-- **Equidistribution on the domain of a layer, for every `n`.** -/
theorem gDomain_equidistributed (hm : 0 < m) (n : ℕ) (x y : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // GDomain L p} =>
        ((rank p.1 : ℤ) : ZMod m) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // GDomain L p} =>
        ((rank p.1 : ℤ) : ZMod m) = y).card := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let σ : Equiv.Perm {p : Nat.Partition n // GDomain L p} :=
    (gPerm L hm n).subtypePerm (gDomain_gPerm_iff L hm)
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ
    (fun p => rank_gPerm L hm p.2) x y

theorem not_blockDomain_of_gDomain {n : ℕ} {p : Nat.Partition n} (h : GDomain L p) :
    ¬ BlockDomain m p := fun ⟨i, hi, hb⟩ => h.1 i hi hb

theorem gAt_congr {d : ℕ} {a b a' b' : ℕ → ℕ} (hs : ∀ j, a' j + b' j = a j + b j)
    (hnb' : ∀ j < d, ¬ InBlock m (a' j + b' j) (a' j)) (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j)) :
    GAt L d a' b' ↔ GAt L d a b := by
  have hsz : sz a' b' = sz a b := funext hs
  unfold GAt GP
  rw [hsz]
  exact ⟨fun ⟨_, h⟩ => ⟨hnb, h⟩, fun ⟨_, h⟩ => ⟨hnb', h⟩⟩

/-- The crystal rule never moves a partition into or out of a layer's domain. -/
theorem gDomain_crystalPerm_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    GDomain L p ↔ GDomain L (crystalPerm m n hm p) := by
  by_cases hc : CrystalDomain m p
  · show _ ↔ GDomain L (crystalFun m n p)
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
    refine (gAt_congr L (fun j => ?_) (notInBlock_at hc.1 k) hc.1).symm
    by_cases hj : j < durf l
    · exact armAt_add_legAt hc.1 k hj
    · simp only [armAt, legAt]
      split_ifs with h1 <;> first | rfl | exact absurd h1 hj
  · rw [crystalPerm_of_not hm hc]

end partitions

/-! ### Finite tables -/

/-- All triples `(r, cᵢ, c₂)` with `r ≤ m − 2`, `cᵢ < m`, `c₂ ≤ r`, in lexicographic order. -/
def boxList (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (m - 1)).flatMap fun r => (List.range m).flatMap fun ci =>
    (List.range (r + 1)).map fun c2 => (r, ci, c2)

theorem mem_boxList {m c M : ℕ} {e : ℕ × ℕ × ℕ} (hm : 0 < m) (he : UMem m c M e) :
    e ∈ boxList m := by
  have h0 := he.succ_lt hm
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨h1, -, -, h4, h5⟩ := he
  have h6 : (M - c * e1) % m < m := Nat.mod_lt _ hm
  simp only at h0 h1 h4 h5 h6
  simp only [boxList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨e1, by omega, e2, by omega, e3, by omega, rfl, rfl, rfl⟩

/-- The elements of `U(K)` with residue `ρ`, in lexicographic order. -/
def classList (m c K : ℕ) (ρ : ZMod m) : List (ℕ × ℕ × ℕ) :=
  (boxList m).filter fun e => decide (UMem m c K e) && decide (ures m c K e = ρ)

/-- The `k`-th element of residue `ρ` goes to the `k`-th element of residue `ρ + 1`. -/
def tab (m c K : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (classList m c K (ures m c K e + 1)).getD ((classList m c K (ures m c K e)).idxOf e) e

/-- The finite check for one key `K`. -/
def TabOK (m c K : ℕ) : Prop :=
  ∀ e ∈ boxList m, UMem m c K e →
    UMem m c K (tab m c K e) ∧ ures m c K (tab m c K e) = ures m c K e + 1 ∧
      (tab m c K)^[m] e = e

instance (m c K : ℕ) : Decidable (TabOK m c K) := by unfold TabOK; infer_instance

/-- From finitely many checked keys to a table for all `M` with `Q M`: `canon` sends `M` to a
checked key with the same `U`-set and residues. -/
def GTable.ofKeys (m c : ℕ) (hm : 0 < m) (Q : ℕ → Prop) [DecidablePred Q] (canon : ℕ → ℕ)
    (keys : List ℕ) (hk : ∀ M, Q M → canon M ∈ keys) (hok : ∀ K ∈ keys, TabOK m c K)
    (hmem : ∀ M, Q M → ∀ e, UMem m c M e ↔ UMem m c (canon M) e)
    (hres : ∀ M, Q M → ∀ e, UMem m c M e → ures m c M e = ures m c (canon M) e) : GTable m c where
  Q := Q
  decQ := inferInstance
  nxt M := tab m c (canon M)
  mem M hM e he := by
    have he' := (hmem M hM e).1 he
    exact (hmem M hM _).2 (hok _ (hk M hM) e (mem_boxList hm he') he').1
  res M hM e he := by
    have he' := (hmem M hM e).1 he
    obtain ⟨h1, h2, -⟩ := hok _ (hk M hM) e (mem_boxList hm he') he'
    rw [hres M hM e he, hres M hM _ ((hmem M hM _).2 h1), h2]
  per M hM e he := by
    have he' := (hmem M hM e).1 he
    exact (hok _ (hk M hM) e (mem_boxList hm he') he').2.2

/-! ### The doubling and tripling layers -/

/-- Doubling: part sizes `i = p + 1` with `d/4 < i ≤ d/2`. -/
def cand2 (d p : ℕ) : Prop := d / 2 / 2 < p + 1 ∧ p + 1 ≤ d / 2

/-- Tripling: `d/6 < i ≤ d/4`, `3i ≤ d`, and `3i` is not a doubling partner `2i'`. -/
def cand3 (d p : ℕ) : Prop :=
  d / 2 / 3 < p + 1 ∧ p + 1 ≤ d / 2 / 2 ∧ 3 * (p + 1) ≤ d ∧
    ¬ (3 * (p + 1) % 2 = 0 ∧ d / 2 / 2 < 3 * (p + 1) / 2 ∧ 3 * (p + 1) / 2 ≤ d / 2)

instance (d : ℕ) : DecidablePred (cand2 d) := fun _ => by unfold cand2; infer_instance
instance (d : ℕ) : DecidablePred (cand3 d) := fun _ => by unfold cand3; infer_instance

/-- The doubling layer of a table. -/
def layer2 {m : ℕ} (T : GTable m 2) : GLayer m where
  c := 2
  hc := le_refl 2
  T := T
  cand := cand2
  decCand := inferInstance
  guard := fun _ _ => True
  decGuard := fun _ _ => inferInstance
  lt := fun {d p} h => by unfold cand2 at h; unfold pq; omega
  disj := fun {d p p'} h h' hne => by unfold cand2 at h h'; unfold pq; omega
  guard_upd := fun _ _ _ _ => Iff.rfl

/-- No doubling pair qualifies. -/
def guard3 {m : ℕ} (T2 : GTable m 2) (d : ℕ) (s : ℕ → ℕ) : Prop :=
  ¬ ∃ p ∈ Finset.range d, cand2 d p ∧ T2.Q (gMs m 2 s p)

instance {m : ℕ} (T2 : GTable m 2) (d : ℕ) (s : ℕ → ℕ) : Decidable (guard3 T2 d s) := by
  unfold guard3; infer_instance

/-- The tripling layer, guarded so that it never meets the doubling layer. -/
def layer3 {m : ℕ} (T3 : GTable m 3) (T2 : GTable m 2) : GLayer m where
  c := 3
  hc := by norm_num
  T := T3
  cand := cand3
  decCand := inferInstance
  guard := guard3 T2
  decGuard := fun _ _ => inferInstance
  lt := fun {d p} h => by unfold cand3 at h; unfold pq; omega
  disj := fun {d p p'} h h' hne => by unfold cand3 at h h'; unfold pq; omega
  guard_upd := fun {d p} s x y hp => by
    unfold guard3
    refine not_congr (exists_congr fun q => and_congr_right fun _ => and_congr_right fun hq => ?_)
    have e1 : gMs m 2 (Function.update (Function.update s p x) (pq 3 p) y) q = gMs m 2 s q := by
      unfold cand3 at hp; unfold cand2 at hq
      unfold gMs
      rw [Function.update_of_ne (by unfold pq; omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by unfold pq; omega), Function.update_of_ne (by unfold pq; omega)]
    rw [e1]

theorem gAt3_not_gAt2 {m : ℕ} (T3 : GTable m 3) (T2 : GTable m 2) {d : ℕ} {a b : ℕ → ℕ}
    (h : GAt (layer3 T3 T2) d a b) : ¬ GAt (layer2 T2) d a b := by
  rintro ⟨-, -, p, hp, hQ⟩
  have hp' : cand2 d p := hp
  exact h.2.1 ⟨p, Finset.mem_range.2 (by unfold cand2 at hp'; omega), hp', hQ⟩

/-! ### Block rule, doubling, tripling and crystal rule together -/

section stage

variable {m : ℕ} (T2 : GTable m 2) (T3 : GTable m 3)

theorem gDomain3_not_2 {n : ℕ} {p : Nat.Partition n} (h : GDomain (layer3 T3 T2) p) :
    ¬ GDomain (layer2 T2) p := gAt3_not_gAt2 T3 T2 h

/-- The crystal rule, acting only outside both Glaisher layers. -/
def crystalPermGG (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  Equiv.Perm.ofSubtype ((crystalPerm m n hm).subtypePerm
    (p := fun q => ¬ (GDomain (layer2 T2) q ∨ GDomain (layer3 T3 T2) q))
    (fun q => (or_congr (gDomain_crystalPerm_iff (layer2 T2) hm q)
      (gDomain_crystalPerm_iff (layer3 T3 T2) hm q)).not))

theorem crystalPermGG_of_g (hm : 0 < m) {n : ℕ} {p : Nat.Partition n}
    (h : GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p) : crystalPermGG T2 T3 hm n p = p :=
  Equiv.Perm.ofSubtype_apply_of_not_mem
    (p := fun q => ¬ (GDomain (layer2 T2) q ∨ GDomain (layer3 T3 T2) q)) _ (fun hn => hn h)

theorem crystalPermGG_of_not_g (hm : 0 < m) {n : ℕ} {p : Nat.Partition n}
    (h : ¬ (GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p)) :
    crystalPermGG T2 T3 hm n p = crystalPerm m n hm p := by
  unfold crystalPermGG
  rw [Equiv.Perm.ofSubtype_apply_of_mem
    (p := fun q => ¬ (GDomain (layer2 T2) q ∨ GDomain (layer3 T3 T2) q)) _ h]
  rfl

/-- **Block rule, then doubling, then tripling, then crystal rule.** -/
def glaisherPerm (hm : 0 < m) (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  (blockPerm m n hm).trans ((gPerm (layer2 T2) hm n).trans
    ((gPerm (layer3 T3 T2) hm n).trans (crystalPermGG T2 T3 hm n)))

/-- Where `glaisherPerm` acts. -/
def GlaisherDomain {n : ℕ} (p : Nat.Partition n) : Prop :=
  BlockDomain m p ∨ GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p ∨
    (CrystalDomain m p ∧ ¬ (GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p))

instance {n : ℕ} : DecidablePred (GlaisherDomain T2 T3 (n := n)) := fun p =>
  inferInstanceAs (Decidable (BlockDomain m p ∨ GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p ∨
    (CrystalDomain m p ∧ ¬ (GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p))))

theorem glaisher_of_block (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : BlockDomain m p) :
    glaisherPerm T2 T3 hm n p = blockPerm m n hm p := by
  have h1 := blockDomain_blockPerm hm h
  have h2 : ¬ GDomain (layer2 T2) (blockPerm m n hm p) :=
    fun hg => not_blockDomain_of_gDomain _ hg h1
  have h3 : ¬ GDomain (layer3 T3 T2) (blockPerm m n hm p) :=
    fun hg => not_blockDomain_of_gDomain _ hg h1
  show crystalPermGG T2 T3 hm n (gPerm (layer3 T3 T2) hm n
    (gPerm (layer2 T2) hm n (blockPerm m n hm p))) = _
  rw [gPerm_of_not _ hm h2, gPerm_of_not _ hm h3, crystalPermGG_of_not_g T2 T3 hm (by tauto),
    crystalPerm_of_not hm (fun hc => not_blockDomain_of_crystalDomain hc h1)]

theorem glaisher_of_g2 (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : GDomain (layer2 T2) p) :
    glaisherPerm T2 T3 hm n p = gPerm (layer2 T2) hm n p := by
  have h1 := gDomain_gPerm _ hm h
  have h2 : ¬ GDomain (layer3 T3 T2) (gPerm (layer2 T2) hm n p) :=
    fun hg => gDomain3_not_2 T2 T3 hg h1
  show crystalPermGG T2 T3 hm n (gPerm (layer3 T3 T2) hm n
    (gPerm (layer2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_gDomain _ h), gPerm_of_not _ hm h2,
    crystalPermGG_of_g T2 T3 hm (Or.inl h1)]

theorem glaisher_of_g3 (hm : 0 < m) {n : ℕ} {p : Nat.Partition n}
    (h : GDomain (layer3 T3 T2) p) :
    glaisherPerm T2 T3 hm n p = gPerm (layer3 T3 T2) hm n p := by
  show crystalPermGG T2 T3 hm n (gPerm (layer3 T3 T2) hm n
    (gPerm (layer2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_gDomain _ h),
    gPerm_of_not _ hm (gDomain3_not_2 T2 T3 h),
    crystalPermGG_of_g T2 T3 hm (Or.inr (gDomain_gPerm _ hm h))]

theorem glaisher_of_crystal (hm : 0 < m) {n : ℕ} {p : Nat.Partition n} (h : CrystalDomain m p)
    (hg : ¬ (GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p)) :
    glaisherPerm T2 T3 hm n p = crystalPerm m n hm p := by
  show crystalPermGG T2 T3 hm n (gPerm (layer3 T3 T2) hm n
    (gPerm (layer2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm (not_blockDomain_of_crystalDomain h),
    gPerm_of_not _ hm (fun h' => hg (Or.inl h')), gPerm_of_not _ hm (fun h' => hg (Or.inr h')),
    crystalPermGG_of_not_g T2 T3 hm hg]

theorem glaisher_of_not (hm : 0 < m) {n : ℕ} {p : Nat.Partition n}
    (h : ¬ GlaisherDomain T2 T3 p) : glaisherPerm T2 T3 hm n p = p := by
  unfold GlaisherDomain at h
  push_neg at h
  obtain ⟨hb, h2, h3, hc⟩ := h
  have hg : ¬ (GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p) := by tauto
  show crystalPermGG T2 T3 hm n (gPerm (layer3 T3 T2) hm n
    (gPerm (layer2 T2) hm n (blockPerm m n hm p))) = _
  rw [blockPerm_of_not hm hb, gPerm_of_not _ hm h2, gPerm_of_not _ hm h3,
    crystalPermGG_of_not_g T2 T3 hm hg, crystalPerm_of_not hm (fun h' => hg (hc h'))]

theorem crystal_keeps_not_g (hm : 0 < m) {n : ℕ} {q : Nat.Partition n}
    (hq : ¬ (GDomain (layer2 T2) q ∨ GDomain (layer3 T3 T2) q)) :
    ¬ (GDomain (layer2 T2) (crystalPerm m n hm q) ∨ GDomain (layer3 T3 T2) (crystalPerm m n hm q)) :=
  fun h => hq ((or_congr (gDomain_crystalPerm_iff (layer2 T2) hm q)
    (gDomain_crystalPerm_iff (layer3 T3 T2) hm q)).2 h)

theorem glaisherDomain_iff (hm : 0 < m) {n : ℕ} (p : Nat.Partition n) :
    GlaisherDomain T2 T3 p ↔ GlaisherDomain T2 T3 (glaisherPerm T2 T3 hm n p) := by
  constructor
  · rintro (h | h | h | ⟨h, hg⟩)
    · rw [glaisher_of_block T2 T3 hm h]; exact Or.inl (blockDomain_blockPerm hm h)
    · rw [glaisher_of_g2 T2 T3 hm h]; exact Or.inr (Or.inl (gDomain_gPerm _ hm h))
    · rw [glaisher_of_g3 T2 T3 hm h]; exact Or.inr (Or.inr (Or.inl (gDomain_gPerm _ hm h)))
    · rw [glaisher_of_crystal T2 T3 hm h hg]
      exact Or.inr (Or.inr (Or.inr ⟨crystalDomain_crystalPerm hm h, crystal_keeps_not_g T2 T3 hm hg⟩))
  · intro h
    by_contra hp
    rw [glaisher_of_not T2 T3 hm hp] at h
    exact hp h

theorem iterate_stays {α : Type*} {f : α → α} {P : α → Prop} (hf : ∀ x, P x → P (f x)) {x : α}
    (hx : P x) : ∀ k, P (f^[k] x) := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih

theorem iterate_agree {α : Type*} {f g : α → α} {P : α → Prop} (hf : ∀ x, P x → g x = f x)
    (hP : ∀ x, P x → P (f x)) {x : α} (hx : P x) : ∀ k, g^[k] x = f^[k] x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hf _ (iterate_stays hP hx k)]

/-- **Order `m`.** -/
theorem glaisherPerm_pow (hm : 0 < m) (n : ℕ) : glaisherPerm T2 T3 hm n ^ m = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  by_cases hb : BlockDomain m p
  · rw [iterate_agree (f := blockPerm m n hm) (g := glaisherPerm T2 T3 hm n) (P := BlockDomain m)
      (fun x hx => glaisher_of_block T2 T3 hm hx)
      (fun x hx => blockDomain_blockPerm hm hx) hb m,
      Equiv.Perm.iterate_eq_pow, blockPerm_pow, Equiv.Perm.one_apply]
  by_cases h2 : GDomain (layer2 T2) p
  · rw [iterate_agree (f := gPerm (layer2 T2) hm n) (g := glaisherPerm T2 T3 hm n)
      (P := GDomain (layer2 T2)) (fun x hx => glaisher_of_g2 T2 T3 hm hx)
      (fun x hx => gDomain_gPerm _ hm hx) h2 m,
      Equiv.Perm.iterate_eq_pow, gPerm_pow, Equiv.Perm.one_apply]
  by_cases h3 : GDomain (layer3 T3 T2) p
  · rw [iterate_agree (f := gPerm (layer3 T3 T2) hm n) (g := glaisherPerm T2 T3 hm n)
      (P := GDomain (layer3 T3 T2)) (fun x hx => glaisher_of_g3 T2 T3 hm hx)
      (fun x hx => gDomain_gPerm _ hm hx) h3 m,
      Equiv.Perm.iterate_eq_pow, gPerm_pow, Equiv.Perm.one_apply]
  have hg : ¬ (GDomain (layer2 T2) p ∨ GDomain (layer3 T3 T2) p) := by tauto
  by_cases hc : CrystalDomain m p
  · rw [iterate_agree (f := crystalPerm m n hm) (g := glaisherPerm T2 T3 hm n)
      (P := fun x => CrystalDomain m x ∧
        ¬ (GDomain (layer2 T2) x ∨ GDomain (layer3 T3 T2) x))
      (fun x hx => glaisher_of_crystal T2 T3 hm hx.1 hx.2)
      (fun x hx => ⟨crystalDomain_crystalPerm hm hx.1, crystal_keeps_not_g T2 T3 hm hx.2⟩)
      ⟨hc, hg⟩ m, Equiv.Perm.iterate_eq_pow, crystalPerm_pow, Equiv.Perm.one_apply]
  · have hn : ¬ GlaisherDomain T2 T3 p := by
      rintro (h | h | h | ⟨h, _⟩) <;> contradiction
    have key : ∀ k, (glaisherPerm T2 T3 hm n)^[k] p = p := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, glaisher_of_not T2 T3 hm hn]
    exact key m

/-- **Rank.** For odd `m`, on its domain `glaisherPerm` raises Dyson's rank by `1` mod `m`. -/
theorem rank_glaisherPerm (hm : Odd m) {n : ℕ} {p : Nat.Partition n}
    (h : GlaisherDomain T2 T3 p) :
    ((rank (glaisherPerm T2 T3 hm.pos n p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  rcases h with h | h | h | ⟨h, hg⟩
  · rw [glaisher_of_block T2 T3 hm.pos h]; exact rank_blockPerm hm h
  · rw [glaisher_of_g2 T2 T3 hm.pos h]; exact rank_gPerm _ hm.pos h
  · rw [glaisher_of_g3 T2 T3 hm.pos h]; exact rank_gPerm _ hm.pos h
  · rw [glaisher_of_crystal T2 T3 hm.pos h hg]; exact rank_crystalPerm hm h

/-- **Equidistribution on the union of the domains, for every `n`.** -/
theorem glaisherDomain_equidistributed (hm : Odd m) (n : ℕ) (x y : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // GlaisherDomain T2 T3 p} =>
        ((rank p.1 : ℤ) : ZMod m) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // GlaisherDomain T2 T3 p} =>
        ((rank p.1 : ℤ) : ZMod m) = y).card := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  let σ : Equiv.Perm {p : Nat.Partition n // GlaisherDomain T2 T3 p} :=
    (glaisherPerm T2 T3 hm.pos n).subtypePerm (glaisherDomain_iff T2 T3 hm.pos)
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod m) = ((rank q.1 : ℤ) : ZMod m) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact rank_glaisherPerm T2 T3 hm q.2
  exact card_fiber_eq_of_perm (fun p => ((rank p.1 : ℤ) : ZMod m)) σ hσ x y

end stage

end OPAC001
