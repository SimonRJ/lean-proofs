module

public import Opac005.Counting

@[expose] public section

/-!
# OPAC-005: assembly

The lattice sum `S` with finite Laurent factor `P_t(z) = (1-z^{5t})/(1-z^5)`
is coefficientwise nonnegative by the involution pairing, and
`[5]_z S` is the crank generating series by the rotation identity.
Convolving with `D(q)^{-8}` gives the quotient `H_{n,j}`.
-/

namespace Opac005

open Classical

/-- Coefficient of `z^m` in `P_t(z) = (1-z^{5t})/(1-z^5)`. -/
def pCoeff (t m : ℤ) : ℤ :=
  if m % 5 = 0 then
    if 0 ≤ m / 5 ∧ m / 5 < t then 1
    else if t ≤ m / 5 ∧ m / 5 < 0 then -1
    else 0
  else 0

theorem pCoeff_zero_left (m : ℤ) : pCoeff 0 m = 0 := by
  unfold pCoeff
  split_ifs <;> omega

theorem pCoeff_nonneg_of_pos {t : ℤ} (ht : 0 < t) (m : ℤ) :
    0 ≤ pCoeff t m := by
  unfold pCoeff
  split_ifs <;> omega

theorem pCoeff_neg (t m : ℤ) : pCoeff (-t) (m - 5 * t) = -pCoeff t m := by
  unfold pCoeff
  have hmod : (m - 5 * t) % 5 = m % 5 := by omega
  have hdiv : (m - 5 * t) / 5 = m / 5 - t := by omega
  rw [hmod, hdiv]
  by_cases hm : m % 5 = 0
  · rw [if_pos hm, if_pos hm]
    split_ifs <;> omega
  · rw [if_neg hm, if_neg hm]
    norm_num

theorem abs_le_of_pCoeff_ne_zero {t m : ℤ} (h : pCoeff t m ≠ 0) :
    |m| ≤ 5 * |t| := by
  unfold pCoeff at h
  split_ifs at h with hm h1 h2
  · have hm_eq : m = 5 * (m / 5) := by omega
    have habs : |m / 5| ≤ |t| := by
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ m / 5),
        abs_of_nonneg (by omega : (0 : ℤ) ≤ t)]
      omega
    calc |m| = 5 * |m / 5| := by rw [hm_eq]; simp [abs_mul]
      _ ≤ 5 * |t| := by omega
  · have hm_eq : m = 5 * (m / 5) := by omega
    have habs : |m / 5| ≤ |t| := by
      rw [abs_of_neg (by omega : m / 5 < 0),
        abs_of_neg (by omega : t < 0)]
      omega
    calc |m| = 5 * |m / 5| := by rw [hm_eq]; simp [abs_mul]
      _ ≤ 5 * |t| := by omega
  all_goals exact absurd rfl h

/-- Coefficient of `q^e u^j z^c` in the lattice sum `S`. -/
noncomputable def sCoeff (e : ℕ) (j c : ℤ) : ℤ :=
  ∑ x ∈ Lattice.latticeFinset e,
    pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j

theorem sCoeff_nonneg (e : ℕ) (j c : ℤ) : 0 ≤ sCoeff e j c := by
  have hpair : sCoeff e j c
      = ∑ x ∈ (Lattice.latticeFinset e).filter (fun x ↦ 0 < x.x4),
          pCoeff x.x4 (c - x.L)
            * (wCoeff 2 x ((e : ℤ) - x.Q) j
              - wCoeff 2 x.iota ((e : ℤ) - x.Q - x.x4) j) := by
    unfold sCoeff
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Lattice.latticeFinset e) (fun x ↦ 0 < x.x4)
      (fun x ↦ pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j)
    rw [← hsplit]
    have hneg : ∑ x ∈ (Lattice.latticeFinset e).filter
          (fun x ↦ ¬0 < x.x4),
          pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j
        = ∑ x ∈ (Lattice.latticeFinset e).filter
            (fun x ↦ 0 < x.x4 ∧ x.Q + x.x4 ≤ (e : ℤ)),
            -(pCoeff x.x4 (c - x.L)
              * wCoeff 2 x.iota ((e : ℤ) - x.Q - x.x4) j) := by
      have hzero : ∑ x ∈ (Lattice.latticeFinset e).filter
            (fun x ↦ ¬0 < x.x4),
            pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j
          = ∑ x ∈ (Lattice.latticeFinset e).filter (fun x ↦ x.x4 < 0),
              pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j := by
        symm
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, by omega⟩
        · intro x hx hx'
          simp only [Finset.mem_filter] at hx hx'
          have hx4 : x.x4 = 0 := by
            have hnot : ¬x.x4 < 0 := fun h ↦ hx' ⟨hx.1, h⟩
            omega
          rw [hx4, pCoeff_zero_left, zero_mul]
      rw [hzero]
      apply Finset.sum_bij (fun x _ ↦ x.iota)
      · intro x hx
        simp only [Finset.mem_filter, Lattice.mem_latticeFinset] at hx ⊢
        refine ⟨?_, ?_, ?_⟩
        · have hQ := Lattice.Q_iota x
          have hi4 : x.iota.x4 = -x.x4 := rfl
          omega
        · have hi4 : x.iota.x4 = -x.x4 := rfl
          omega
        · have hQ := Lattice.Q_iota x
          have hi4 : x.iota.x4 = -x.x4 := rfl
          omega
      · intro x _ y _ h
        have h2 := congrArg Lattice.iota h
        rwa [Lattice.iota_iota, Lattice.iota_iota] at h2
      · intro y hy
        simp only [Finset.mem_filter, Lattice.mem_latticeFinset] at hy
        refine ⟨y.iota, ?_, Lattice.iota_iota y⟩
        simp only [Finset.mem_filter, Lattice.mem_latticeFinset]
        refine ⟨?_, ?_⟩
        · have hQ := Lattice.Q_iota y
          have hi4 : y.iota.x4 = -y.x4 := rfl
          omega
        · have hi4 : y.iota.x4 = -y.x4 := rfl
          omega
      · intro x _
        have hL : c - x.iota.L = (c - x.L) - 5 * x.x4 := by
          rw [Lattice.L_iota]
          ring
        show pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j
          = -(pCoeff x.iota.x4 (c - x.iota.L)
              * wCoeff 2 x.iota.iota
                  ((e : ℤ) - x.iota.Q - x.iota.x4) j)
        rw [Lattice.iota_iota, hL]
        have hp : pCoeff x.iota.x4 ((c - x.L) - 5 * x.x4)
            = -pCoeff x.x4 (c - x.L) := by
          have h := pCoeff_neg x.x4 (c - x.L)
          have hi4 : x.iota.x4 = -x.x4 := rfl
          rw [hi4]
          exact h
        rw [hp]
        have hQ' : (e : ℤ) - x.Q = (e : ℤ) - x.iota.Q - x.iota.x4 := by
          rw [Lattice.Q_iota]
          have hi4 : x.iota.x4 = -x.x4 := rfl
          rw [hi4]
          ring
        rw [← hQ']
        ring
    rw [hneg]
    have hpos_split : ∑ x ∈ (Lattice.latticeFinset e).filter
          (fun x ↦ 0 < x.x4),
          pCoeff x.x4 (c - x.L)
            * (wCoeff 2 x ((e : ℤ) - x.Q) j
              - wCoeff 2 x.iota ((e : ℤ) - x.Q - x.x4) j)
        = (∑ x ∈ (Lattice.latticeFinset e).filter (fun x ↦ 0 < x.x4),
            pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j)
          + ∑ x ∈ (Lattice.latticeFinset e).filter
              (fun x ↦ 0 < x.x4 ∧ x.Q + x.x4 ≤ (e : ℤ)),
              -(pCoeff x.x4 (c - x.L)
                * wCoeff 2 x.iota ((e : ℤ) - x.Q - x.x4) j) := by
      rw [Finset.sum_congr rfl (g := fun x ↦
        pCoeff x.x4 (c - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j
          + -(pCoeff x.x4 (c - x.L)
              * wCoeff 2 x.iota ((e : ℤ) - x.Q - x.x4) j))
        (fun x _ ↦ by ring), Finset.sum_add_distrib]
      congr 1
      symm
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      · intro x hx hx'
        simp only [Finset.mem_filter] at hx hx'
        have hdeg : (e : ℤ) - x.Q - x.x4 < 0 := by
          have hnot : ¬x.Q + x.x4 ≤ (e : ℤ) :=
            fun h ↦ hx' ⟨hx.1, hx.2, h⟩
          omega
        rw [wCoeff_eq_zero_of_neg hdeg, mul_zero, neg_zero]
    rw [hpos_split]
  rw [hpair]
  apply Finset.sum_nonneg
  intro x hx
  simp only [Finset.mem_filter] at hx
  apply mul_nonneg (pCoeff_nonneg_of_pos hx.2 _)
  have h := wCoeff_sub_iota_nonneg hx.2 ((e : ℤ) - x.Q) j
  have e1 : (e : ℤ) - x.Q - x.x4 = ((e : ℤ) - x.Q) - x.x4 := by ring
  rw [e1]
  exact h


/-- Five-term sum of `pCoeff`: coefficient of `[5]_z P_t(z)`. -/
def qCoeff (t m : ℤ) : ℤ :=
  ∑ i ∈ Finset.range 5, pCoeff t (m - i)

theorem qCoeff_eq (t m : ℤ) :
    qCoeff t m = (if 0 ≤ m ∧ m < 5 * t then 1 else 0)
      - (if 5 * t ≤ m ∧ m < 0 then 1 else 0) := by
  unfold qCoeff
  rw [Finset.sum_eq_single (m % 5).toNat]
  · have hcast : (((m % 5).toNat : ℕ) : ℤ) = m % 5 := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m % 5)]
    rw [hcast]
    unfold pCoeff
    have hmod : (m - m % 5) % 5 = 0 := by omega
    have hdiv : (m - m % 5) / 5 = m / 5 := by omega
    rw [if_pos hmod, hdiv]
    split_ifs <;> omega
  · intro i hi hine
    rw [Finset.mem_range] at hi
    unfold pCoeff
    rw [if_neg]
    intro hmod
    apply hine
    have : (i : ℤ) = m % 5 := by omega
    have hcast : (((m % 5).toNat : ℕ) : ℤ) = m % 5 := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m % 5)]
    omega
  · intro hcon
    rw [Finset.mem_range] at hcon
    have h1 : m % 5 < 5 := by omega
    have h2 : (m % 5).toNat < 5 := by omega
    exact absurd h2 hcon

theorem qCoeff_sub (t m : ℤ) :
    qCoeff t m - qCoeff t (m - 1)
      = (if m = 0 then 1 else 0) - (if m = 5 * t then 1 else 0) := by
  rw [qCoeff_eq, qCoeff_eq]
  split_ifs <;> omega

/-- Coefficient of `q^e u^j z^c` in `Σ_x z^{cc(x)} q^{Q(x)} W_x/D²`. -/
noncomputable def aCoeff (e : ℕ) (j c : ℤ) : ℤ :=
  ∑ x ∈ Lattice.latticeFinset e,
    if x.cc = c then wCoeff 2 x ((e : ℤ) - x.Q) j else 0

theorem coord_abs_le_of_mem {e : ℕ} {x : Lattice}
    (hx : x ∈ Lattice.latticeFinset e) :
    |x.x0| ≤ 20 * e + 20 ∧ |x.x1| ≤ 20 * e + 20
      ∧ |x.x2| ≤ 20 * e + 20 ∧ |x.x3| ≤ 20 * e + 20
      ∧ |x.x4| ≤ 20 * e + 20 := by
  rw [Lattice.mem_latticeFinset] at hx
  obtain ⟨h0, h1, h2, h3, h4⟩ := Lattice.abs_coord_le x
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem abs_L_le_of_mem {e : ℕ} {x : Lattice}
    (hx : x ∈ Lattice.latticeFinset e) :
    |x.L| ≤ 140 * e + 141 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := coord_abs_le_of_mem hx
  have hbound : |x.L| ≤ 1 + |x.x1| + 2 * |x.x2| + 3 * |x.x3| + |x.x4| := by
    calc |x.L| = |(1 + x.x1 + 2 * x.x2 + 3 * x.x3) + (-x.x4)| := by
          unfold Lattice.L
          congr 1
      _ ≤ |1 + x.x1 + 2 * x.x2 + 3 * x.x3| + |-x.x4| := abs_add_le _ _
      _ ≤ (|1 + x.x1 + 2 * x.x2| + 3 * |x.x3|) + |x.x4| := by
          rw [abs_neg]
          have h := abs_add_le (1 + x.x1 + 2 * x.x2) (3 * x.x3)
          have h3' : |3 * x.x3| = 3 * |x.x3| := by
            rw [abs_mul]; norm_num
          omega
      _ ≤ ((|1 + x.x1| + |2 * x.x2|) + 3 * |x.x3|) + |x.x4| := by
          have h := abs_add_le (1 + x.x1) (2 * x.x2)
          have h2' : |2 * x.x2| = 2 * |x.x2| := by
            rw [abs_mul]; norm_num
          omega
      _ ≤ 1 + |x.x1| + 2 * |x.x2| + 3 * |x.x3| + |x.x4| := by
          have h := abs_add_le (1 : ℤ) x.x1
          have h2' : |2 * x.x2| = 2 * |x.x2| := by
            rw [abs_mul]; norm_num
          norm_num at h
          omega
  push_cast at h1 h2 h3 h4 ⊢
  omega

theorem abs_cc_le_of_mem {e : ℕ} {x : Lattice}
    (hx : x ∈ Lattice.latticeFinset e) :
    |x.cc| ≤ 200 * e + 200 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := coord_abs_le_of_mem hx
  have hbound : |x.cc| ≤ |x.x1| + 2 * |x.x2| + 3 * |x.x3| + 4 * |x.x4| := by
    calc |x.cc| = |(x.x1 + 2 * x.x2 + 3 * x.x3) + 4 * x.x4| := by
          unfold Lattice.cc
          congr 1
      _ ≤ |x.x1 + 2 * x.x2 + 3 * x.x3| + |4 * x.x4| := abs_add_le _ _
      _ ≤ (|x.x1 + 2 * x.x2| + 3 * |x.x3|) + 4 * |x.x4| := by
          have h := abs_add_le (x.x1 + 2 * x.x2) (3 * x.x3)
          have h3' : |3 * x.x3| = 3 * |x.x3| := by
            rw [abs_mul]; norm_num
          have h4' : |4 * x.x4| = 4 * |x.x4| := by
            rw [abs_mul]; norm_num
          omega
      _ ≤ |x.x1| + 2 * |x.x2| + 3 * |x.x3| + 4 * |x.x4| := by
          have h := abs_add_le x.x1 (2 * x.x2)
          have h2' : |2 * x.x2| = 2 * |x.x2| := by
            rw [abs_mul]; norm_num
          omega
  push_cast at h1 h2 h3 h4 ⊢
  omega

theorem sCoeff_eq_zero_of_abs_gt {e : ℕ} {j c : ℤ}
    (hc : 300 * (e + 1) < |c|) : sCoeff e j c = 0 := by
  unfold sCoeff
  apply Finset.sum_eq_zero
  intro x hx
  by_contra hcon
  have hp : pCoeff x.x4 (c - x.L) ≠ 0 := by
    intro hp0
    apply hcon
    rw [hp0, zero_mul]
  have h1 := abs_le_of_pCoeff_ne_zero hp
  have hL := abs_L_le_of_mem hx
  have hx4 := (coord_abs_le_of_mem hx).2.2.2.2
  have htri : |c| ≤ |c - x.L| + |x.L| := by
    calc |c| = |(c - x.L) + x.L| := by congr 1; ring
      _ ≤ |c - x.L| + |x.L| := abs_add_le _ _
  push_cast at hc h1 hL hx4
  omega

theorem aCoeff_eq_zero_of_abs_gt {e : ℕ} {j c : ℤ}
    (hc : 300 * (e + 1) < |c|) : aCoeff e j c = 0 := by
  unfold aCoeff
  apply Finset.sum_eq_zero
  intro x hx
  rw [if_neg]
  intro hcc
  have h := abs_cc_le_of_mem hx
  rw [hcc] at h
  push_cast at hc h
  omega

/-- Rotation identity: `[5]_z S` equals the crank lattice sum. -/
theorem five_sum_sCoeff (e : ℕ) (j c : ℤ) :
    ∑ i ∈ Finset.range 5, sCoeff e j (c - i) = aCoeff e j c := by
  have hdiff : ∀ d : ℤ,
      (∑ i ∈ Finset.range 5, sCoeff e j (d - i))
        - (∑ i ∈ Finset.range 5, sCoeff e j (d - 1 - i))
      = aCoeff e j d - aCoeff e j (d - 1) := by
    intro d
    have hB : ∀ d' : ℤ, ∑ i ∈ Finset.range 5, sCoeff e j (d' - i)
        = ∑ x ∈ Lattice.latticeFinset e,
            qCoeff x.x4 (d' - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j := by
      intro d'
      unfold sCoeff qCoeff
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      ring
    rw [hB d, hB (d - 1), ← Finset.sum_sub_distrib]
    have hterm : ∀ x : Lattice,
        qCoeff x.x4 (d - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j
          - qCoeff x.x4 (d - 1 - x.L) * wCoeff 2 x ((e : ℤ) - x.Q) j
        = (if x.L = d then wCoeff 2 x ((e : ℤ) - x.Q) j else 0)
          - (if x.cc = d - 1 then wCoeff 2 x ((e : ℤ) - x.Q) j else 0) := by
      intro x
      have hq := qCoeff_sub x.x4 (d - x.L)
      have e1 : d - 1 - x.L = (d - x.L) - 1 := by ring
      rw [e1]
      have hL5 := Lattice.L_add_five_x4 x
      have hcond1 : (d - x.L = 0) ↔ x.L = d := by omega
      have hcond2 : (d - x.L = 5 * x.x4) ↔ x.cc = d - 1 := by omega
      rw [← sub_mul, hq]
      by_cases h1 : x.L = d <;> by_cases h2 : x.cc = d - 1
      · have hx4 : x.x4 = 0 := by omega
        simp [hcond1, hcond2, h1, h2, hx4]
      · have hx4 : x.x4 ≠ 0 := by omega
        simp [hcond1, hcond2, h1, h2, hx4]
      all_goals simp [hcond1, hcond2, h1, h2]
    rw [Finset.sum_congr rfl (fun x _ ↦ hterm x),
      Finset.sum_sub_distrib]
    congr 1
    · symm
      unfold aCoeff
      apply Finset.sum_bij (fun y _ ↦ y.rho)
      · intro y hy
        rw [Lattice.mem_latticeFinset] at hy ⊢
        rw [Lattice.Q_rho]
        exact hy
      · intro a _ b _ h
        apply Lattice.ext
        · have := congrArg Lattice.x4 h
          simpa using this
        · have := congrArg Lattice.x0 h
          simpa using this
        · have := congrArg Lattice.x1 h
          simpa using this
        · have := congrArg Lattice.x2 h
          simpa using this
        · have := congrArg Lattice.x3 h
          simpa using this
      · intro x hx
        rw [Lattice.mem_latticeFinset] at hx
        refine ⟨⟨x.x4, x.x0, x.x1, x.x2, x.x3, by
          have hsum := x.sum_eq
          omega⟩, ?_, ?_⟩
        · rw [Lattice.mem_latticeFinset]
          show (⟨x.x4, x.x0, x.x1, x.x2, x.x3, _⟩ : Lattice).Q ≤ e
          have hQ : (⟨x.x4, x.x0, x.x1, x.x2, x.x3, by
                have hsum := x.sum_eq
                omega⟩ : Lattice).rho = x := by
            apply Lattice.ext <;> rfl
          have hQr := Lattice.Q_rho
            (⟨x.x4, x.x0, x.x1, x.x2, x.x3, by
              have hsum := x.sum_eq
              omega⟩ : Lattice)
          rw [hQ] at hQr
          omega
        · apply Lattice.ext <;> rfl
      · intro y _
        rw [Lattice.L_rho, Lattice.Q_rho, wCoeff_rho]
  have hsupp : ∀ d : ℤ, d ≤ -300 * (e + 1) - 1 →
      (∑ i ∈ Finset.range 5, sCoeff e j (d - i)) = 0
        ∧ aCoeff e j d = 0 := by
    intro d hd
    constructor
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      apply sCoeff_eq_zero_of_abs_gt
      have h1 : d - i ≤ -300 * (e + 1) - 1 := by
        have hi' : (i : ℤ) ≥ 0 := by positivity
        push_cast at hd ⊢
        omega
      rw [abs_of_neg (by push_cast at h1 ⊢; omega)]
      push_cast at h1 ⊢
      omega
    · apply aCoeff_eq_zero_of_abs_gt
      rw [abs_of_neg (by push_cast at hd ⊢; omega)]
      push_cast at hd ⊢
      omega
  set D : ℤ → ℤ := fun d ↦ (∑ i ∈ Finset.range 5, sCoeff e j (d - i))
    - aCoeff e j d with hD
  have hDstep : ∀ d : ℤ, D d = D (d - 1) := by
    intro d
    have h := hdiff d
    unfold D
    omega
  have hDpow : ∀ k : ℕ, D (c - k) = D c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c - (k + 1 : ℕ) = (c - k) - 1 := by push_cast; ring
      rw [e1, ← hDstep (c - k), ih]
  obtain ⟨hB0, hA0⟩ := hsupp (c - (c + 300 * (e + 1) + 1).toNat) (by
    have h1 : (0 : ℤ) ≤ c + 300 * (e + 1) + 1 ∨
        c + 300 * (e + 1) + 1 < 0 := by omega
    rcases h1 with h1 | h1
    · have h2 : ((c + 300 * (e + 1) + 1).toNat : ℤ)
          = c + 300 * (e + 1) + 1 := Int.toNat_of_nonneg h1
      push_cast at h2 ⊢
      omega
    · have h2 : (c + 300 * (e + 1) + 1).toNat = 0 := by omega
      rw [h2]
      push_cast at h1 ⊢
      omega)
  have hDc : D c = 0 := by
    rw [← hDpow (c + 300 * (e + 1) + 1).toNat]
    unfold D
    rw [hB0, hA0, sub_zero]
  unfold D at hDc
  omega



/-- Coefficients of the quotient `H_{n,j}`: convolution of `S` with
`D(q)^{-8}`. -/
noncomputable def hCoeff (n : ℕ) (j c : ℤ) : ℤ :=
  ∑ s ∈ Finset.range (n + 2), sCoeff (n + 1 - s) j c * dinvPow 8 s

theorem hCoeff_nonneg (n : ℕ) (j c : ℤ) : 0 ≤ hCoeff n j c := by
  unfold hCoeff
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (sCoeff_nonneg _ _ _) (dinvPow_nonneg _ _)

theorem hCoeff_eq_zero_of_abs_gt {n : ℕ} {j c : ℤ}
    (hc : 300 * (n + 2) < |c|) : hCoeff n j c = 0 := by
  unfold hCoeff
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finset.mem_range] at hs
  rw [sCoeff_eq_zero_of_abs_gt (e := n + 1 - s) (by
    have h1 : 300 * ((n + 1 - s) + 1) ≤ 300 * (n + 2) := by
      apply Nat.mul_le_mul_left
      omega
    push_cast at h1 hc ⊢
    omega), zero_mul]

theorem wCoeff_ten_eq_sum_range (x : Lattice) (E j : ℤ) (d : ℕ)
    (hE : E ≤ d) :
    wCoeff 10 x E j
      = ∑ s ∈ Finset.range (d + 1), wCoeff 2 x (E - s) j * dinvPow 8 s := by
  unfold wCoeff
  rw [coeffSign_ten_eq_sum x.eps_eq_one_or_neg_one]
  apply Finset.sum_subset
  · intro s hs
    rw [Finset.mem_range] at hs ⊢
    have h1 : E.toNat ≤ d := by
      have h2 := Int.toNat_le_toNat hE
      simpa using h2
    exact Nat.lt_of_lt_of_le hs (Nat.add_le_add_right h1 1)
  · intro s hs hs'
    rw [Finset.mem_range] at hs hs'
    rw [coeffSign_eq_zero_of_neg (by
      by_cases hE0 : E < 0
      · have hs0 : (0 : ℤ) ≤ s := by positivity
        omega
      · have htoNat : (E.toNat : ℤ) = E := Int.toNat_of_nonneg (by omega)
        push Not at hs'
        omega) x.eps_eq_one_or_neg_one, zero_mul]

set_option maxHeartbeats 800000 in
/-- Five-term sum of `hCoeff` equals the crank coefficient. -/
theorem five_sum_hCoeff (n : ℕ) (j c : ℤ) :
    ∑ i ∈ Finset.range 5, hCoeff n j (c - i) = crankCoeff n j c := by
  have h1 : ∑ i ∈ Finset.range 5, hCoeff n j (c - i)
      = ∑ s ∈ Finset.range (n + 2),
          aCoeff (n + 1 - s) j c * dinvPow 8 s := by
    unfold hCoeff
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul, five_sum_sCoeff]
  rw [h1, crankCoeff_eq_sum_lattice]
  have h2 : ∀ s ∈ Finset.range (n + 2),
      aCoeff (n + 1 - s) j c * dinvPow 8 s
        = ∑ x ∈ Lattice.latticeFinset (n + 1),
            (if x.cc = c then wCoeff 2 x ((n : ℤ) + 1 - s - x.Q) j
             else 0) * dinvPow 8 s := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hs' : s ≤ n + 1 := by omega
    have hcast : ((n + 1 - s : ℕ) : ℤ) = (n : ℤ) + 1 - s := by
      push_cast [Nat.cast_sub hs']
      ring
    calc aCoeff (n + 1 - s) j c * dinvPow 8 s
        = ∑ x ∈ Lattice.latticeFinset (n + 1 - s),
            (if x.cc = c
              then wCoeff 2 x (((n + 1 - s : ℕ) : ℤ) - x.Q) j
              else 0) * dinvPow 8 s := by
          unfold aCoeff
          rw [Finset.sum_mul]
      _ = ∑ x ∈ Lattice.latticeFinset (n + 1),
            (if x.cc = c
              then wCoeff 2 x (((n + 1 - s : ℕ) : ℤ) - x.Q) j
              else 0) * dinvPow 8 s := by
          apply Finset.sum_subset
          · intro x hx
            rw [Lattice.mem_latticeFinset] at hx ⊢
            rw [hcast] at hx
            push_cast at hx ⊢
            omega
          · intro x hx hx'
            rw [Lattice.mem_latticeFinset] at hx hx'
            by_cases hcc : x.cc = c
            · rw [if_pos hcc]
              have hdeg : ((n + 1 - s : ℕ) : ℤ) - x.Q < 0 := by
                omega
              rw [wCoeff_eq_zero_of_neg hdeg, zero_mul]
            · rw [if_neg hcc, zero_mul]
      _ = ∑ x ∈ Lattice.latticeFinset (n + 1),
            (if x.cc = c then wCoeff 2 x ((n : ℤ) + 1 - s - x.Q) j
             else 0) * dinvPow 8 s := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hcast]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Lattice.mem_latticeFinset] at hx
  by_cases hcc : x.cc = c
  · rw [if_pos hcc]
    have hsum : ∑ s ∈ Finset.range (n + 2),
          (if x.cc = c then wCoeff 2 x ((n : ℤ) + 1 - s - x.Q) j else 0)
            * dinvPow 8 s
        = ∑ s ∈ Finset.range (n + 2),
            wCoeff 2 x (((n : ℤ) + 1 - x.Q) - s) j * dinvPow 8 s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [if_pos hcc]
      congr 2
      ring
    rw [hsum, ← wCoeff_ten_eq_sum_range x ((n : ℤ) + 1 - x.Q) j (n + 1)
      (by
        have hQ := Lattice.Q_nonneg x
        push_cast
        omega)]
  · rw [if_neg hcc]
    apply Finset.sum_eq_zero
    intro s _
    rw [if_neg hcc, zero_mul]

/-- The quotient Laurent polynomial `H_{n,j}`. -/
noncomputable def hPoly (n : ℕ) (j : ℤ) : LaurentPolynomial ℤ :=
  ∑ c ∈ Finset.Icc (-(300 * (n + 2) : ℤ)) (300 * (n + 2)),
    LaurentPolynomial.C (hCoeff n j c) * LaurentPolynomial.T c

theorem coeff_hPoly (n : ℕ) (j k : ℤ) :
    (hPoly n j).coeff k = hCoeff n j k := by
  unfold hPoly
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ Finset.Icc (-(300 * (n + 2) : ℤ)) (300 * (n + 2))
  · rw [Finset.sum_eq_single k]
    · rw [← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single_apply, if_pos rfl]
    · intro c _ hck
      rw [← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single_apply, if_neg hck]
    · intro hcon
      exact absurd hk hcon
  · rw [Finset.sum_eq_zero]
    · symm
      apply hCoeff_eq_zero_of_abs_gt
      rw [Finset.mem_Icc] at hk
      push Not at hk
      by_cases h1 : k < -(300 * (n + 2) : ℤ)
      · rw [abs_of_neg (by push_cast at h1 ⊢; omega)]
        push_cast at h1 ⊢
        omega
      · have h2 : (300 * (n + 2) : ℤ) < k := hk (by omega)
        rw [abs_of_pos (by push_cast at h2 ⊢; omega)]
        push_cast at h2 ⊢
        omega
    · intro c _
      rw [← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single_apply, if_neg]
      intro hkc
      apply hk
      rw [← hkc]
      assumption

theorem coeff_T_mul (i c : ℤ) (H : LaurentPolynomial ℤ) :
    (LaurentPolynomial.T i * H).coeff c = H.coeff (c - i) := by
  have hT : (LaurentPolynomial.T i : LaurentPolynomial ℤ)
      = AddMonoidAlgebra.single i 1 := by
    rw [LaurentPolynomial.single_eq_C_mul_T]
    simp
  rw [hT]
  have h := AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff
    (m := i) (r := (1 : ℤ)) (x := H) (m₁ := c) (c - i)
    (fun m' _ ↦ by constructor <;> intro h <;> omega)
  simpa using h

theorem coeff_fiveCyclotomic_mul (H : LaurentPolynomial ℤ) (c : ℤ) :
    (fiveCyclotomic * H).coeff c
      = ∑ i ∈ Finset.range 5, H.coeff (c - i) := by
  unfold fiveCyclotomic
  rw [add_mul, add_mul, add_mul, add_mul]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, one_mul]
  rw [coeff_T_mul, coeff_T_mul, coeff_T_mul, coeff_T_mul]
  norm_num [Finset.sum_range_succ]

/-- OPAC-005, fixed BG-rank: `[5]_z` divides `K_{n,j}` in
`ℤ[z, z⁻¹]` with nonnegative quotient. -/
theorem opac005_fixed_bg_rank (n : ℕ) (j : ℤ) :
    ∃ H : LaurentPolynomial ℤ,
      fiveCyclotomic * H = crankPoly n j ∧ IsNonnegLaurent H := by
  refine ⟨hPoly n j, ?_, fun k ↦ by
    rw [coeff_hPoly]
    exact hCoeff_nonneg n j k⟩
  ext c
  rw [coeff_fiveCyclotomic_mul, crankPoly_coeff]
  have hsum : ∑ i ∈ Finset.range 5, (hPoly n j).coeff (c - i)
      = ∑ i ∈ Finset.range 5, hCoeff n j (c - i) :=
    Finset.sum_congr rfl (fun i _ ↦ coeff_hPoly n j (c - i))
  rw [hsum, five_sum_hCoeff]

theorem abs_partBgRank_le (n : ℕ) (p : Nat.Partition (5 * n + 4)) :
    |partBgRank p| ≤ 5 * n + 4 := by
  unfold partBgRank bgRank
  calc |∑ c ∈ (YoungDiagram.ofPartition p).cells,
          (-1 : ℤ) ^ (c.1 + c.2)|
      ≤ ∑ c ∈ (YoungDiagram.ofPartition p).cells,
          |(-1 : ℤ) ^ (c.1 + c.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ((YoungDiagram.ofPartition p).cells.card : ℤ) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ))
          (fun c _ ↦ by simp), Finset.sum_const, nsmul_one]
    _ = 5 * n + 4 := by
        rw [show (YoungDiagram.ofPartition p).cells.card
            = (YoungDiagram.ofPartition p).card from rfl,
          YoungDiagram.card_ofPartition]
        push_cast
        ring

/-- OPAC-005, unrestricted: `[5]_z` divides the total crank
polynomial with nonnegative quotient. -/
theorem opac005_unrestricted (n : ℕ) :
    ∃ H : LaurentPolynomial ℤ,
      fiveCyclotomic * H
        = ∑ p : Nat.Partition (5 * n + 4),
            LaurentPolynomial.T (partCrank p)
        ∧ IsNonnegLaurent H := by
  choose H hH using fun j ↦ opac005_fixed_bg_rank n j
  refine ⟨∑ j ∈ Finset.Icc (-(5 * n + 4 : ℤ)) (5 * n + 4), H j, ?_, ?_⟩
  · rw [Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.Icc (-(5 * n + 4 : ℤ)) (5 * n + 4),
          fiveCyclotomic * H j
        = ∑ j ∈ Finset.Icc (-(5 * n + 4 : ℤ)) (5 * n + 4), crankPoly n j :=
      Finset.sum_congr rfl (fun j _ ↦ (hH j).1)
    rw [hsum]
    unfold crankPoly
    apply Finset.sum_fiberwise_of_maps_to
    intro p _
    rw [Finset.mem_Icc]
    have h := abs_partBgRank_le n p
    have h' := abs_le.mp h
    constructor <;> push_cast at h' ⊢ <;> omega
  · intro k
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    apply Finset.sum_nonneg
    intro j _
    exact (hH j).2 k

end Opac005
