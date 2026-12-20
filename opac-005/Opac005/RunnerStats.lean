module

public import Opac005.Diagram

@[expose] public section

/-!
# Runner decomposition statistics

Quotient beta sets/diagrams and the size, BG-rank and crank formulas for
the 5-runner and 2-runner decompositions.
-/

namespace Opac005

open Classical

/-- Quotient beta set on runner `r`: runner shifted to charge zero. -/
noncomputable def quotientBeta (B : Beta) {t : ℕ} (ht : 0 < t) (r : Fin t) : Beta :=
  (B.runner t r ht r.2).shift (-(B.runner t r ht r.2).charge)

theorem charge_quotientBeta (B : Beta) {t : ℕ} (ht : 0 < t) (r : Fin t) :
    (quotientBeta B ht r).charge = 0 := by
  unfold quotientBeta
  rw [Beta.charge_shift]
  omega

/-- Quotient partition on runner `r`. -/
noncomputable def quotientDiagram (B : Beta) {t : ℕ} (ht : 0 < t) (r : Fin t) :
    YoungDiagram :=
  diagramOfBeta (quotientBeta B ht r)

theorem betaOfDiagram_quotientDiagram (B : Beta) {t : ℕ} (ht : 0 < t) (r : Fin t) :
    betaOfDiagram (quotientDiagram B ht r) = quotientBeta B ht r :=
  betaOfDiagram_diagramOfBeta (charge_quotientBeta B ht r)

theorem runner_eq_shift_quotientBeta (B : Beta) {t : ℕ} (ht : 0 < t) (r : Fin t) :
    B.runner t r ht r.2 =
      (quotientBeta B ht r).shift (B.runner t r ht r.2).charge := by
  unfold quotientBeta
  rw [Beta.shift_shift]
  simp [Beta.shift_zero]

/-- Additive functionals decompose into quotient terms plus boundary terms. -/
theorem F_runner_decomp (φ : ℤ → ℤ) (B : Beta) {t : ℕ} (ht : 0 < t) :
    Beta.F φ B = ∑ r : Fin t,
      (Beta.F (fun k ↦ φ ((t : ℤ) * (k + (B.runner t r ht r.2).charge) + r))
          (quotientBeta B ht r)
        + Beta.boundary (fun k ↦ φ ((t : ℤ) * k + r))
            (B.runner t r ht r.2).charge) := by
  rw [Beta.F_runner φ B ht]
  apply Finset.sum_congr rfl
  intro r _
  conv_lhs => rw [runner_eq_shift_quotientBeta B ht r]
  rw [Beta.F_shift]

theorem Beta.F_mul_const (c : ℤ) (φ : ℤ → ℤ) (B : Beta) :
    Beta.F (fun b ↦ c * φ b) B = c * Beta.F φ B := by
  unfold Beta.F
  rw [mul_sub, ← Finset.mul_sum, ← Finset.mul_sum]

theorem Beta.F_neg (φ : ℤ → ℤ) (B : Beta) :
    Beta.F (fun b ↦ -φ b) B = -Beta.F φ B := by
  simp only [Beta.F, Finset.sum_neg_distrib]
  ring

theorem Beta.boundary_const (c s : ℤ) :
    Beta.boundary (fun _ ↦ c) s = c * s := by
  induction s using Int.induction_on with
  | zero => simp [Beta.boundary_zero]
  | succ n ih =>
      rw [Beta.boundary_succ, ih]
      ring
  | pred n ih =>
      have h := Beta.boundary_succ (fun _ ↦ c) (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih] at h
      push_cast
      linarith [h]

/-- Boundary term for size on a runner. -/
noncomputable def boundarySize (t : ℕ) (r : ℕ) (s : ℤ) : ℤ :=
  Beta.boundary (fun k ↦ phiSize ((t : ℤ) * k + r)) s

theorem two_mul_boundarySize (t r : ℕ) (s : ℤ) :
    2 * boundarySize t r s = (t : ℤ) * s * (s - 1) + 2 * (r + 1) * s := by
  unfold boundarySize
  induction s using Int.induction_on with
  | zero => simp [Beta.boundary_zero]
  | succ n ih =>
      rw [Beta.boundary_succ]
      have hterm : phiSize ((t : ℤ) * n + r) = (t : ℤ) * n + r + 1 := by
        simp [phiSize]
      rw [hterm]
      linarith [ih]
  | pred n ih =>
      have h := Beta.boundary_succ (fun k ↦ phiSize ((t : ℤ) * k + r))
        (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h
      have hterm : phiSize ((t : ℤ) * (-(n : ℤ) - 1) + r)
          = (t : ℤ) * (-(n : ℤ) - 1) + r + 1 := by
        simp [phiSize]
      rw [hterm] at h
      push_cast
      linarith [ih, h]

/-- Size decomposition over runners. -/
theorem F_phiSize_runner (B : Beta) {t : ℕ} (ht : 0 < t) :
    Beta.F phiSize B = (t : ℤ) * ∑ r : Fin t, ((quotientDiagram B ht r).card : ℤ)
      + ∑ r : Fin t, boundarySize t r (B.runner t r ht r.2).charge := by
  rw [F_runner_decomp phiSize B ht, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hF : Beta.F (fun k ↦ phiSize ((t : ℤ) *
        (k + (B.runner t r ht r.2).charge) + r)) (quotientBeta B ht r)
      = (t : ℤ) * ((quotientDiagram B ht r).card : ℤ) := by
    have hfun : (fun k ↦ phiSize ((t : ℤ) *
          (k + (B.runner t r ht r.2).charge) + r))
        = fun k ↦ (t : ℤ) * phiSize k
          + ((t : ℤ) * (B.runner t r ht r.2).charge + r + 1 - t) := by
      funext k
      simp [phiSize]
      ring
    rw [hfun, Beta.F_add, Beta.F_mul_const, Beta.F_const,
      charge_quotientBeta]
    simp [quotientDiagram, F_phiSize_eq_card (charge_quotientBeta B ht r)]
  rw [hF]
  rfl

theorem phiBg_eq_of_odd_iff {a b : ℤ} (h : Odd a ↔ Odd b) :
    phiBg a = phiBg b := by
  unfold phiBg
  by_cases ha : Odd a
  · simp [ha, h.mp ha]
  · have hb : ¬ Odd b := fun hb ↦ ha (h.mpr hb)
    simp [ha, hb]

theorem odd_five_mul_add (m r : ℤ) : Odd (5 * m + r) ↔ Odd (m + r) := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hm : Odd m
    · obtain ⟨l, hl⟩ := hm
      exact ⟨k - 4 * l - 2, by linarith [hk, hl]⟩
    · have : Even m := Int.not_odd_iff_even.mp hm
      obtain ⟨l, hl⟩ := this
      exact ⟨k - 4 * l, by linarith [hk, hl]⟩
  · rintro ⟨k, hk⟩
    by_cases hm : Odd m
    · obtain ⟨l, hl⟩ := hm
      exact ⟨k + 4 * l + 2, by linarith [hk, hl]⟩
    · have : Even m := Int.not_odd_iff_even.mp hm
      obtain ⟨l, hl⟩ := this
      exact ⟨k + 4 * l, by linarith [hk, hl]⟩

theorem phiBg_add_even {b c : ℤ} (hc : Even c) : phiBg (b + c) = phiBg b := by
  apply phiBg_eq_of_odd_iff
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := hc
    exact ⟨k - l, by omega⟩
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := hc
    exact ⟨k + l, by omega⟩

theorem phiBg_add_odd {b c : ℤ} (hc : Odd c) : phiBg (b + c) = -1 - phiBg b := by
  by_cases hb : Odd b
  · have h' : ¬ Odd (b + c) := by
      rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := hb
      obtain ⟨m, hm⟩ := hc
      omega
    simp [phiBg, hb, h']
  · have h' : Odd (b + c) := by
      have : Even b := Int.not_odd_iff_even.mp hb
      obtain ⟨l, hl⟩ := this
      obtain ⟨m, hm⟩ := hc
      exact ⟨l + m, by omega⟩
    simp [phiBg, hb, h']

/-- Sign `ε_r = (-1)^(s_r+r)` as an integer. -/
def epsOf (s : ℤ) (r : ℕ) : ℤ := if Even (s + r) then 1 else -1

theorem F_phiBg_add_const {B : Beta} (hcharge : B.charge = 0) (c : ℤ) :
    Beta.F (fun b ↦ phiBg (b + c)) B
      = (if Even c then 1 else -1) * Beta.F phiBg B := by
  by_cases hc : Even c
  · have hfun : (fun b ↦ phiBg (b + c)) = phiBg := by
      funext b
      exact phiBg_add_even hc
    rw [hfun]
    simp [hc]
  · have hcodd : Odd c := Int.not_even_iff_odd.mp hc
    have hfun : (fun b ↦ phiBg (b + c)) = fun b ↦ -1 - phiBg b := by
      funext b
      exact phiBg_add_odd hcodd
    rw [hfun]
    have : Beta.F (fun b ↦ (-1 : ℤ) - phiBg b) B
        = Beta.F (fun _ ↦ (-1 : ℤ)) B - Beta.F phiBg B := by
      exact Beta.F_sub _ _ _
    rw [this, Beta.F_const, hcharge]
    simp [hc]

/-- Boundary constant in the 5-runner BG decomposition. -/
noncomputable def bgConst (s : Fin 5 → ℤ) : ℤ :=
  ∑ r : Fin 5, Beta.boundary (fun k ↦ phiBg (5 * k + r)) (s r)

/-- Number of negative signs `ε_r`. -/
def negCount (s : Fin 5 → ℤ) : ℕ :=
  (Finset.univ.filter (fun r : Fin 5 ↦ epsOf (s r) r = -1)).card

theorem F_phiBg_five_runner (B : Beta) :
    Beta.F phiBg B = bgConst (fun r : Fin 5 ↦ (B.runner 5 r (by norm_num) r.2).charge)
      + ∑ r : Fin 5, epsOf (B.runner 5 r (by norm_num) r.2).charge r
          * bgRank (quotientDiagram B (by norm_num : 0 < 5) r) := by
  rw [F_runner_decomp phiBg B (by norm_num : 0 < 5)]
  unfold bgConst
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hfun : (fun k ↦ phiBg (((5 : ℕ) : ℤ) *
        (k + (B.runner 5 r (by norm_num) r.2).charge) + r))
      = fun k ↦ phiBg (k + ((B.runner 5 r (by norm_num) r.2).charge + r)) := by
    funext k
    apply phiBg_eq_of_odd_iff
    have h := odd_five_mul_add
      (k + (B.runner 5 r (by norm_num) r.2).charge) (r : ℤ)
    convert h using 2 <;> push_cast <;> ring
  rw [hfun, F_phiBg_add_const (charge_quotientBeta B _ r)]
  unfold epsOf quotientDiagram
  rw [F_phiBg_eq_bgRank (charge_quotientBeta B _ r)]

theorem two_mul_boundary_phiBg (r : ℕ) (s : ℤ) :
    2 * Beta.boundary (fun k ↦ phiBg (5 * k + r)) s
      = -s + (if Odd s then 1 + 2 * phiBg r else 0) := by
  have hfun : (fun k ↦ phiBg (5 * k + r)) = fun k ↦ phiBg (k + r) := by
    funext k
    exact phiBg_eq_of_odd_iff (odd_five_mul_add k r)
  rw [hfun]
  induction s using Int.induction_on with
  | zero => simp [Beta.boundary_zero]
  | succ n ih =>
      rw [Beta.boundary_succ]
      by_cases hn : Odd n
      · have hnZ : Odd (n : ℤ) := by exact_mod_cast hn
        have hn' : ¬ Odd ((n : ℤ) + 1) := by
          rintro ⟨k, hk⟩
          obtain ⟨l, hl⟩ := hnZ
          omega
        have hterm : phiBg ((n : ℤ) + r) = -1 - phiBg r := by
          rw [show (n : ℤ) + (r : ℤ) = (r : ℤ) + n by ring]
          exact phiBg_add_odd hnZ
        simp only [hnZ, if_true] at ih
        simp [hnZ, hn', hterm]
        push_cast
        linarith [ih]
      · have hnE : Even n := Nat.not_odd_iff_even.mp hn
        have hnZ : Even (n : ℤ) := by exact_mod_cast hnE
        have hnoddZ : ¬ Odd (n : ℤ) := Int.not_odd_iff_even.mpr hnZ
        have hn' : Odd ((n : ℤ) + 1) := by
          obtain ⟨k, hk⟩ := hnZ
          exact ⟨k, by omega⟩
        have hterm : phiBg ((n : ℤ) + r) = phiBg r := by
          rw [show (n : ℤ) + (r : ℤ) = (r : ℤ) + n by ring]
          exact phiBg_add_even hnZ
        simp only [hnoddZ, if_false] at ih
        simp [hnoddZ, hn', hterm]
        push_cast
        linarith [ih]
  | pred n ih =>
      have h := Beta.boundary_succ (fun k ↦ phiBg (k + r)) (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h
      by_cases hn : Odd n
      · have hnZ : Odd (-(n : ℤ)) := by
          have h1 : Odd (n : ℤ) := by exact_mod_cast hn
          obtain ⟨k, hk⟩ := h1
          exact ⟨-k - 1, by omega⟩
        have hn' : ¬ Odd (-(n : ℤ) - 1) := by
          rintro ⟨k, hk⟩
          obtain ⟨l, hl⟩ := hnZ
          omega
        have hterm : phiBg (-(n : ℤ) - 1 + r) = phiBg r := by
          have heven : Even (-(n : ℤ) - 1) := Int.not_odd_iff_even.mp hn'
          rw [show -(n : ℤ) - 1 + (r : ℤ) = (r : ℤ) + (-(n : ℤ) - 1) by ring]
          exact phiBg_add_even heven
        rw [hterm] at h
        simp only [hnZ, if_true] at ih
        simp [hnZ, hn']
        push_cast
        linarith [ih, h]
      · have hnE : Even n := Nat.not_odd_iff_even.mp hn
        have hnZ : Even (-(n : ℤ)) := by
          have h1 : Even (n : ℤ) := by exact_mod_cast hnE
          obtain ⟨k, hk⟩ := h1
          exact ⟨-k, by omega⟩
        have hnoddZ : ¬ Odd (-(n : ℤ)) := Int.not_odd_iff_even.mpr hnZ
        have hn' : Odd (-(n : ℤ) - 1) := by
          obtain ⟨k, hk⟩ := hnZ
          exact ⟨k - 1, by omega⟩
        have hterm : phiBg (-(n : ℤ) - 1 + r) = -1 - phiBg r := by
          rw [show -(n : ℤ) - 1 + (r : ℤ) = (r : ℤ) + (-(n : ℤ) - 1) by ring]
          exact phiBg_add_odd hn'
        rw [hterm] at h
        simp only [hnoddZ, if_false] at ih
        simp [hnoddZ, hn']
        push_cast
        linarith [ih, h]

theorem two_mul_bgConst {s : Fin 5 → ℤ} (hs : ∑ r : Fin 5, s r = 0) :
    2 * bgConst s = (negCount s : ℤ) - 2 := by
  unfold bgConst negCount
  rw [Finset.mul_sum]
  have hterm : ∀ r : Fin 5,
      2 * Beta.boundary (fun k ↦ phiBg (5 * k + r)) (s r)
        = -s r + ((if epsOf (s r) r = -1 then (1 : ℤ) else 0)
            - (if Odd (r : ℕ) then 1 else 0)) := by
    intro r
    rw [two_mul_boundary_phiBg]
    by_cases hsodd : Odd (s r) <;> by_cases hrodd : Odd (r : ℕ)
    · -- s odd, r odd: s+r even, eps=1, phiBg r=-1
      have heven : Even (s r + (r : ℤ)) := by
        obtain ⟨k, hk⟩ := hsodd
        obtain ⟨l, hl⟩ := hrodd
        exact ⟨k + l + 1, by omega⟩
      simp [epsOf, phiBg, hsodd, hrodd, heven]
    · -- s odd, r even: s+r odd, eps=-1, phiBg r=0
      have hneven : ¬ Even (s r + (r : ℤ)) := by
        rintro ⟨k, hk⟩
        obtain ⟨l, hl⟩ := hsodd
        have hrE : Even (r : ℕ) := Nat.not_odd_iff_even.mp hrodd
        obtain ⟨m, hm⟩ := hrE
        omega
      have hphi : phiBg (r : ℤ) = 0 := by
        unfold phiBg
        simp [show ¬ Odd (r : ℤ) by exact_mod_cast hrodd]
      simp [epsOf, hsodd, hrodd, hneven, hphi]
    · -- s even, r odd: s+r odd, eps=-1
      have hneven : ¬ Even (s r + (r : ℤ)) := by
        rintro ⟨k, hk⟩
        have hsE : Even (s r) := Int.not_odd_iff_even.mp hsodd
        obtain ⟨l, hl⟩ := hsE
        obtain ⟨m, hm⟩ := hrodd
        omega
      simp [epsOf, hsodd, hrodd, hneven]
    · -- s even, r even: s+r even, eps=1
      have heven : Even (s r + (r : ℤ)) := by
        have hsE : Even (s r) := Int.not_odd_iff_even.mp hsodd
        obtain ⟨l, hl⟩ := hsE
        have hrE : Even (r : ℕ) := Nat.not_odd_iff_even.mp hrodd
        obtain ⟨m, hm⟩ := hrE
        exact ⟨l + m, by omega⟩
      simp [epsOf, hsodd, hrodd, heven]
  rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hneg : ∑ r : Fin 5, (if epsOf (s r) r = -1 then (1 : ℤ) else 0)
      = ((Finset.univ.filter (fun r : Fin 5 ↦ epsOf (s r) r = -1)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  have hodd : ∑ r : Fin 5, (if Odd (r : ℕ) then (1 : ℤ) else 0) = 2 := by
    decide
  rw [hneg, hodd]
  have : ∑ r : Fin 5, -s r = 0 := by
    rw [Finset.sum_neg_distrib, hs]
    simp
  omega

theorem F_phiCrank_five_runner (B : Beta) :
    Beta.F phiCrank B
      = (B.runner 5 1 (by norm_num) (by norm_num)).charge
        + (B.runner 5 2 (by norm_num) (by norm_num)).charge
        - 2 * (B.runner 5 4 (by norm_num) (by norm_num)).charge := by
  rw [F_runner_decomp phiCrank B (by norm_num : 0 < 5)]
  rw [Fin.sum_univ_five]
  have hterm : ∀ r : Fin 5,
      Beta.F (fun k ↦ phiCrank (((5 : ℕ) : ℤ) *
          (k + (B.runner 5 r (by norm_num) r.2).charge) + r))
          (quotientBeta B (by norm_num : 0 < 5) r)
        + Beta.boundary (fun k ↦ phiCrank (((5 : ℕ) : ℤ) * k + r))
            (B.runner 5 r (by norm_num) r.2).charge
      = phiCrank r * (B.runner 5 r (by norm_num) r.2).charge := by
    intro r
    have hfun1 : (fun k ↦ phiCrank (((5 : ℕ) : ℤ) *
          (k + (B.runner 5 r (by norm_num) r.2).charge) + r))
        = fun _ ↦ phiCrank r := by
      funext k
      unfold phiCrank
      have hmod : (((5 : ℕ) : ℤ) * (k + (B.runner 5 r (by norm_num) r.2).charge) + r) % 5
          = (r : ℤ) % 5 := by
        omega
      rw [hmod]
    have hfun2 : (fun k ↦ phiCrank (((5 : ℕ) : ℤ) * k + r)) = fun _ ↦ phiCrank r := by
      funext k
      unfold phiCrank
      have hmod : (((5 : ℕ) : ℤ) * k + r) % 5 = (r : ℤ) % 5 := by
        omega
      rw [hmod]
    rw [hfun1, hfun2, Beta.F_const, charge_quotientBeta, Beta.boundary_const]
    simp
  rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
  norm_num [phiCrank]
  rfl

theorem fiveCoreCrank_eq_runner_charges {B : Beta} (hcharge : B.charge = 0) :
    fiveCoreCrank (diagramOfBeta B)
      = 1 + (B.runner 5 1 (by norm_num) (by norm_num)).charge
        + (B.runner 5 2 (by norm_num) (by norm_num)).charge
        - 2 * (B.runner 5 4 (by norm_num) (by norm_num)).charge := by
  have h := F_phiCrank_eq hcharge
  rw [F_phiCrank_five_runner] at h
  linarith [h]

theorem runner_two_charges {B : Beta} (hcharge : B.charge = 0) :
    (B.runner 2 1 (by norm_num) (by norm_num)).charge
      = -(B.runner 2 0 (by norm_num) (by norm_num)).charge := by
  have h := Beta.charge_runner_sum B (by norm_num : 0 < 2)
  rw [hcharge, Fin.sum_univ_two] at h
  have h' : (B.runner 2 0 (by norm_num) (by norm_num)).charge
      + (B.runner 2 1 (by norm_num) (by norm_num)).charge = 0 := h.symm
  omega

theorem F_phiBg_two_runner {B : Beta} (hcharge : B.charge = 0) :
    Beta.F phiBg B = (B.runner 2 0 (by norm_num) (by norm_num)).charge := by
  rw [F_runner_decomp phiBg B (by norm_num : 0 < 2), Fin.sum_univ_two]
  have hterm : ∀ r : Fin 2,
      Beta.F (fun k ↦ phiBg (((2 : ℕ) : ℤ) *
          (k + (B.runner 2 r (by norm_num) r.2).charge) + r))
          (quotientBeta B (by norm_num : 0 < 2) r)
        + Beta.boundary (fun k ↦ phiBg (((2 : ℕ) : ℤ) * k + r))
            (B.runner 2 r (by norm_num) r.2).charge
      = phiBg r * (B.runner 2 r (by norm_num) r.2).charge := by
    intro r
    have hfun1 : (fun k ↦ phiBg (((2 : ℕ) : ℤ) *
          (k + (B.runner 2 r (by norm_num) r.2).charge) + r))
        = fun _ ↦ phiBg r := by
      funext k
      apply phiBg_eq_of_odd_iff
      constructor
      · rintro ⟨l, hl⟩
        refine ⟨l - (k + (B.runner 2 r (by norm_num) r.2).charge), by omega⟩
      · rintro ⟨l, hl⟩
        exact ⟨l + (k + (B.runner 2 r (by norm_num) r.2).charge), by omega⟩
    have hfun2 : (fun k ↦ phiBg (((2 : ℕ) : ℤ) * k + r)) = fun _ ↦ phiBg r := by
      funext k
      apply phiBg_eq_of_odd_iff
      constructor
      · rintro ⟨l, hl⟩
        exact ⟨l - k, by omega⟩
      · rintro ⟨l, hl⟩
        exact ⟨l + k, by omega⟩
    rw [hfun1, hfun2, Beta.F_const, charge_quotientBeta, Beta.boundary_const]
    simp
  rw [hterm 0, hterm 1]
  have hcharge1 : (B.runner 2 ((1 : Fin 2) : ℕ) (by norm_num) (by norm_num)).charge
      = -(B.runner 2 0 (by norm_num) (by norm_num)).charge :=
    runner_two_charges hcharge
  rw [hcharge1]
  norm_num [phiBg]

theorem F_phiSize_two_runner {B : Beta} (hcharge : B.charge = 0) :
    Beta.F phiSize B
      = 2 * (((quotientDiagram B (by norm_num : 0 < 2) 0).card : ℤ)
          + ((quotientDiagram B (by norm_num : 0 < 2) 1).card : ℤ))
        + (2 * (B.runner 2 0 (by norm_num) (by norm_num)).charge ^ 2
          - (B.runner 2 0 (by norm_num) (by norm_num)).charge) := by
  rw [F_phiSize_runner B (by norm_num : 0 < 2), Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 := two_mul_boundarySize 2 0
    (B.runner 2 0 (by norm_num) (by norm_num)).charge
  have h2 := two_mul_boundarySize 2 1
    (B.runner 2 1 (by norm_num) (by norm_num)).charge
  rw [runner_two_charges hcharge] at h2
  have hbound : boundarySize 2 ((0 : Fin 2) : ℕ)
        (B.runner 2 ((0 : Fin 2) : ℕ) (by norm_num) (by norm_num)).charge
      + boundarySize 2 ((1 : Fin 2) : ℕ)
        (B.runner 2 ((1 : Fin 2) : ℕ) (by norm_num) (by norm_num)).charge
      = 2 * (B.runner 2 0 (by norm_num) (by norm_num)).charge ^ 2
        - (B.runner 2 0 (by norm_num) (by norm_num)).charge := by
    have hcharge1 : (B.runner 2 ((1 : Fin 2) : ℕ) (by norm_num) (by norm_num)).charge
        = -(B.runner 2 0 (by norm_num) (by norm_num)).charge :=
      runner_two_charges hcharge
    rw [hcharge1]
    simp only [Fin.val_zero, Fin.val_one]
    push_cast at h1 h2 ⊢
    linarith [h1, h2]
  rw [hbound]
  ring

/-- Charge-zero beta sets are runner charges plus quotient partitions. -/
noncomputable def betaEquivRunnerTuple {t : ℕ} (ht : 0 < t) :
    {B : Beta // B.charge = 0} ≃
      {s : Fin t → ℤ // ∑ r, s r = 0} × (Fin t → YoungDiagram) where
  toFun B :=
    (⟨fun r ↦ (B.1.runner t r ht r.2).charge, by
      have h := Beta.charge_runner_sum B.1 ht
      rw [B.2] at h
      exact h.symm⟩,
     fun r ↦ quotientDiagram B.1 ht r)
  invFun p :=
    ⟨Beta.assemble t ht (fun r ↦ (betaOfDiagram (p.2 r)).shift (p.1.1 r)), by
      rw [Beta.charge_assemble]
      have h : ∀ r : Fin t,
          ((betaOfDiagram (p.2 r)).shift (p.1.1 r)).charge = p.1.1 r := by
        intro r
        rw [Beta.charge_shift, charge_betaOfDiagram]
        simp
      rw [Finset.sum_congr rfl (fun r _ ↦ h r)]
      exact p.1.2⟩
  left_inv B := by
    apply Subtype.ext
    have h : (fun r : Fin t ↦ (betaOfDiagram (quotientDiagram B.1 ht r)).shift
          (B.1.runner t r ht r.2).charge)
        = fun r : Fin t ↦ B.1.runner t r ht r.2 := by
      funext r
      rw [betaOfDiagram_quotientDiagram]
      exact (runner_eq_shift_quotientBeta B.1 ht r).symm
    show Beta.assemble t ht (fun r : Fin t ↦
        (betaOfDiagram (quotientDiagram B.1 ht r)).shift
          (B.1.runner t r ht r.2).charge) = B.1
    rw [h]
    exact Beta.assemble_runner B.1 ht
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext r
      show ((Beta.assemble t ht
            (fun r ↦ (betaOfDiagram (p.2 r)).shift (p.1.1 r))).runner
          t r ht r.2).charge = p.1.1 r
      have hrunner : (Beta.assemble t ht
            (fun r ↦ (betaOfDiagram (p.2 r)).shift (p.1.1 r))).runner t r ht r.2
          = (betaOfDiagram (p.2 r)).shift (p.1.1 r) :=
        Beta.runner_assemble ht _ r
      rw [hrunner, Beta.charge_shift, charge_betaOfDiagram]
      simp
    · funext r
      show quotientDiagram (Beta.assemble t ht
            (fun r ↦ (betaOfDiagram (p.2 r)).shift (p.1.1 r))) ht r = p.2 r
      unfold quotientDiagram quotientBeta
      have hrunner : (Beta.assemble t ht
            (fun r ↦ (betaOfDiagram (p.2 r)).shift (p.1.1 r))).runner t r ht r.2
          = (betaOfDiagram (p.2 r)).shift (p.1.1 r) :=
        Beta.runner_assemble ht _ r
      have hcharge : ((betaOfDiagram (p.2 r)).shift (p.1.1 r)).charge = p.1.1 r := by
        rw [Beta.charge_shift, charge_betaOfDiagram]
        simp
      rw [hrunner, hcharge, Beta.shift_shift]
      simp [Beta.shift_zero, diagramOfBeta_betaOfDiagram]

end Opac005
