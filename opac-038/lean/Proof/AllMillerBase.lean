import QuantRateCount

/-!
Counts for Miller's statistic. The nonzero denominator consists of the
conjugacy classes where the complex character itself is nonzero.
-/
noncomputable section
namespace OPAC038.Miller
open Equiv SignCharacter Schur

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem class_finite (n : ℕ) : Finite (Classes n) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

def neg (ρ : Representation ℂ (Perm (Fin n)) V) : ℕ :=
  Nat.card {C : Classes n // (LinearMap.trace ℂ V (ρ (representative C))).re < 0}

def zeros (ρ : Representation ℂ (Perm (Fin n)) V) : ℕ :=
  Nat.card {C : Classes n // LinearMap.trace ℂ V (ρ (representative C)) = 0}

def nonzero (ρ : Representation ℂ (Perm (Fin n)) V) : ℕ :=
  Nat.card {C : Classes n // LinearMap.trace ℂ V (ρ (representative C)) ≠ 0}

def fraction (ρ : Representation ℂ (Perm (Fin n)) V) : ℝ :=
  (neg ρ : ℝ) / nonzero ρ

theorem split_counts (ρ : Representation ℂ (Perm (Fin n)) V) :
    zeros ρ + nonzero ρ = Nat.card (Classes n) := by
  classical
  letI := class_finite n
  have t := Nat.card_congr (Equiv.sumCompl
    (fun C : Classes n => LinearMap.trace ℂ V (ρ (representative C)) = 0))
  rw [Nat.card_sum] at t
  exact t

theorem denominator (ρ : Representation ℂ (Perm (Fin n)) V) :
    nonzero ρ = Singletons.p n - zeros ρ := by
  have h := split_counts ρ
  rw [class_total] at h
  omega

theorem nonzero_pos (ρ : Representation ℂ (Perm (Fin n)) V) (h : 0 < neg ρ) :
    0 < nonzero ρ := by
  letI := class_finite n
  obtain ⟨C,hc⟩ := (Nat.card_pos_iff.mp h).1.some
  refine Nat.card_pos_iff.mpr ⟨⟨⟨C,?_⟩⟩,inferInstance⟩
  intro he
  rw [he,Complex.zero_re] at hc
  exact lt_irrefl _ hc

theorem raw_le_fraction (ρ : Representation ℂ (Perm (Fin n)) V) :
    (neg ρ : ℝ) / Nat.card (Classes n) ≤ fraction ρ := by
  by_cases h : neg ρ = 0
  · simp [fraction,h]
  have he : nonzero ρ ≤ Nat.card (Classes n) := by
    have := split_counts ρ
    omega
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast nonzero_pos ρ (Nat.pos_of_ne_zero h)) (by exact_mod_cast he)

theorem sign_nonzero (n : ℕ) : nonzero (signRep n) = Nat.card (Classes n) := by
  let e : {C : Classes n // LinearMap.trace ℂ ℂ (signRep n (representative C)) ≠ 0} ≃ Classes n :=
    ⟨Subtype.val,fun C => ⟨C,by
      rw [sign_trace]
      exact_mod_cast Units.ne_zero (Perm.sign (representative C))⟩,fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr e

theorem sign_fraction (n : ℕ) :
    fraction (signRep n) =
      (Nat.card {C : Classes n // (Perm.sign (representative C) : ℤ) < 0} : ℝ) /
        Nat.card (Classes n) := by
  rw [fraction,neg,sign_trace_count,sign_nonzero,signCount_eq]

theorem sign_lt_half (hn : 3 ≤ n) : fraction (signRep n) < 1/2 := by
  letI := class_finite n
  have hp : 0 < (Nat.card (Classes n) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α:=Classes n))
  have ct : 2 * neg (signRep n) < Nat.card (Classes n) := by
    rw [neg,sign_trace_count,class_total]
    exact SignRow.sign_lt_half n hn
  rw [fraction,sign_nonzero,div_lt_iff₀ hp]
  have a : 2*(neg (signRep n):ℝ) < Nat.card (Classes n) := by exact_mod_cast ct
  linarith

#print axioms split_counts
#print axioms denominator
#print axioms raw_le_fraction
#print axioms sign_fraction
#print axioms sign_lt_half

end OPAC038.Miller
