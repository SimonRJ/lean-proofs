import ShiftFrame
import ShiftTrace

/-!
# Exact residual on the shifted torus

At a collision of two distinct top labels the forward discriminant
vanishes in one of the two orientations. The factorisation therefore
holds even where the product extracted from the density is zero.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Tilt.Sweep WindowLaw Reflection
variable {N M n d r m : ℕ} {H : ℝ} {f : ℕ → ℕ} {row : List ℕ}
    {ρ : Torus.Radii} {U : Torus.T m} {X s a : Fin N → ℝ} {Z : Fin r → ℂ}

/-- Either order of a collision kills a factor among the positive roots. -/
theorem collision {i j : Fin m} (ne : i ≠ j)
    (same : Torus.wave ρ i 1 U = Torus.wave ρ j 1 U) :
    Torus.discriminant ρ (roots m) U = 0 := by
  have ordered (b c : Fin m) (lt : b < c)
      (eq : Torus.wave ρ b 1 U = Torus.wave ρ c 1 U) :
      Torus.discriminant ρ (roots m) U = 0 := by
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨(b.val,c.val),(roots_spec _ _ _).mpr ⟨lt,c.isLt⟩,?_⟩
    change 1 - Torus.wave ρ b (-1) U * Torus.wave ρ c 1 U = 0
    rw [← eq,← Torus.wave_add,neg_add_cancel]
    simp [Torus.wave,b.isLt]
  rcases lt_or_gt_of_ne ne with h|h
  · exact ordered i j h same
  · exact ordered j i h same.symm

theorem Split.vanish (h : Split ρ U X s a Z) (mp : 0 < M) {I : Finset (Fin N)}
    (z : touched M X s a I = 0) :
    Torus.discriminant ρ (roots m) U = 0 := by
  obtain ⟨e,c,_,top,_⟩ := h.present
  unfold touched at z
  obtain ⟨i,_,zi⟩ := Finset.prod_eq_zero_iff.mp z
  obtain ⟨j,_,zij⟩ := Finset.prod_eq_zero_iff.mp zi
  split at zij
  · next hit =>
      have pr : 0 < Outlier.radius M 1 := by unfold Outlier.radius Saddle.startBlock;positivity
      have zero := (div_eq_zero_iff.mp zij).resolve_right pr.ne'
      have nz : node X s a j ≠ 0 := Complex.exp_ne_zero _
      have same := (div_eq_one_iff_eq nz).mp (sub_eq_zero.mp (norm_eq_zero.mp zero)).symm
      have ne : e (.inl i) ≠ e (.inl j) := by
        intro he
        exact hit.1 (Sum.inl.inj (e.injective he))
      apply collision ne
      rw [top,top,same]
  · exact False.elim (one_ne_zero zij)

/-- The low-frequency density still includes all the other factors.
    Division by zero in this definition gives zero. -/
def residual (p : Frame M H r) (f : ℕ → ℕ) (x : ℕ) (row ks : List ℕ)
    (D : Torus.Chart.Param (rank row)) (U : Torus.T (rank row)) : ℝ :=
  ‖Torus.Chart.density (standard M) f row ks D U‖ /
    (touched M p.X p.s p.a p.I * exp (-(x:ℝ) * ∑ i, p.s i))

theorem residual_nonneg (p : Frame M H r) (f : ℕ → ℕ) (x : ℕ) (row ks : List ℕ)
    (D : Torus.Chart.Param (rank row)) (U : Torus.T (rank row)) :
    0 ≤ residual p f x row ks D U :=
  div_nonneg (norm_nonneg _) (mul_nonneg (touched_nonneg _ _ _ _ _) (exp_pos _).le)

theorem Frame.density {D : Torus.Chart.Param (rank row)} {U : Torus.T (rank row)}
    (p : Frame M H r) (h : Split (D.radius U) U p.X p.s p.a p.A)
    (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f) (x : ℕ) (ks : List ℕ) :
    ‖Torus.Chart.density n f row ks D U‖ = residual p f x row ks D U * p.actual d f x := by
  by_cases z : touched M p.X p.s p.a p.I = 0
  · have mp : 0 < M := by have := big_M S;omega
    have zero := h.vanish mp z
    simp [Frame.actual,z,Torus.Chart.density,Torus.weight,Torus.polynomial,zero]
  · rw [h.density S hf g ks,residual,Frame.actual,topWeight,
      ← mul_assoc (touched M p.X p.s p.a p.I),← mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero z (exp_pos _).ne')]

end OPAC038.Shift

