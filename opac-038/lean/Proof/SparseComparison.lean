import SliceFitted

/-!
Comparison of two low-frequency products after an arbitrary replacement.
The radial part is charged only to the changed labels.  The complementary
pair sum retains the signed differences and has no unchanged pairs.
-/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Pairs
open Sweep Torus Damping Chord
variable {r : ℕ} (ρ σ : Radii) (x y : T r) (f : ℕ → ℕ) (K : ℕ)

theorem reference_exact (hr : 0 < r) :
    base σ y f (power σ y) K = ∑ e, total σ y f (power σ y) K e := by
  have h (k : ℕ) : radialCost σ y f (power σ y) k =
      ∑ e, entry σ y f (power σ y) k e := by
    apply sub_eq_zero.mp
    rw [sum_entry σ y f _ hr]
    simp
  unfold base
  simp_rw [h]
  rw [sum_comm]
  rfl

/-- The exact change in the radial part attributable to label i.
It contains the sum, not the difference, of the two full radial traces. -/
def radialLabel (i : Fin r) :=
  ∑ t ∈ range K, (cycles f (t+1):ℝ) *
    ((‖node ρ x i‖^(t+1) - ‖node σ y i‖^(t+1)) *
     (Damping.radial ρ x (t+1) + Damping.radial σ y (t+1))) /
      ‖power σ y (t+1)‖^2

theorem radial_exact (J : Finset (Fin r))
    (kept : ∀ i ∉ J, node ρ x i = node σ y i) :
    base ρ x f (power σ y) K - base σ y f (power σ y) K =
    ∑ i ∈ J, radialLabel ρ σ x y f K i := by
  have erase : ∑ i ∈ J, radialLabel ρ σ x y f K i =
      ∑ i, radialLabel ρ σ x y f K i := by
    apply sum_subset (subset_univ J)
    intro i _ hi
    simp [radialLabel,kept i hi]
  rw [erase,base,base,← sum_sub_distrib]
  unfold radialLabel
  rw [sum_comm (s := (univ : Finset (Fin r)))]
  apply sum_congr rfl
  intro t _
  rw [← sum_div, ← mul_sum, ← sum_mul, sum_sub_distrib]
  unfold radialCost Damping.radial
  ring

def incident (J : Finset (Fin r)) (P : Finset (Edge r)) :=
  ((both P)ᶜ).filter (fun e => e.1 ∈ J ∨ e.2 ∈ J)

theorem total_same (e : Edge r)
    (hi : node ρ x e.1 = node σ y e.1) (hj : node ρ x e.2 = node σ y e.2) :
    total ρ x f (power σ y) K e = total σ y f (power σ y) K e := by
  have eq : angle ρ x e = angle σ y e := by
    apply Subtype.ext
    simp only [angle,phase,directions,hi,hj]
  simp only [total,product,eq,hi,hj]

/-- The exact exponent left after paying the selected Weyl factors. -/
def remainder (J : Finset (Fin r)) (P : Finset (Edge r)) :=
    (∑ i ∈ J, radialLabel ρ σ x y f K i) +
      2 * (∑ e ∈ P, total σ y f (power σ y) K e) +
      ∑ e ∈ incident J P, (total σ y f (power σ y) K e -
        total ρ x f (power σ y) K e)

theorem remainder_exact (hr : 0 < r) (J : Finset (Fin r))
    (kept : ∀ i ∉ J, node ρ x i = node σ y i)
    (P : Finset (Edge r)) (orient : Disjoint P (P.image Prod.swap)) :
    base ρ x f (power σ y) K -
      (∑ e ∈ (both P)ᶜ, total ρ x f (power σ y) K e) =
    remainder ρ σ x y f K J P := by
  let g (e : Edge r) := total σ y f (power σ y) K e - total ρ x f (power σ y) K e
  have disappear : ∑ e ∈ incident J P, g e = ∑ e ∈ (both P)ᶜ, g e := by
    apply sum_subset (filter_subset _ _)
    intro e he hn
    simp only [incident,mem_filter,he,true_and,not_or] at hn
    exact sub_eq_zero.mpr (total_same ρ σ x y f K e (kept _ hn.1) (kept _ hn.2)).symm
  unfold g at disappear
  rw [remainder,disappear,sum_sub_distrib,← radial_exact ρ σ x y f K J kept,
    reference_exact σ y f K hr,split σ y f _ K P orient]
  ring

/-- A signed, sparse comparison for the real fitted multiplicities on
    the joint samples. No bound for the remaining exponent is assumed. -/
theorem sparse (b : Shift.Sample) (reg : Regular (index b.u) b.M f)
    (hr : 0 < r) (rk : 200*r^2 ≤ 129*b.M)
    (J : Finset (Fin r)) (kept : ∀ i ∉ J, node ρ x i = node σ y i)
    (bound : cap σ y (standard b.M))
    (core : ∀ k, 1 ≤ k → k ≤ standard b.M → cluster σ y k)
    (P : Finset (Edge r)) (orient : Disjoint P (P.image Prod.swap))
    (a R : Edge r → ℝ) (ch : ∀ e ∈ P, Geometry b.M ρ x σ y e (a e) (R e)) :
    low ρ x f (power σ y) (standard b.M) * (∏ e ∈ P, factor ρ x e)^2 ≤
      exp (remainder ρ σ x y f (standard b.M) J P -
        2 * ∑ e ∈ P, surplus (angle ρ x e) ((b.M:ℝ)^(a e)) b.M (R e)) := by
  rw [← remainder_exact ρ σ x y f _ hr J kept P orient]
  exact reg.product r hr rk ρ σ x y bound core P orient a R ch

end OPAC038.Tilt.Pairs
