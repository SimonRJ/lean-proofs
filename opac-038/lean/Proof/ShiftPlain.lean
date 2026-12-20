import ShiftField
import ShiftPivot

/-!
# A direct comparison frame on the original dispersion contour

The top block is undeformed, so all four shift lists are zero. The
reference omits the later nodes only in the high-frequency product.
All actual later nodes remain in the split of the torus density.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Tilt Tilt.Sweep Outlier Clipped
variable {m d n M : ℕ} {H : ℝ} {t : List ℕ}

section
variable (S : Sampling d n M) (hn : Saddle.startBlock M ≤ m)
    (len : (Saddle.startBlock M::t).sum = m) (hr : m - Saddle.startBlock M ≤ M)
    (c : Cut (radius M H)) (U : T m)

include S hn len hr c U in
def pivotFrame : Frame M H (m-Saddle.startBlock M) :=
  let R := radius M H
  let V : T (Saddle.startBlock M) := U ∘ Fin.castLE hn
  let ρ := (Pivot.path M (Saddle.startBlock M::t) m).radius U
  { X := offsets R V
    I := retained R V
    s := 0
    t := 0
    a := 0
    b := 0
    A := laterNodes hn ρ U (pivot R V)
    B := 0
    hr := hr
    mv := by
      have z : ∀ i, |(0:Fin (Saddle.startBlock M) → ℝ) i| ≤ 2*π*R/1000000 := by
        intro i
        have p : 0 < R := c.pos
        rw [Pi.zero_apply,abs_zero]
        positivity
      exact ⟨z,z,z,z,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
    depthA := pivot_later S hn len U _
    depthB := by
      intro j
      rw [Pi.zero_apply,norm_zero]
      exact (exp_pos _).le
    geometry := by
      by_cases w : rad V ≤ R/16
      · exact .inl ⟨V,w,rfl,by rw [retained,if_pos w]⟩
      · right
        refine ⟨?_,?_,rfl,rfl⟩
        · rw [rad_offsets];exact lt_of_not_ge w
        · rw [retained,if_neg w] }

include S hn len hr c U in
theorem pivotFrame_split :
    let ρ := (Pivot.path M (Saddle.startBlock M::t) m).radius U
    let p := pivotFrame S hn len hr c U
    Split ρ U p.X p.s p.a p.A :=
  pivot_split hn M t U (radius M H)

include S hn len hr c U in
theorem pivotFrame_retained :
    (pivotFrame S hn len hr c U).I = retained (radius M H) (U ∘ Fin.castLE hn) := rfl

include S hn len hr c U in
theorem pivotFrame_reference (f : ℕ → ℕ) (x : ℕ) :
    let R := radius M H
    let V : T (Saddle.startBlock M) := U ∘ Fin.castLE hn
    (pivotFrame S hn len hr c U).reference d f x =
      Outlier.product d (standard M) f (Outlier.replace (offsets R V) (retained R V)) := by
  intro R V
  change topWeight d (standard M) f x (Outlier.replace (offsets R V) (retained R V))
    0 0 (0 : Fin (m-Saddle.startBlock M) → ℂ) = _
  simp only [topWeight,Pi.zero_apply,sum_const_zero,mul_zero,exp_zero,one_mul]
  unfold rawProduct Outlier.product
  apply prod_congr rfl
  intro k hk
  have p : k ≠ 0 := by have := (mem_Ico.mp hk).1;omega
  simp only [Pi.zero_apply,zero_pow p,sum_const_zero,add_zero,node,Complex.ofReal_zero,
    zero_add,waveSum]
  congr 3
  funext i
  rw [← Complex.exp_nat_mul]
  congr 1
  unfold omegaK
  push_cast
  ring
end

end OPAC038.Shift
