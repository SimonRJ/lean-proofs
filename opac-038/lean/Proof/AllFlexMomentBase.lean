import AllIntegralVariableBase
import SelectedMoments

/-! The cutoff and geometric error at a variable integer saddle scale. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.Flex
open Singletons

theorem scale_big (σ : ScaleData) {d : ℕ} (h : 64 ≤ d) :
    16*PartitionTail.threshold ≤ σ.scale d ∧ d < σ.scale d :=
  ⟨(Tilt.scale_big h).1.trans (σ.low d),(Tilt.scale_big h).2.trans_le (σ.low d)⟩

namespace Moments

def cutoff (σ : ScaleData) (d : ℕ) := σ.scale d * (82+48*d)
def error (σ : ScaleData) (d : ℕ) := (σ.scale d:ℝ)*√(cutoff σ d:ℝ)*factor d

theorem range_cut (σ : ScaleData) {d : ℕ} (h : 64 ≤ d) :
    0 < cutoff σ d ∧ cutoff σ d ≤ width σ d := by
  have u := (scale_big σ h).2
  have t : 2^d ≤ σ.scale d := (Nat.pow_le_pow_right (by decide)
    (by omega : d ≤ 8*d)).trans (σ.low d)
  have v := adequate d h
  have c : 82+48*d ≤ 8*σ.scale d := by omega
  have z := Nat.mul_le_mul_left (σ.scale d) c
  have p := σ.pos d
  unfold cutoff width
  exact ⟨by positivity,by rw [pow_two,mul_left_comm 8];exact z⟩

theorem outside (σ : ScaleData) {d : ℕ} {f : ℕ → ℕ} (g : Estimates σ d f) (k : ℕ)
    (h : cutoff σ d < k) : f k = 0 := by
  apply g.absent
  have e : (cutoff σ d:ℝ) = σ.scale d * (1+factor d) := by
    unfold cutoff factor
    push_cast
    ring
  rw [← e]
  exact_mod_cast h

#print axioms scale_big
#print axioms range_cut
#print axioms outside
end Moments
end OPAC038.Tilt.Flex
