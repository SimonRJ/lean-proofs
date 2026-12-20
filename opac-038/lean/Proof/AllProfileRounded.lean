import AllSharp
import AllObstructionWindow
import AngularSurplus
import AllAngleSize

/-! Transfer between the exact scale and the nearest-square cutoff.
The precision index 5000 leaves a 1% loss in the logarithmic floor. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.Tilt.ExactDegree.Rounded
open Sweep Obstruction
variable {n M : ℕ}

theorem rounded_event {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) :
    ∀ᶠ n : ℕ in atTop, ∀ M, Nearest n M → P (M^2) := by
  obtain ⟨b,u⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2*b)] with n e
  intro M g
  apply u
  have q : M ≤ M*M := Nat.le_mul_self _
  rw [sq]
  have := g.2
  omega

theorem square_root (M : ℕ) : √((M^2:ℕ):ℝ) = (M:ℝ) := by
  rw [Nat.cast_pow,sqrt_sq (by positivity)]

theorem square_cut (M : ℕ) : lowEnd (M^2) = standard M := by
  rw [lowEnd,square_root,standard]

structure Facts (n M : ℕ) : Prop where
  one : 1 ≤ (M:ℝ)
  large : 2000 ≤ (M:ℝ)^((1:ℝ)/3)
  root : (√(n:ℝ))^((1:ℝ)/3) ≤ 2*(M:ℝ)^((1:ℝ)/3)
  cal : 69*(M:ℝ) ≤ 100*(lengthScale n:ℝ)
  order : 5000 * standard M ≤ lengthScale n
  cut : standard M ≤ n
  reach : 8*(M:ℝ)^((2:ℝ)/3) ≤ (standard M:ℝ)
  growth : log (n:ℝ) ≤ 2*log ((M^2:ℕ):ℝ)

theorem facts : ∀ᶠ n : ℕ in atTop, ∀ M, Nearest n M → Facts n M := by
  have u := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp Limit.grow_sqrt
  filter_upwards [rounded_event (low_orders 40000),
    rounded_event (u.eventually (eventually_ge_atTop 2000)),length_room,
    Limit.grow_sqrt.eventually (eventually_ge_atTop 1000),eventually_gt_atTop (0:ℕ)]
    with n o b h s hn
  intro M g
  obtain ⟨x,y⟩ := nearest_bounds g
  change 1000 ≤ √(n:ℝ) at s
  have one : 1 ≤ (M:ℝ) := by linarith only [x,s]
  have m : 2 ≤ M := by exact_mod_cast (by linarith only [x,s] : (2:ℝ) ≤ M)
  have hα : Limit.alpha ≤ 36/25 := Saddle.alpha_bounds.2
  have cal : 69*(M:ℝ) ≤ 100*(lengthScale n:ℝ) := by
    have a := (div_le_div_of_nonneg_left (sqrt_nonneg _) Limit.alpha_pos hα).trans
      (length_bounds n).1
    linarith only [s,y,a]
  have big := b M g
  change 2000 ≤ (√((M^2:ℕ):ℝ))^((1:ℝ)/3) at big
  rw [square_root] at big
  have k := o M g
  rw [square_root,square_cut] at k
  have z := length_upper (by positivity : 0 < M^2)
  rw [square_root] at z
  have r : (40000:ℝ) * standard M ≤ (lengthScale (M^2):ℝ) := by exact_mod_cast k.2.1
  have w : 5000 * standard M ≤ lengthScale n := by
    exact_mod_cast (by linarith only [r,z,cal,one] : (5000:ℝ) * standard M ≤ lengthScale n)
  refine ⟨one,big,?_,cal,w,by omega,?_,?_⟩
  · have q : √(n:ℝ) ≤ 2*(M:ℝ) := by linarith only [x,s]
    apply (rpow_le_rpow (sqrt_nonneg _) q (by norm_num : (0:ℝ) ≤ 1/3)).trans
    rw [mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  · have a := k.2.2
    push_cast at a
    linarith only [a,show 0 ≤ (M:ℝ)^((2:ℝ)/3) by positivity]
  · have j : n ≤ (M^2)^2 := by
      have e : M ≤ M*M := Nat.le_mul_self _
      have c := g.2
      have l : 2 ≤ M*M := by omega
      have f := Nat.mul_le_mul_right (M*M) l
      rw [sq,sq]
      omega
    have logBound := log_le_log (by positivity : 0 < (n:ℝ)) (Nat.cast_le.mpr j)
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at logBound
    exact logBound

#print axioms facts
end OPAC038.Tilt.ExactDegree.Rounded

