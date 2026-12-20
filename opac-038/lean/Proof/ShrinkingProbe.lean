import StageLocal
import LimitContour

/-!
# A shrinking node error for the fitted probe
A common O(δ) node displacement suffices for O(δ²) probe variation.
This version allows a variable tolerance in the all-degree theorem.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.ClippedProduct.Input
open Character Reflection EqualBlock WindowLaw Deformation
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {i j r : ℕ} {δ : ℝ}

structure Shrinks (d : Input i j) (δ : ℝ) : Prop where
  lo : 0 ≤ δ
  hi : δ ≤ 1
  topBase : ∀ k : Fin i, ‖(d.topBase k : ℂ) - 1‖ ≤ δ/1000
  laterBase : ∀ k : Fin j, ‖(d.laterBase k : ℂ) - 1‖ ≤ δ/1000
  first : ‖turn‖ * d.K ≤ δ/1000
  rest : ∀ k y, ‖turn‖ * ‖d.laterFn k y‖ ≤ δ/1000

theorem rad_error (le : δ ≤ 1) (ρ : Radii) (F : Fin r → T r → ℂ)
    (x : T r) (k : Fin r) (hb : ‖(ρ k : ℂ) - 1‖ ≤ δ/1000)
    (hf : ‖turn‖ * ‖F k x‖ ≤ δ/1000) :
    ‖(Mollify.shifted F ρ x k : ℂ) - 1‖ ≤ δ/250 := by
  have a : ‖turn * F k x‖ ≤ δ/1000 := by rw [norm_mul]; exact hf
  have b : ‖Complex.exp (turn * F k x) - 1‖ ≤ δ/500 := by
    apply (Complex.norm_exp_sub_one_le (a.trans (by linarith))).trans
    linarith only [a]
  have c : ‖(ρ k : ℂ)‖ ≤ 1001/1000 := by
    have u := abs_norm_sub_norm_le (ρ k : ℂ) 1
    rw [norm_one] at u
    linarith only [hb,(abs_le.mp u).2,le]
  simp only [Mollify.shifted, dif_pos k.isLt, Fin.eta, Units.val_mul, Units.val_mk0]
  rw [show (ρ k : ℂ)*Complex.exp (turn*F k x)-1 =
      (ρ k : ℂ)*(Complex.exp (turn*F k x)-1)+((ρ k : ℂ)-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have z := mul_le_mul c b (norm_nonneg _) (by norm_num)
  have pos := norm_nonneg ((ρ k:ℂ)-1)
  linarith only [hb,z,pos]

variable (d : Input i j)

theorem radius_error {r : ℕ} (hr : r = i+j) (s : d.Shrinks δ)
    (z : T i × T j) (k : Fin r) :
    ‖((d.contour hr).radius z k : ℂ) - 1‖ ≤ δ/250 := by
  subst r
  rcases z with ⟨x,y⟩
  rw [d.radius_eq]
  cases k using Fin.addCases with
  | left a =>
    simp only [joinRadii,Fin.coe_castAdd,if_pos a.isLt]
    apply rad_error s.hi _ _ _ a (s.topBase a)
    exact (mul_le_mul_of_nonneg_left
      (Mollify.field_bound (le_refl i) d.b d.bound a x) (norm_nonneg turn)).trans s.first
  | right a =>
    have le : ¬ i + (a : ℕ) < i := by omega
    simp only [joinRadii,Fin.coe_natAdd,if_neg le,
      Nat.add_sub_cancel_left]
    exact rad_error s.hi d.laterBase d.later y a (s.laterBase a) (s.rest a (y a))

theorem angle_error (hr : r = i+j) (s : d.Shrinks δ)
    (z : T i × T j) (k : Fin r) :
    let D := d.contour hr
    ‖wave (D.radius z) k 1 (D.angle z) - fourier 1 (D.angle z k)‖ ≤ δ/250 := by
  dsimp only
  rw [wave,dif_pos k.isLt,zpow_one,← sub_one_mul,norm_mul]
  simp only [fourier_apply,Circle.norm_coe,mul_one]
  exact d.radius_error hr s z k

theorem angle_gap (lo : 0 ≤ δ) (le : δ ≤ 1) (x p : UnitAddCircle) (h : dist x p ≤ δ/2000) :
    ‖fourier 1 x - fourier 1 p‖ ≤ 3*δ/500 := by
  let v := Clipped.rel (x-p)
  have e : x = p + (v : UnitAddCircle) := by
    rw [show (v : UnitAddCircle) = x-p from Clipped.cast_rel _,add_comm,sub_add_cancel]
  have hv : |v| ≤ δ/2000 := by
    rw [dist_eq_norm] at h
    exact (Clipped.abs_rel _).le.trans h
  have q : ‖turn * (v:ℂ)‖ ≤ δ / 250 := by
    rw [norm_mul,Shift.turn_size,Complex.norm_real,Real.norm_eq_abs]
    have u := mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg v)
    linarith only [u,hv]
  have w := Complex.norm_exp_sub_one_sub_id_le (q.trans (by linarith))
  have t := norm_sub_le_norm_sub_add_norm_sub
      (Complex.exp (turn*(v:ℂ))-1) (turn*(v:ℂ)) 0
  rw [sub_zero,sub_zero] at t
  have f : fourier 1 x = fourier 1 p * Complex.exp (turn*(v:ℂ)) := by
    rw [e,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,fourier_coe_apply']
    simp only [turn,Complex.ofReal_one,Int.cast_one,div_one,mul_one,fourier_apply]
  rw [f,← mul_sub_one,norm_mul]
  simp only [fourier_apply,Circle.norm_coe,one_mul]
  linarith only [lo,w,t,q,pow_le_pow_left₀ (norm_nonneg _) q 2,mul_le_mul_of_nonneg_left le lo]

def smallBox (δ : ℝ) : Set (T i × T j) :=
  {z | (∀ a, dist (z.1 a) (d.centre z.1) ≤ δ/2000) ∧
       (∀ b, dist (z.2 b) 0 ≤ δ/2000)}

theorem node_error (hr : r = i+j) (s : d.Shrinks δ) (z : T i × T j) (hz : z ∈ d.smallBox δ) :
    let D := d.contour hr
    ∃ p : ℂ, ∀ k : Fin r, ‖wave (D.radius z) k 1 (D.angle z) - p‖ ≤ δ/100 := by
  subst r
  rcases z with ⟨x,y⟩
  refine ⟨fourier 1 (d.centre x),?_⟩
  intro k
  have dista : dist ((d.contour (r:=i+j) rfl).angle (x,y) k) (d.centre x) ≤ δ/2000 := by
    rw [d.angle_eq]
    cases k using Fin.addCases with
    | left a =>
      simp only [joinAngles,Fin.append_left]
      exact hz.1 a
    | right b =>
      simp only [joinAngles,Fin.append_right, Pi.add_apply]
      simpa only [add_zero, zero_add, dist_add_right] using
        (show dist (y b + d.centre x) (0 + d.centre x) ≤ δ/2000 by
          rw [dist_add_right];exact hz.2 b)
  have a := d.angle_error (r:=i+j) rfl s (x,y) k
  have b := angle_gap s.lo s.hi _ _ dista
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  exact (add_le_add a b).trans (by linarith)

theorem Shrinks.small {d : Input i j} (s : d.Shrinks δ) : d.Small := by
  have h := s.hi
  exact ⟨fun k => (s.topBase k).trans (by linarith), fun k => (s.laterBase k).trans (by linarith),
    s.first.trans (by linarith),fun k y => (s.rest k y).trans (by linarith)⟩

end OPAC038.Torus.Iterated.Stage.ClippedProduct.Input
namespace OPAC038.Torus.Iterated
open Spread
variable {r : ℕ} {δ : ℝ}
theorem probe_error (ρ : Radii) (x : T r)
    (hn : ∀ i : Fin r, ‖wave ρ i (-1) x‖ ≤ 5/4)
    (hc : ∃ z : ℂ, ∀ i : Fin r, ‖wave ρ i 1 x - z‖ ≤ δ/100) :
    ‖probe ρ x - (((r:ℝ)^2:ℝ):ℂ)‖ ≤ δ^2/3200*(r:ℝ)^2 := by
  obtain ⟨z,c⟩ := hc
  let D := Chart.plain r ρ
  have h : Near D x (δ^2/1600) := by
    intro i j
    have d : ‖entry D 1 x j - entry D 1 x i‖ ≤ δ/50 := by
      have u := norm_sub_le_norm_sub_add_norm_sub (wave ρ j 1 x) z (wave ρ i 1 x)
      rw [norm_sub_rev z] at u
      change ‖wave ρ j 1 x - wave ρ i 1 x‖ ≤ _
      linarith only [u,c i,c j]
    have eq : entry D (-1) x i - entry D (-1) x j =
        entry D (-1) x i * entry D (-1) x j * (entry D 1 x j - entry D 1 x i) := by
      rw [mul_sub,mul_assoc,Spread.inverse,mul_one,mul_comm (entry D (-1) x i),
        mul_assoc,Spread.inverse,mul_one]
    rw [eq,norm_mul,norm_mul]
    have m (i) : ‖entry D (-1) x i‖ ≤ 5/4 := hn i
    have dp : 0 ≤ δ/50 := (norm_nonneg _).trans d
    exact (mul_le_mul (mul_le_mul (mul_le_mul (m i) (m j) (norm_nonneg _)
      (by norm_num)) d (norm_nonneg _) (by norm_num)) d (norm_nonneg _)
      (by positivity)).trans (by apply le_of_eq;ring)
  have q := quantitative D x h
  push_cast
  change ‖Chart.pair D x - (r:ℂ)^2‖ ≤ _
  linarith only [q]

#print axioms probe_error
#print axioms Stage.ClippedProduct.Input.node_error
end OPAC038.Torus.Iterated
