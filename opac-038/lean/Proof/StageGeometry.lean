import StageClipped
import KernelTransfer

/-!
# Node bounds on the two-stage contour

The smallness assumptions here are on the scalar functions and base
radii only. The cluster and the global bounds used by Analytic are
consequences for this specific chart.
-/

noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage.ClippedProduct.Input
open Character Reflection EqualBlock WindowLaw Deformation
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {i j r : ℕ}

/-- Angular displacements are in turns. Base radii may already be complex. -/
structure Small (d : Input i j) : Prop where
  topBase : ∀ k : Fin i, ‖(d.topBase k : ℂ) - 1‖ ≤ 1/1000
  laterBase : ∀ k : Fin j, ‖(d.laterBase k : ℂ) - 1‖ ≤ 1/1000
  first : ‖turn‖ * d.K ≤ 1/1000
  rest : ∀ k y, ‖turn‖ * ‖d.laterFn k y‖ ≤ 1/1000

theorem radius_near (ρ : Radii) (F : Fin r → T r → ℂ)
    (x : T r) (k : Fin r) (hb : ‖(ρ k : ℂ) - 1‖ ≤ 1/1000)
    (hf : ‖turn‖ * ‖F k x‖ ≤ 1/1000) :
    ‖(Mollify.shifted F ρ x k : ℂ) - 1‖ ≤ 1/250 := by
  have a : ‖turn * F k x‖ ≤ 1/1000 := by rw [norm_mul]; exact hf
  have b : ‖Complex.exp (turn * F k x) - 1‖ ≤ 1/500 := by
    apply (Complex.norm_exp_sub_one_le (a.trans (by norm_num))).trans
    linarith only [a]
  have c : ‖(ρ k : ℂ)‖ ≤ 1001/1000 := by
    have u := abs_norm_sub_norm_le (ρ k : ℂ) 1
    rw [norm_one] at u
    linarith only [hb,(abs_le.mp u).2]
  simp only [Mollify.shifted, dif_pos k.isLt, Fin.eta, Units.val_mul, Units.val_mk0]
  rw [show (ρ k : ℂ)*Complex.exp (turn*F k x)-1 =
      (ρ k : ℂ)*(Complex.exp (turn*F k x)-1)+((ρ k : ℂ)-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have z := mul_le_mul c b (norm_nonneg _) (by norm_num)
  linarith only [hb,z]

variable (d : Input i j)

theorem contour_radius {r : ℕ} (hr : r = i+j) (s : d.Small)
    (z : T i × T j) (k : Fin r) :
    ‖((d.contour hr).radius z k : ℂ) - 1‖ ≤ 1/250 := by
  subst r
  rcases z with ⟨x,y⟩
  rw [d.radius_eq]
  cases k using Fin.addCases with
  | left a =>
    simp only [joinRadii,Fin.coe_castAdd,if_pos a.isLt]
    apply radius_near _ _ _ a (s.topBase a)
    exact (mul_le_mul_of_nonneg_left
      (Mollify.field_bound (le_refl i) d.b d.bound a x) (norm_nonneg turn)).trans s.first
  | right a =>
    have le : ¬ i + (a : ℕ) < i := by omega
    simp only [joinRadii,Fin.coe_natAdd,if_neg le,
      Nat.add_sub_cancel_left]
    exact radius_near d.laterBase d.later y a (s.laterBase a) (s.rest a (y a))

theorem near_angle (hr : r = i+j) (s : d.Small)
    (z : T i × T j) (k : Fin r) :
    let D := d.contour hr
    ‖wave (D.radius z) k 1 (D.angle z) - fourier 1 (D.angle z k)‖ ≤ 1/250 := by
  dsimp only
  rw [wave,dif_pos k.isLt,zpow_one,← sub_one_mul,norm_mul]
  simp only [fourier_apply,Circle.norm_coe,mul_one]
  exact d.contour_radius hr s z k

theorem global_nodes (hr : r = i+j) (s : d.Small)
    (z : T i × T j) (k : Fin r) :
    let D := d.contour hr
    ‖wave (D.radius z) k (-1) (D.angle z)‖ ≤ 5/4 ∧
    ‖wave (D.radius z) k 1 (D.angle z)‖ ≤ 5/4 := by
  let D := d.contour hr
  let x := D.angle z
  let c := D.radius z
  have a : |‖wave c k 1 x‖ - 1| ≤ 1/250 := by
    have b := (abs_norm_sub_norm_le _ _).trans (d.near_angle hr s z k)
    simpa only [fourier_apply,Circle.norm_coe] using b
  have e : wave c k (-1) x * wave c k 1 x = 1 := by
    rw [← wave_add, show (-1:ℤ)+1=0 by decide]
    simp [wave,k.isLt]
  have t := congrArg norm e
  rw [norm_mul,norm_one] at t
  change ‖wave c k (-1) x‖ ≤ 5/4 ∧ ‖wave c k 1 x‖ ≤ 5/4
  have y := norm_nonneg (wave c k (-1) x)
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp a).1 y,t,y],
    by linarith only [(abs_le.mp a).2]⟩

theorem fourier_close (x p : UnitAddCircle) (h : dist x p ≤ 1/2000) :
    ‖fourier 1 x - fourier 1 p‖ ≤ 3/500 := by
  let v := Clipped.rel (x-p)
  have e : x = p + (v : UnitAddCircle) := by
    rw [show (v : UnitAddCircle) = x-p from Clipped.cast_rel _,add_comm,sub_add_cancel]
  have hv : |v| ≤ 1/2000 := by
    rw [dist_eq_norm] at h
    exact (Clipped.abs_rel _).le.trans h
  have q : ‖turn * (v:ℂ)‖ ≤ 1 / 250 := by
    rw [norm_mul,Shift.turn_size,Complex.norm_real,Real.norm_eq_abs]
    have u := mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg v)
    linarith only [u,hv]
  have w := Complex.norm_exp_sub_one_sub_id_le (q.trans (by norm_num))
  have t := norm_sub_le_norm_sub_add_norm_sub
      (Complex.exp (turn*(v:ℂ))-1) (turn*(v:ℂ)) 0
  rw [sub_zero,sub_zero] at t
  have f : fourier 1 x = fourier 1 p * Complex.exp (turn*(v:ℂ)) := by
    rw [e,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,fourier_coe_apply']
    simp only [turn,Complex.ofReal_one,Int.cast_one,div_one,mul_one,fourier_apply]
  rw [f,← mul_sub_one,norm_mul]
  simp only [fourier_apply,Circle.norm_coe,one_mul]
  linarith only [w,t,q,pow_le_pow_left₀ (norm_nonneg _) q 2]

/-- A coarse fixed box in relative turns. The analytic integration
    region is allowed to be any measurable subset of it. -/
def box : Set (T i × T j) :=
  {z | (∀ a, dist (z.1 a) (d.centre z.1) ≤ 1/2000) ∧
       (∀ b, dist (z.2 b) 0 ≤ 1/2000)}

theorem box_measurable : MeasurableSet d.box := by
  unfold box
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_le (((measurable_pi_apply a).comp measurable_fst).dist
      (d.centre_measurable.comp measurable_fst)) measurable_const
  · rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro b
    exact measurableSet_le (((measurable_pi_apply b).comp measurable_snd).dist
      measurable_const) measurable_const

theorem box_cluster (hr : r = i+j) (s : d.Small) (z : T i × T j) (hz : z ∈ d.box) :
    let D := d.contour hr
    ∃ p : ℂ, ∀ k : Fin r, ‖wave (D.radius z) k 1 (D.angle z) - p‖ ≤ 1/100 := by
  subst r
  rcases z with ⟨x,y⟩
  refine ⟨fourier 1 (d.centre x),?_⟩
  intro k
  have dista : dist ((d.contour (r:=i+j) rfl).angle (x,y) k) (d.centre x) ≤ 1/2000 := by
    rw [d.angle_eq]
    cases k using Fin.addCases with
    | left a =>
      simp only [joinAngles,Fin.append_left]
      exact hz.1 a
    | right b =>
      simp only [joinAngles,Fin.append_right, Pi.add_apply]
      simpa only [add_zero, zero_add, dist_add_right] using
        (show dist (y b + d.centre x) (0 + d.centre x) ≤ 1/2000 by
          rw [dist_add_right];exact hz.2 b)
  have a := d.near_angle (r:=i+j) rfl s (x,y) k
  have b := fourier_close _ _ dista
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  exact (add_le_add a b).trans (by norm_num)

def analytic {a : Shift.Sample} {f : ℕ → ℕ}
    (hr : rank a.row = i+j) (small : d.Small)
    (C : Set (T i × T j)) (hc : MeasurableSet C) (hbox : C ⊆ d.box)
    (X : ℝ) (hX : 0 < X)
    (core : Central (density a.n f a.row a.ks (d.contour hr)) C X)
    (exterior : Exterior a (density a.n f a.row a.ks (d.contour hr)) C X) :
    Analytic a f where
  i := i
  j := j
  D := d.contour hr
  C := C
  mC := hc
  X := X
  pos := hX
  inv := fun z k => (d.global_nodes hr small z k).1
  direct := fun z k => (d.global_nodes hr small z k).2
  cluster := fun z hz => d.box_cluster hr small z (hbox hz)
  core := core
  exterior := exterior

#print axioms contour_radius
#print axioms global_nodes
#print axioms fourier_close
#print axioms box_measurable
#print axioms box_cluster
#print axioms analytic

end OPAC038.Torus.Iterated.Stage.ClippedProduct.Input
