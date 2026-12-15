import Dominance

/-!
# Fixed-point and first-variation estimates for the transport

The estimates apply to a finite product of complete normed blocks with
a closed admissible subset, e.g. one extra zero-mean constraint.
The analytic bounds on the specific gradient kernels are separate inputs.
-/
noncomputable section
open Filter Topology MeasureTheory
namespace OPAC038.TransportFix

section Product

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [CompleteSpace E]

/-- Coupled fixed point with coordinatewise forcing. The off-diagonal
    effect in each coordinate is controlled by its own coefficient.
    The closed constraint can include the top mean projection. -/
theorem block_fixed_point (F : (ι → E) → ι → E) (S : Set (ι → E))
    (R A : ℝ) (a q : ι → ℝ)
    (closed : IsClosed S) (zero : (0 : ι → E) ∈ S)
    (pos : 0 ≤ A) (small : 2*A ≤ R) (sizes : ∀ l, a l ≤ A)
    (gap : ∀ l, 0 ≤ q l ∧ q l ≤ 1/4)
    (project : ∀ u ∈ S, ‖u‖ ≤ R → F u ∈ S)
    (forcing : ∀ l, ‖F 0 l‖ ≤ a l)
    (couple : ∀ u ∈ S, ‖u‖ ≤ R → ∀ v ∈ S, ‖v‖ ≤ R → ∀ l,
      ‖F u l - F v l‖ ≤ ‖u l - v l‖ / 4 + q l * ‖u-v‖) :
    ∃ u ∈ S, F u = u ∧ ‖u‖ ≤ 2*A ∧
      (∀ l, 3 * ‖u l‖ ≤ 4 * (a l + 2*A*q l)) ∧
      (∀ v ∈ S, ‖v‖ ≤ R → F v = v → v = u) := by
  let D := S ∩ {u : ι → E | ‖u‖ ≤ R}
  have dc : IsClosed D := closed.inter (isClosed_le continuous_norm continuous_const)
  have oz : (0 : ι → E) ∈ D := ⟨zero, by simpa using (show 0 ≤ R by linarith)⟩
  have shrink (u : ι → E) (hu : u ∈ D) (v : ι → E) (hv : v ∈ D) :
      dist (F u) (F v) ≤ dist u v / 2 := by
    rw [dist_eq_norm,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro l
    have hl : ‖u l - v l‖ ≤ ‖u-v‖ := norm_le_pi_norm (u-v) l
    have hb := mul_le_mul_of_nonneg_right (gap l).2 (norm_nonneg (u-v))
    change ‖F u l - F v l‖ ≤ _
    linarith only [hl,hb,couple u hu.1 hu.2 v hv.1 hv.2 l]
  have fz : ‖F 0‖ ≤ A :=
    (pi_norm_le_iff_of_nonneg pos).mpr (fun l => (forcing l).trans (sizes l))
  have bound (u : ι → E) (hu : u ∈ D) : ‖F u‖ ≤ ‖u‖ / 2 + A := by
    have s := shrink u hu 0 oz
    rw [dist_eq_norm,dist_zero_right] at s
    linarith only [fz,s,norm_sub_norm_le (F u) (F 0)]
  have stable (u : ι → E) (hu : u ∈ D) : F u ∈ D := by
    have b : ‖u‖ ≤ R := hu.2
    exact ⟨project u hu.1 b, show ‖F u‖ ≤ R by linarith only [b,small,bound u hu]⟩
  let x : ℕ → ι → E := fun n => F^[n] 0
  have step (n : ℕ) : x (n+1) = F (x n) := Function.iterate_succ_apply' F n _
  have mem (n : ℕ) : x n ∈ D := by
    induction n with
    | zero => exact oz
    | succ n ih => rw [step]; exact stable _ ih
  have decay (n : ℕ) : dist (x n) (x (n+1)) ≤ A * (1/2 : ℝ)^n := by
    induction n with
    | zero =>
      change dist (0 : ι → E) (F 0) ≤ _
      simpa using fz
    | succ n ih =>
      have s := shrink _ (mem n) _ (mem (n+1))
      rw [← step, ← step] at s
      rw [pow_succ]
      linarith only [s,ih]
  obtain ⟨u,hlim⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1/2) A (by norm_num) decay)
  have hu : u ∈ D := dc.mem_of_tendsto hlim (Eventually.of_forall mem)
  have approx (n : ℕ) : dist (F u) u ≤ dist u (x n) / 2 + dist (x (n+1)) u := by
    have hs := shrink u hu _ (mem n)
    rw [← step] at hs
    exact (dist_triangle _ (x (n+1)) _).trans (add_le_add hs le_rfl)
  have lim1 : Tendsto (fun n => dist u (x n)) atTop (𝓝 (dist u u)) :=
    tendsto_const_nhds.dist hlim
  have lim2 : Tendsto (fun n => dist (x (n+1)) u) atTop (𝓝 (dist u u)) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).dist tendsto_const_nhds
  have fix : F u = u := by
    have h := ge_of_tendsto' ((lim1.div_const 2).add lim2) approx
    simpa using h
  have bu : ‖u‖ ≤ 2*A := by
    have z := bound u hu
    rw [fix] at z
    linarith
  refine ⟨u,hu.1,fix,bu,?_,?_⟩
  · intro l
    have hb := mul_le_mul_of_nonneg_left bu (gap l).1
    have h := couple u hu.1 hu.2 0 oz.1 oz.2 l
    rw [fix, Pi.zero_apply, sub_zero, sub_zero] at h
    linarith only [norm_sub_norm_le (u l) (F 0 l),h,hb,forcing l]
  · intro v hv bv vf
    have h := shrink v ⟨hv,bv⟩ u hu
    rw [vf,fix] at h
    exact dist_eq_zero.mp (by linarith [dist_nonneg (x:=v) (y:=u)])

end Product

/-- Divided difference with the analytic diagonal filled in. -/
def dd (u : ℂ → ℂ) (x y : ℂ) := if x = y then deriv u x else (u x - u y)/(x-y)

theorem recover (g : ℂ → ℂ) (x y : ℂ) : (x-y) * dd g x y = g x - g y := by
  by_cases h : x=y
  · simp [h]
  · simp only [dd,if_neg h]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr h)

/-- The top projected equation permits one affine term. In later
    blocks β=0. The divided difference is meaningful even at 0. -/
theorem first_variation (u G J : ℂ → ℂ) (β : ℂ) {x : ℂ}
    (solve : u x = dd (fun z => -(u z)^2/2 + G (z + u z) + 2*J z) x 0 - β) :
    -(x + u x)^2/2 + G (x + u x) + x^2/2 + 2*J x =
       -(u 0)^2/2 + G (u 0) + 2*J 0 + β*x := by
  have h := recover (fun z => -(u z)^2/2 + G (z + u z) + 2*J z) x 0
  rw [sub_zero, zero_add, eq_add_of_sub_eq solve.symm] at h
  rw [show -(x + u x)^2/2 + G (x + u x) + x^2/2 + 2*J x =
       (-(u x)^2/2 + G (x + u x) + 2*J x) - x*u x by ring,
      sub_eq_iff_eq_add.mp h.symm] 
  ring

/-- Projection enforces the exact zero mean constraint. -/
theorem projected_mean (ν : Measure ℂ) [IsProbabilityMeasure ν] (g : ℂ → ℂ)
    (h : Integrable (fun z => dd g z 0) ν) :
    (∫ x, (dd g x 0 - (∫ z, dd g z 0 ∂ν)) ∂ν) = 0 := by
  rw [integral_sub h (integrable_const _)]
  simp

/-- Quadratic Picard correction, including its constant shift. -/
def quadratic (a z : ℂ) := a * (z^2 + 2)

theorem dd_quadratic (a x y : ℂ) : dd (quadratic a) x y = a*(x+y) := by
  by_cases h : x=y
  · subst y
    rw [dd,if_pos rfl]
    have d := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).add_const 2).const_mul a
    unfold quadratic
    simp only [pow_two]
    rw [d.deriv]
    simp
  · rw [dd,if_neg h]
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    unfold quadratic
    ring

def average (ν : Measure ℂ) (u : ℂ → ℂ) (z : ℂ) := ∫ y, dd u z y ∂ν
def picard (ν : Measure ℂ) (u : ℂ → ℂ) (z : ℂ) := 2 * dd (average ν u) z 0

theorem average_quadratic (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (moment : Integrable (fun y : ℂ => y) ν) (a x : ℂ) :
    average ν (quadratic a) x = a * (x + ∫ y, y ∂ν) := by
  simp only [average,dd_quadratic]
  rw [integral_const_mul,integral_add (integrable_const _) moment]
  simp

/-- Exact leading solution of (1-ℒ)u = a x² for every probability
    measure with finite first moment. No symmetry is needed. -/
theorem exact_picard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (moment : Integrable (fun y : ℂ => y) ν) (a x : ℂ) :
    quadratic a x - picard ν (quadratic a) x = a * x^2 := by
  have eq : average ν (quadratic a) = fun z => a * (z + ∫ y, y ∂ν) :=
    funext (average_quadratic ν moment a)
  have d : dd (average ν (quadratic a)) x 0 = a := by
    rw [eq,dd]
    split
    · simp
    · rename_i h
      apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      ring
  rw [picard,d]
  unfold quadratic
  ring

/-- The leading divided difference vanishes after centring both slots.
    This is why its size O(σ) does not dominate the O(v) Hessian. -/
theorem mixed_difference (a x y x' y' : ℂ) :
    dd (quadratic a) x y - dd (quadratic a) x y' -
    dd (quadratic a) x' y + dd (quadratic a) x' y' = 0 := by
  simp only [dd_quadratic]
  ring

/-- Quantitative inverse bound on the transport disk |x| ≤ 16R, R ≥ 1.
    Choose z on its boundary attaining the maximum of |u - quadratic a|.
    The two divided-difference bounds are the maximum-modulus estimates
    2D/(16R-R) ≤ 2D/15. Only these two averages are needed. -/
theorem inverse_estimate (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (moment : Integrable (fun y : ℂ => y) ν)
    (a z : ℂ) (u : ℂ → ℂ) (ε : ℝ)
    (edge : 16 ≤ ‖z‖)
    (residual : ‖u z - picard ν u z - a*z^2‖ ≤ ε)
    (meas : ∀ x : ℂ, x=z ∨ x=0 → Integrable (fun y => dd u x y) ν)
    (db : ∀ x : ℂ, x=z ∨ x=0 →
        ∀ᵐ y ∂ν, ‖dd u x y - dd (quadratic a) x y‖ ≤ 2 * ‖u z - quadratic a z‖ / 15) :
    29 * ‖u z - quadratic a z‖ ≤ 30 * ε := by
  let D := ‖u z - quadratic a z‖
  have avg (x : ℂ) (h : x=z ∨ x=0) :
      ‖average ν u x - average ν (quadratic a) x‖ ≤ 2*D/15 := by
    have iq : Integrable (fun y => dd (quadratic a) x y) ν := by
      simp only [dd_quadratic]
      exact ((integrable_const x).add moment).const_mul a
    unfold average
    rw [← integral_sub (meas x h) iq]
    simpa using norm_integral_le_of_norm_le_const
      (f := fun y => dd u x y - dd (quadratic a) x y) (μ := ν) (db x h)
  have ldiff : 30 * ‖picard ν u z - picard ν (quadratic a) z‖ ≤ D := by
    have h : z*(picard ν u z - picard ν (quadratic a) z) =
        2*((average ν u z - average ν (quadratic a) z) -
          (average ν u 0 - average ν (quadratic a) 0)) := by
      have h1 := recover (average ν u) z 0
      have h2 := recover (average ν (quadratic a)) z 0
      rw [sub_zero] at h1 h2
      unfold picard
      rw [show z * (2 * dd (average ν u) z 0 - 2 * dd (average ν (quadratic a)) z 0) =
        2 * (z * dd (average ν u) z 0 - z * dd (average ν (quadratic a)) z 0) by ring,
        h1,h2]
      ring
    have hh := congrArg norm h
    simp only [norm_mul,Complex.norm_ofNat] at hh
    have bd := mul_le_mul_of_nonneg_right edge
      (norm_nonneg (picard ν u z - picard ν (quadratic a) z))
    linarith only [bd,hh,norm_sub_le (average ν u z - average ν (quadratic a) z)
      (average ν u 0 - average ν (quadratic a) 0),avg z (.inl rfl),avg 0 (.inr rfl)]
  have id : u z - quadratic a z =
      (u z - picard ν u z - a*z^2) + (picard ν u z - picard ν (quadratic a) z) := by
    rw [← exact_picard ν moment a z]
    ring
  have ht := norm_add_le (u z - picard ν u z - a*z^2) (picard ν u z - picard ν (quadratic a) z)
  rw [← id] at ht
  dsimp only [D] at ldiff
  linarith only [ldiff,residual,ht]

#print axioms block_fixed_point
#print axioms first_variation
#print axioms projected_mean
#print axioms dd_quadratic
#print axioms exact_picard
#print axioms mixed_difference
#print axioms inverse_estimate
end OPAC038.TransportFix
