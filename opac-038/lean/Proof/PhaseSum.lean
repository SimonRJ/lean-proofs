import TwoStage
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Four sign projections for the central integral

The residual may depend on the entire list. Its coordinatewise majorant
is inserted into each of the four signed exponentials before integration.
This charges the unsigned residual at first order and the centred part
at second order. The exponent parameter is free until the last theorem.
-/

noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Torus.Iterated.PhaseSum

def sign (b : Bool) : ℝ := if b then 1 else -1

def proj (t : ℝ) (j k : Bool) (z : ℂ) : ℝ :=
  t * (sign j * z.re + sign k * z.im)

theorem signed_abs (x : ℝ) : ∃ j, sign j * x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨true, by simp [sign, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sign, abs_of_nonpos h]⟩

theorem covering {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    ∃ j k, t * ‖z‖ ≤ proj t j k z := by
  obtain ⟨j,hj⟩ := signed_abs z.re
  obtain ⟨k,hk⟩ := signed_abs z.im
  refine ⟨j,k,?_⟩
  rw [proj,hj,hk]
  exact mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) ht

theorem abs_proj {t : ℝ} (ht : 0 ≤ t) (j k : Bool) (z : ℂ) :
    |proj t j k z| ≤ 2 * t * ‖z‖ := by
  have e (i : Bool) : |sign i| = 1 := by cases i <;> simp [sign]
  rw [proj,abs_mul,abs_of_nonneg ht]
  have h := abs_add_le (sign j * z.re) (sign k * z.im)
  rw [abs_mul,abs_mul,e,e,one_mul,one_mul] at h
  calc
    _ ≤ t * (‖z‖ + ‖z‖) := mul_le_mul_of_nonneg_left
      (h.trans (add_le_add (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))) ht
    _ = _ := by ring

theorem proj_sum {ι : Type} [Fintype ι] (f : ι → ℂ) (t : ℝ) (j k : Bool) :
    proj t j k (∑ i, f i) = ∑ i, proj t j k (f i) := by
  simp only [proj,Complex.re_sum,Complex.im_sum,Finset.mul_sum,Finset.sum_add_distrib,mul_add]

/-- A global real Taylor bound, including values outside the unit interval. -/
theorem exp_control (x : ℝ) : exp x ≤ 1+x+x^2*exp |x| := by
  have e : 1 ≤ exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg x)
  rcases le_total |x| 1 with h|h
  · have a := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    linarith only [a,mul_le_mul_of_nonneg_left e (sq_nonneg x)]
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at h ⊢
    linarith only [p,mul_le_mul_of_nonneg_right (one_le_pow₀ h (n:=2)) (exp_pos x).le]
  rw [abs_of_nonpos p] at h
  have a : -x ≤ x^2 := by nlinarith only [h]
  linarith only [a,exp_le_one_iff.mpr p,mul_le_mul_of_nonneg_left e (sq_nonneg x)]

/-- The linear term p will vanish under integration. -/
theorem scalar {p y a q : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hq : q ≤ 1/3)
    (hp : |p| + a*y ≤ q*y) :
    exp (p+a*y) ≤ 1+p+(a+9*q^2)*exp y := by
  have bound : |p+a*y| ≤ q*y := by
    have h := abs_add_le p (a*y)
    rw [abs_of_nonneg (mul_nonneg ha hy)] at h
    exact h.trans hp
  have one : |p+a*y| ≤ y/3 := by
    linarith only [bound,mul_le_mul_of_nonneg_right hq hy]
  have low : y ≤ 3 * exp (y/3) := by linarith only [add_one_le_exp (y/3)]
  have sq : (p+a*y)^2 ≤ (q*y)^2 := by
    rw [← sq_abs (p+a*y)]
    exact pow_le_pow_left₀ (abs_nonneg _) bound 2
  have second : (p+a*y)^2 * exp |p+a*y| ≤ 9*q^2 * exp y := by
    calc
      _ ≤ (q*y)^2 * exp (y/3) := mul_le_mul sq (exp_le_exp.mpr one) (exp_pos _).le (sq_nonneg _)
      _ = q^2 * y^2 * exp (y/3) := by rw [mul_pow]
      _ ≤ q^2 * (3 * exp (y/3))^2 * exp (y/3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hy low 2) (sq_nonneg _)) (exp_pos _).le
      _ = 9*q^2 * (exp (y/3) * exp (y/3) * exp (y/3)) := by ring
      _ = _ := by rw [← exp_add,← exp_add,show y/3+y/3+y/3 = y by ring]
  linarith only [exp_control (p+a*y),second,ha,mul_le_mul_of_nonneg_left (add_one_le_exp y) ha]

section Coordinate
variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : E → ℂ} {Y : E → ℝ} {t a q B : ℝ}

/-- One coordinate of the reference product law. X is the centred complex
    fluctuation, Y a nonnegative envelope with a finite exponential moment. -/
structure Bounds (μ : Measure E) (X : E → ℂ) (Y : E → ℝ) (t a q B : ℝ) : Prop where
  measurableX : Measurable X
  intX : Integrable X μ
  zero : (∫ x, X x ∂μ) = 0
  measurableY : Measurable Y
  posY : ∀ x, 0 ≤ Y x
  intY : Integrable (fun x => exp (Y x)) μ
  moment : (∫ x, exp (Y x) ∂μ) ≤ B
  posA : 0 ≤ a
  small : q ≤ 1/3
  envelope : ∀ x, 2*t*‖X x‖ + a*Y x ≤ q*Y x

theorem Bounds.one_mgf (h : Bounds μ X Y t a q B) (ht : 0 ≤ t) (j k : Bool) :
    Integrable (fun x => exp (proj t j k (X x) + a * Y x)) μ ∧
    (∫ x, exp (proj t j k (X x) + a * Y x) ∂μ) ≤ exp ((a+9*q^2)*B) := by
  have ri : Integrable (fun x => (X x).re) μ := h.intX.re
  have ii : Integrable (fun x => (X x).im) μ := h.intX.im
  have ip : Integrable (fun x => proj t j k (X x)) μ :=
    ((ri.const_mul (sign j)).add (ii.const_mul (sign k))).const_mul t
  have rp : (∫ x, (X x).re ∂μ) = (∫ x, X x ∂μ).re := integral_re h.intX
  have im : (∫ x, (X x).im ∂μ) = (∫ x, X x ∂μ).im := integral_im h.intX
  have zp : (∫ x, proj t j k (X x) ∂μ) = 0 := by
    unfold proj
    rw [integral_const_mul, integral_add (ri.const_mul _) (ii.const_mul _),
      integral_const_mul,integral_const_mul,rp,im,h.zero]
    simp
  have one : Integrable (fun _ : E => (1:ℝ)) μ := integrable_const _
  have on : Integrable (fun x => 1+proj t j k (X x)) μ := one.add ip
  have ig : Integrable (fun x => 1+proj t j k (X x)+(a+9*q^2)*exp (Y x)) μ :=
    on.add (h.intY.const_mul _)
  have b (x : E) : exp (proj t j k (X x) + a * Y x) ≤
      1+proj t j k (X x)+(a+9*q^2)*exp (Y x) :=
    scalar (h.posY x) h.posA h.small ((add_le_add_right (abs_proj ht j k (X x)) _).trans (h.envelope x))
  have measurable : Measurable (fun x => exp (proj t j k (X x) + a * Y x)) := by
    have up : Measurable (fun x => proj t j k (X x)) := measurable_const.mul
      ((measurable_const.mul (Complex.measurable_re.comp h.measurableX)).add
        (measurable_const.mul (Complex.measurable_im.comp h.measurableX)))
    exact Real.continuous_exp.measurable.comp (up.add (measurable_const.mul h.measurableY))
  have ie : Integrable (fun x => exp (proj t j k (X x) + a * Y x)) μ := by
    apply ig.mono' measurable.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact b x
  refine ⟨ie,(integral_mono ie ig b).trans ?_⟩
  rw [integral_add on (h.intY.const_mul _),integral_add one ip,zp,integral_const_mul]
  have c : (∫ _x : E, (1:ℝ) ∂μ) = 1 := by simp
  rw [c]
  have d : 0 ≤ a+9*q^2 := add_nonneg h.posA (by positivity)
  linarith only [add_one_le_exp ((a+9*q^2)*B),mul_le_mul_of_nonneg_left h.moment d]

end Coordinate

section Product
variable {n : ℕ} {E : Fin n → Type} [∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin n) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : (i : Fin n) → E i → ℂ) (Y : (i : Fin n) → E i → ℝ)
    (a q B : Fin n → ℝ) (t : ℝ)

/-- One of the four factorised exponentials. -/
def tilt (j k : Bool) (x : (i : Fin n) → E i) : ℝ :=
  exp (∑ i, (proj t j k (X i (x i)) + a i * Y i (x i)))

def charge (a q B : Fin n → ℝ) : ℝ := ∑ i, (a i + 9*(q i)^2)*B i

theorem sign_mgf (ht : 0 ≤ t) (h : ∀ i, Bounds (μ i) (X i) (Y i) t (a i) (q i) (B i))
    (j k : Bool) :
    Integrable (tilt X Y a t j k) (Measure.pi μ) ∧
    (∫ x, tilt X Y a t j k x ∂Measure.pi μ) ≤ exp (charge a q B) := by
  letI : ∀ i, MeasureSpace (E i) := fun i => {volume := μ i}
  letI : ∀ i, IsFiniteMeasure (volume : Measure (E i)) :=
    fun i => inferInstanceAs (IsFiniteMeasure (μ i))
  let G := fun (i : Fin n) (x : E i) => exp (proj t j k (X i x) + a i * Y i x)
  have hi : ∀ i, Integrable (G i) := fun i => ((h i).one_mgf ht j k).1
  have eqfun : tilt X Y a t j k = fun x => ∏ i, G i (x i) := by
    funext x
    exact Real.exp_sum _ _
  rw [eqfun]
  refine ⟨Integrable.fintype_prod_dep hi,?_⟩
  have eq : (∫ x : (i : Fin n) → E i, ∏ i, G i (x i) ∂Measure.pi μ) =
      ∏ i, ∫ y, G i y ∂μ i := integral_fintype_prod_eq_prod (Fin n) G
  rw [eq,charge,Real.exp_sum]
  exact prod_le_prod (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun i _ => ((h i).one_mgf ht j k).2)

variable (Z : ((i : Fin n) → E i) → ℂ)

/-- The residual is allowed arbitrary dependence on all coordinates. -/
def Residual : Prop :=
  ∀ x, t * ‖Z x - ∑ i, X i (x i)‖ ≤ ∑ i, a i * Y i (x i)

omit [∀ i, MeasurableSpace (E i)] in
theorem four_signs (ht : 0 ≤ t) (hr : Residual X Y a t Z)
    (x : (i : Fin n) → E i) :
    exp (t * ‖Z x‖) ≤
      (tilt X Y a t true true x + tilt X Y a t true false x) +
      (tilt X Y a t false true x + tilt X Y a t false false x) := by
  let u := ∑ i, X i (x i)
  obtain ⟨j,k,hjk⟩ := covering ht u
  have bound : exp (t * ‖Z x‖) ≤ tilt X Y a t j k x := by
    apply exp_le_exp.mpr
    have nt := norm_add_le u (Z x - u)
    rw [add_sub_cancel] at nt
    have er : t * ‖Z x - u‖ ≤ ∑ i, a i * Y i (x i) := hr x
    rw [Finset.sum_add_distrib,← proj_sum]
    exact (mul_le_mul_of_nonneg_left nt ht).trans (by rw [mul_add]; exact add_le_add hjk er)
  have pos (p r : Bool) : 0 ≤ tilt X Y a t p r x := (exp_pos _).le
  cases j <;> cases k <;> linarith only [bound,pos true true,pos true false,pos false true,pos false false]

/-- Direct exponential bound for the entire complex core exponent. -/
theorem full_mgf (ht : 0 ≤ t) (h : ∀ i, Bounds (μ i) (X i) (Y i) t (a i) (q i) (B i))
    (hm : Measurable Z) (hr : Residual X Y a t Z) :
    Integrable (fun x => exp (t * ‖Z x‖)) (Measure.pi μ) ∧
    (∫ x, exp (t * ‖Z x‖) ∂Measure.pi μ) ≤ 4 * exp (charge a q B) := by
  have A := sign_mgf μ X Y a q B t ht h true true
  have D := sign_mgf μ X Y a q B t ht h true false
  have C := sign_mgf μ X Y a q B t ht h false true
  have F := sign_mgf μ X Y a q B t ht h false false
  have gi : Integrable (fun x =>
      (tilt X Y a t true true x + tilt X Y a t true false x) +
      (tilt X Y a t false true x + tilt X Y a t false false x)) (Measure.pi μ) :=
    (A.1.add D.1).add (C.1.add F.1)
  have meas : Measurable (fun x => exp (t * ‖Z x‖)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hm.norm)
  have hi : Integrable (fun x => exp (t * ‖Z x‖)) (Measure.pi μ) := by
    apply gi.mono' meas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact four_signs X Y a t Z ht hr x
  refine ⟨hi,(integral_mono hi gi (four_signs X Y a t Z ht hr)).trans ?_⟩
  have i1 : Integrable (fun x => tilt X Y a t true true x + tilt X Y a t true false x)
      (Measure.pi μ) := A.1.add D.1
  have i2 : Integrable (fun x => tilt X Y a t false true x + tilt X Y a t false false x)
      (Measure.pi μ) := C.1.add F.1
  rw [integral_add i1 i2,integral_add A.1 D.1,integral_add C.1 F.1]
  linarith only [A.2,D.2,C.2,F.2]

/-- The normalised central real and absolute integral estimates. -/
theorem core (h : ∀ i, Bounds (μ i) (X i) (Y i) 100001 (a i) (q i) (B i))
    (hm : Measurable Z) (hr : Residual X Y a 100001 Z) (hs : charge a q B ≤ 1/2) :
    1999 ≤ 2000 * (∫ x, Complex.exp (Z x) ∂Measure.pi μ).re ∧
    (∫ x, ‖Complex.exp (Z x)‖ ∂Measure.pi μ) ≤ 2 := by
  obtain ⟨hi,b⟩ := full_mgf μ X Y a q B 100001 Z (by norm_num) h hm hr
  have ie : Integrable (fun x => Complex.exp (Z x)) (Measure.pi μ) := by
    apply hi.mono' (Complex.continuous_exp.measurable.comp hm).aestronglyMeasurable
    filter_upwards with x
    exact (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by linarith only [norm_nonneg (Z x)]))
  have e : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  apply integrated_phase (Measure.pi μ) Z ie hi
  linarith only [b,exp_le_exp.mpr hs,e]

end Product


section Centring

/-- Subtract a possibly nonzero complex mean before summing blocks. -/
def centre {E : Type} [MeasurableSpace E] (μ : Measure E) (F : E → ℂ) (x : E) : ℂ :=
  F x - ∫ y, F y ∂μ

/-- A uniform exponential moment of a nonnegative envelope and ordinary
    domination of an uncentred fluctuation suffice for the block estimate. -/
theorem centre_bounds {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (F : E → ℂ) (Y : E → ℝ) {K u t a : ℝ}
    (hK : 0 ≤ K) (hu : 0 ≤ u) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (small : 2*t*u+a ≤ 1/3) (hm : Measurable F) (hy : Measurable Y)
    (hn : ∀ x, 0 ≤ Y x) (hi : Integrable (fun x => exp (Y x)) μ)
    (hb : (∫ x, exp (Y x) ∂μ) ≤ K) (hf : ∀ x, ‖F x‖ ≤ u*Y x) :
    Bounds μ (centre μ F) (fun x => Y x + K) t a (2*t*u+a) (exp K * K) := by
  have b (x : E) : ‖F x‖ ≤ u * exp (Y x) :=
    (hf x).trans (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (Y x)]) hu)
  have fi : Integrable F μ := (hi.const_mul u).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall b)
  have eb : ‖∫ x, F x ∂μ‖ ≤ u*K := by
    apply (norm_integral_le_integral_norm F).trans
    apply (integral_mono fi.norm (hi.const_mul u) b).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hu
  have eq : (fun x => exp (Y x + K)) = fun x => exp K * exp (Y x) := by
    funext x
    rw [exp_add,mul_comm]
  refine ⟨hm.sub measurable_const,fi.sub (integrable_const _),?_,
    hy.add measurable_const,fun x => add_nonneg (hn x) hK,?_,?_,ha,small,?_⟩
  · unfold centre
    rw [integral_sub fi (integrable_const _)]
    simp
  · rw [eq]
    exact hi.const_mul _
  · change (∫ x, exp (Y x + K) ∂μ) ≤ _
    simp_rw [exp_add,integral_mul_const]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hb (exp_pos K).le
  · intro x
    have b' : ‖centre μ F x‖ ≤ u*(Y x+K) := by
      rw [mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hf x) eb)
    calc
      _ ≤ 2*t*(u*(Y x+K))+a*(Y x+K) :=
        add_le_add_right (mul_le_mul_of_nonneg_left b' (by positivity : 0 ≤ 2*t)) _
      _ = _ := by ring

/-- A usable charge bound for a common fluctuation parameter d, with
    unsigned coefficients a allowed to vary from one block to another. -/
theorem charge_le {n : ℕ} {d K : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (small : ∀ i, d+a i ≤ 1/3) :
    charge a (fun i => d+a i) (fun _ => K) ≤
      (7*(∑ i, a i) + 18*(n:ℝ)*d^2)*K := by
  have part (i : Fin n) : a i + 9*(d+a i)^2 ≤ 7*a i+18*d^2 := by
    have le : a i ≤ 1/3 := by linarith only [hd,small i]
    nlinarith only [sq_nonneg (d-a i),mul_le_mul_of_nonneg_left le (ha i)]
  calc
    _ ≤ ∑ i, (7*a i+18*d^2)*K :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (part i) hk
    _ = _ := by
      rw [← sum_mul, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- Section 8 in terms of the uncentred block slices F and nonnegative
    exponential envelopes Y. A top or rotation coordinate can be included
    by setting its slice to zero and absorbing its error into a.
    The centred contributions enter the budget at scale n * u^2. -/
theorem of_slices {n : ℕ} {E : Fin n → Type} [∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin n) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (F : (i : Fin n) → E i → ℂ) (Y : (i : Fin n) → E i → ℝ)
    (a : Fin n → ℝ) (K u : ℝ) (Z : ((i : Fin n) → E i) → ℂ)
    (hK : 0 ≤ K) (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i)
    (small : ∀ i, 2*100001*u+a i ≤ 1/3)
    (hm : ∀ i, Measurable (F i)) (hy : ∀ i, Measurable (Y i))
    (hn : ∀ i x, 0 ≤ Y i x) (hi : ∀ i, Integrable (fun x => exp (Y i x)) (μ i))
    (hb : ∀ i, (∫ x, exp (Y i x) ∂μ i) ≤ K) (hf : ∀ i x, ‖F i x‖ ≤ u*Y i x)
    (hz : Measurable Z)
    (hr : ∀ x, 100001 * ‖Z x - ∑ i, centre (μ i) (F i) (x i)‖ ≤
      ∑ i, a i * (Y i (x i) + K))
    (budget : (7*(∑ i, a i) + 18*(n:ℝ)*(2*100001*u)^2)*(exp K * K) ≤ 1/2) :
    1999 ≤ 2000 * (∫ x, Complex.exp (Z x) ∂Measure.pi μ).re ∧
    (∫ x, ‖Complex.exp (Z x)‖ ∂Measure.pi μ) ≤ 2 := by
  apply core μ (fun i => centre (μ i) (F i)) (fun i x => Y i x + K) a
    (fun i => 2*100001*u+a i) (fun _ => exp K*K) Z _ hz hr
  · exact (charge_le (by positivity) (by positivity) a ha small).trans budget
  · intro i
    exact centre_bounds (μ i) (F i) (Y i) hK hu (by norm_num) (ha i) (small i)
      (hm i) (hy i) (hn i) (hi i) (hb i) (hf i)

end Centring

#print axioms scalar
#print axioms Bounds.one_mgf
#print axioms sign_mgf
#print axioms four_signs
#print axioms full_mgf
#print axioms core
#print axioms centre_bounds
#print axioms charge_le
#print axioms of_slices
end OPAC038.Torus.Iterated.PhaseSum
