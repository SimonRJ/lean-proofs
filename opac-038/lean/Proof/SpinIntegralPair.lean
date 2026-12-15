import SpinKernelPair

/-!
# Integration of a bivariate series against two differences of laws

Each block is represented by two bounded real variables on a probability
space. They may have any coupling within a block. The two blocks are
integrated against the product measure, even for a diagonal pairing.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Spin.KernelPair

variable {R D : ℝ} {c : ℕ → ℕ → ℂ}
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X X' : Ω → ℝ} {U U' : Λ → ℝ}
def deltaPow (x x' : ℝ) (i : ℕ) := (x:ℂ)^i - (x':ℂ)^i

def moments (μ : Measure Ω) (X X' : Ω → ℝ) (i : ℕ) :=
  ∫ a, deltaPow (X a) (X' a) i ∂μ

def envelope (i : ℕ) := 2 * (1/2:ℝ)^i

theorem envelope_pos : 0 ≤ envelope := by
  intro i
  change 0 ≤ 2 * (1/2:ℝ)^i
  positivity

theorem envelope_sum : Summable envelope :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 2

@[simp] theorem deltaZero (x x' : ℝ) : deltaPow x x' 0 = 0 := by simp [deltaPow]

theorem deltaBound {x x' : ℝ} (hx : |x| ≤ R) (hx' : |x'| ≤ R) (i : ℕ) :
    ‖deltaPow x x' i‖ ≤ 2 * R^i := by
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    two_mul]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hx' _)

theorem deltaMass (hr : 0 < R) {x x' : ℝ} (hx : |x| ≤ R) (hx' : |x'| ≤ R) (i : ℕ) :
    mass R (deltaPow x x') i ≤ envelope i := by
  rw [mass,envelope,div_le_iff₀ (by positivity),mul_assoc,← mul_pow,one_div,
    inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact deltaBound hx hx' i

omit [IsProbabilityMeasure μ] in
theorem moments_zero (μ : Measure Ω) (X X' : Ω → ℝ) :
    moments μ X X' 0 = 0 := by simp [moments]

theorem moments_summable (hr : 0 < R)
    (hx : ∀ᵐ x ∂μ, |X x| ≤ R ∧ |X' x| ≤ R) :
    Summable (mass R (moments μ X X')) := by
  apply mass_summable hr (M:=2)
  intro i
  have b : ∀ᵐ x ∂μ, ‖deltaPow (X x) (X' x) i‖ ≤ 2*R^i :=
    hx.mono fun _ h => deltaBound h.1 h.2 i
  simpa [moments] using norm_integral_le_of_norm_le_const b

def contrast (K : ℝ → ℝ → ℂ) (x x' y y' : ℝ) :=
  (K x y - K x' y) - (K x y' - K x' y')

def Represents (R : ℝ) (K : ℝ → ℝ → ℂ) (c : ℕ → ℕ → ℂ) : Prop :=
  ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
    HasSum (fun ij : ℕ × ℕ => c ij.1 ij.2 * (x:ℂ)^ij.1 * (y:ℂ)^ij.2) (K x y)

variable {K : ℝ → ℝ → ℂ}

theorem contrast_series (h : Represents R K c) {x x' y y' : ℝ}
    (hx : |x| ≤ R) (hx' : |x'| ≤ R) (hy : |y| ≤ R) (hy' : |y'| ≤ R) :
    HasSum (term c (deltaPow x x') (deltaPow y y')) (contrast K x x' y y') := by
  have a := ((h _ _ hx hy).sub (h _ _ hx' hy)).sub ((h _ _ hx hy').sub (h _ _ hx' hy'))
  apply a.congr_fun
  intro ij
  simp only [term,deltaPow]
  ring

def sample (K : ℝ → ℝ → ℂ) (X X' : Ω → ℝ) (U U' : Λ → ℝ) (z : Ω × Λ) :=
  contrast K (X z.1) (X' z.1) (U z.2) (U' z.2)

theorem direct_integral (hr : 0 < R) (hd : 0 ≤ D)
    (hx : ∀ᵐ x ∂μ, |X x| ≤ R ∧ |X' x| ≤ R)
    (hu : ∀ᵐ y ∂ν, |U y| ≤ R ∧ |U' y| ≤ R)
    (mx : Measurable X) (mx' : Measurable X') (mu : Measurable U) (mu' : Measurable U')
    (hc : ∀ i j, 0 < i → 0 < j → ‖c i j‖ ≤ D/(4*R)^(i+j))
    (h : Represents R K c) :
    Integrable (sample K X X' U U') (μ.prod ν) ∧
    HasSum (term c (moments μ X X') (moments ν U U'))
      (∫ z, sample K X X' U U' z ∂μ.prod ν) := by
  let G := fun ij : ℕ × ℕ => fun z : Ω × Λ =>
    term c (deltaPow (X z.1) (X' z.1)) (deltaPow (U z.2) (U' z.2)) ij
  let g := fun ij : ℕ × ℕ => D/4 * (envelope ij.1 * envelope ij.2)
  have sg : Summable g :=
    (envelope_sum.mul_of_nonneg envelope_sum envelope_pos envelope_pos).mul_left _
  have m (ij) : AEStronglyMeasurable (G ij) (μ.prod ν) := by
    have m₁ : Measurable (fun z : Ω × Λ => (X z.1:ℂ)) :=
      (mx.comp measurable_fst).complex_ofReal
    have m₂ : Measurable (fun z : Ω × Λ => (X' z.1:ℂ)) :=
      (mx'.comp measurable_fst).complex_ofReal
    have m₃ : Measurable (fun z : Ω × Λ => (U z.2:ℂ)) :=
      (mu.comp measurable_snd).complex_ofReal
    have m₄ : Measurable (fun z : Ω × Λ => (U' z.2:ℂ)) :=
      (mu'.comp measurable_snd).complex_ofReal
    exact ((measurable_const.mul
      ((m₁.pow_const ij.1).sub (m₂.pow_const ij.1))).mul
      ((m₃.pow_const ij.2).sub (m₄.pow_const ij.2))).aestronglyMeasurable
  have setX : ∀ᵐ z ∂μ.prod ν, |X z.1| ≤ R ∧ |X' z.1| ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae hx
  have setU : ∀ᵐ z ∂μ.prod ν, |U z.2| ≤ R ∧ |U' z.2| ≤ R :=
    Measure.quasiMeasurePreserving_snd.ae hu
  have b : ∀ᵐ z ∂μ.prod ν, ∀ ij, ‖G ij z‖ ≤ g ij := by
    filter_upwards [setX,setU] with z x y ij
    exact (term_bound hr hd (deltaZero _ _) (deltaZero _ _) hc ij).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (deltaMass hr x.1 x.2 _) (deltaMass hr y.1 y.2 _)
          (mass_nonneg hr _ _) (envelope_pos _)) (by positivity))
  have lim : ∀ᵐ z ∂μ.prod ν,
      HasSum (fun ij => G ij z) (sample K X X' U U' z) := by
    filter_upwards [setX,setU] with z x y
    exact contrast_series h x.1 x.2 y.1 y.2
  have ms : AEStronglyMeasurable (sample K X X' U U') (μ.prod ν) :=
    aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset (ℕ × ℕ)))
      (f:=fun s z => ∑ ij ∈ s, G ij z) (fun s => s.aestronglyMeasurable_sum fun ij _ => m ij) lim
  constructor
  · apply (integrable_const (∑' ij, g ij)).mono' ms
    filter_upwards [b,lim] with z bz lz
    have sn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bz sg
    rw [← lz.tsum_eq]
    exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum bz sg)
  · have arg := hasSum_integral_of_dominated_convergence (fun ij _ => g ij) m
      (fun ij => b.mono fun _ hz => hz ij) (ae_of_all _ fun _ => sg)
      (integrable_const _) lim
    apply arg.congr_fun
    intro ij
    let f := fun x => deltaPow (X x) (X' x) ij.1
    let t := fun y => deltaPow (U y) (U' y) ij.2
    change c ij.1 ij.2 * (∫ x, f x ∂μ) * (∫ y, t y ∂ν) =
      ∫ z, c ij.1 ij.2 * f z.1 * t z.2 ∂μ.prod ν
    rw [← integral_const_mul (c ij.1 ij.2) f]
    exact (integral_prod_mul (fun x => c ij.1 ij.2 * f x) t).symm

theorem integral_bound (hr : 0 < R) (hd : 0 ≤ D)
    (hx : ∀ᵐ x ∂μ, |X x| ≤ R ∧ |X' x| ≤ R)
    (hu : ∀ᵐ y ∂ν, |U y| ≤ R ∧ |U' y| ≤ R)
    (mx : Measurable X) (mx' : Measurable X') (mu : Measurable U) (mu' : Measurable U')
    (hc : ∀ i j, 0 < i → 0 < j → ‖c i j‖ ≤ D/(4*R)^(i+j))
    (h : Represents R K c) :
    ‖∫ z, sample K X X' U U' z ∂μ.prod ν‖ ≤
      D/4 * (Y R (moments μ X X') * Y R (moments ν U U')) := by
  rw [← (direct_integral hr hd hx hu mx mx' mu mu' hc h).2.tsum_eq]
  exact (bound hr hd (moments_zero _ _ _) (moments_zero _ _ _)
    (moments_summable hr hx) (moments_summable hr hu) hc).2

#print axioms direct_integral
#print axioms integral_bound
end OPAC038.Torus.Iterated.Fitted.Spin.KernelPair
