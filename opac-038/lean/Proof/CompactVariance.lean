import TailClosure

/-!
A rank-independent estimate for the compact orthogonal-polynomial kernel.
Only orthogonality and the degree filtration are required. We derive the
three-term cancellation, and bound the remaining coefficient by the support
radius. The variance identity for a joint density is a separate step.
-/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Compact

/-- The projection has rank n+1. The next polynomial is included to
evaluate its commutator with multiplication by the coordinate. -/
structure Frame (μ : Measure ℝ) (D : ℝ) (n : ℕ) where
  pos : 0 ≤ D
  support : ∀ᵐ x ∂μ, |x| ≤ D
  P : ℕ → ℝ → ℝ
  cont : ∀ i, Continuous (P i)
  orth : ∀ i j, i ≤ n+1 → j ≤ n+1 →
    (∫ x, P i x * P j x ∂μ) = if i = j then 1 else 0
  step : ∀ i, i ≤ n → ∃ c : ℕ → ℝ, ∀ x,
    x * P i x = ∑ j ∈ range (i+2), c j * P j x

namespace Frame
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ} (B : Frame μ D n)

theorem compact_integrable {f : ℝ → ℝ} (h : Continuous f)
    (hs : ∀ᵐ x ∂μ, |x| ≤ D) : Integrable f μ := by
  have hc : IntegrableOn f (Set.Icc (-D) D) μ :=
    h.continuousOn.integrableOn_compact isCompact_Icc
  have hm : ∀ᵐ x ∂μ, x ∈ Set.Icc (-D) D := hs.mono fun _ hx => abs_le.mp hx
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hc
  exact hc

theorem product (i j : ℕ) : Integrable (fun x => B.P i x * B.P j x) μ :=
  compact_integrable ((B.cont i).mul (B.cont j)) B.support

def coeff (i j : ℕ) := ∫ x, x * B.P i x * B.P j x ∂μ

omit [IsFiniteMeasure μ] in
theorem symmetric (i j : ℕ) : B.coeff i j = B.coeff j i := by
  unfold coeff
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by ring)

theorem coordinate {i : ℕ} (hi : i ≤ n) :
    ∃ c : ℕ → ℝ, (∀ x, x * B.P i x = ∑ k ∈ range (i+2), c k * B.P k x) ∧
      ∀ j, j ≤ n+1 → B.coeff i j = if j < i+2 then c j else 0 := by
  obtain ⟨c,hc⟩ := B.step i hi
  refine ⟨c,hc,?_⟩
  intro j hj
  have eq (x : ℝ) : x * B.P i x * B.P j x =
      ∑ k ∈ range (i+2), c k * (B.P k x * B.P j x) := by
    rw [hc,Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    ring
  unfold coeff
  simp_rw [eq]
  rw [integral_finset_sum _ (fun k _ => (B.product k j).const_mul (c k))]
  calc
    _ = ∑ k ∈ range (i+2), (if k = j then c k else (0:ℝ)) := by
      apply sum_congr rfl
      intro k hk
      rw [integral_const_mul, B.orth k j (by have := mem_range.mp hk; omega) hj]
      split <;> simp
    _ = _ := by simp

theorem distant {i j : ℕ} (hj : j ≤ n+1) (sep : i+2 ≤ j) :
    B.coeff i j = 0 := by
  obtain ⟨_,_,e⟩ := B.coordinate (i:=i) (by omega)
  rw [e j hj, if_neg (by omega)]

theorem action {i : ℕ} (hi : i ≤ n) (x : ℝ) :
    x * B.P i x = ∑ j ∈ range (i+2), B.coeff i j * B.P j x := by
  obtain ⟨c,hc,e⟩ := B.coordinate hi
  rw [hc]
  apply sum_congr rfl
  intro j hj
  have v := mem_range.mp hj
  rw [e j (by omega), if_pos v]

def edge (k : ℕ) (x y : ℝ) :=
  B.coeff k (k-1) * (B.P k x * B.P (k-1) y - B.P (k-1) x * B.P k y)

theorem telescope {i : ℕ} (hi : i ≤ n) (x y : ℝ) :
    (x-y) * (B.P i x * B.P i y) = B.edge (i+1) x y - B.edge i x y := by
  rw [show (x-y) * (B.P i x * B.P i y) =
      (x * B.P i x) * B.P i y - B.P i x * (y * B.P i y) by ring,
    B.action hi x,B.action hi y]
  cases i with
  | zero =>
    simp only [sum_range_succ, sum_range_zero, zero_add, edge, Nat.add_sub_cancel,
      Nat.zero_sub, B.symmetric 1 0]
    ring
  | succ k =>
    have z (t : ℝ) : (∑ j ∈ range k, B.coeff (k+1) j * B.P j t) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [B.symmetric, B.distant (by omega) (by have := mem_range.mp hj; omega), zero_mul]
    simp only [sum_range_succ, z, edge, Nat.add_sub_cancel, B.symmetric (k+1+1) (k+1)]
    ring

def kernel (x y : ℝ) := ∑ i ∈ range (n+1), B.P i x * B.P i y

theorem christoffel_darboux (x y : ℝ) :
    (x-y) * B.kernel x y =
    B.coeff (n+1) n * (B.P (n+1) x * B.P n y - B.P n x * B.P (n+1) y) := by
  unfold kernel
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ range (n+1), (B.edge (i+1) x y - B.edge i x y) := by
      apply sum_congr rfl
      intro i hi
      exact B.telescope (by have := mem_range.mp hi; omega) x y
    _ = B.edge (n+1) x y - B.edge 0 x y := sum_range_sub (fun i => B.edge i x y) _
    _ = _ := by simp [edge]

theorem coeff_bound {i j : ℕ} (hi : i ≤ n+1) (hj : j ≤ n+1) :
    |B.coeff i j| ≤ D := by
  have aux := ((B.product i i).add (B.product j j)).const_mul (D/2)
  unfold coeff
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun _ => abs_nonneg _)) aux _)
  · simp only [Pi.add_apply,integral_const_mul]
    rw [integral_add (B.product i i) (B.product j j),B.orth i i hi hi,B.orth j j hj hj]
    simp
    linarith
  · filter_upwards [B.support] with x hx
    simp only [Pi.add_apply]
    rw [abs_mul, abs_mul]
    have e : |B.P i x| * |B.P j x| ≤
        (B.P i x * B.P i x + B.P j x * B.P j x)/2 := by
      nlinarith only [sq_nonneg (|B.P i x| - |B.P j x|),sq_abs (B.P i x),sq_abs (B.P j x)]
    calc
      _ ≤ D * (|B.P i x| * |B.P j x|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left e B.pos]

theorem wedge (x : ℝ) :
    (∫ y, (B.P (n+1) x * B.P n y - B.P n x * B.P (n+1) y)^2 ∂μ) =
      B.P (n+1) x * B.P (n+1) x + B.P n x * B.P n x := by
  let a := B.P (n+1) x
  let b := B.P n x
  have eq (y : ℝ) : (B.P (n+1) x * B.P n y - B.P n x * B.P (n+1) y)^2 =
      a^2 * (B.P n y * B.P n y) + b^2 * (B.P (n+1) y * B.P (n+1) y) -
      (2*a*b) * (B.P n y * B.P (n+1) y) := by unfold a b;ring
  have p := (B.product n n).const_mul (a^2)
  have q := (B.product (n+1) (n+1)).const_mul (b^2)
  have r := (B.product n (n+1)).const_mul (2*a*b)
  simp_rw [eq]
  rw [integral_sub (p.add'' q) r, integral_add p q,integral_const_mul,integral_const_mul,
    integral_const_mul,B.orth n n (by omega) (by omega),B.orth (n+1) (n+1) le_rfl le_rfl,
    B.orth n (n+1) (by omega) le_rfl]
  simp [a,b,sq]

theorem square_inner (x : ℝ) :
    (∫ y, ((x-y) * B.kernel x y)^2 ∂μ) =
      B.coeff (n+1) n ^2 * (B.P (n+1) x * B.P (n+1) x + B.P n x * B.P n x) := by
  simp_rw [B.christoffel_darboux,mul_pow]
  rw [integral_const_mul,B.wedge]

theorem square :
    (∫ x, ∫ y, ((x-y) * B.kernel x y)^2 ∂μ ∂μ) = 2 * B.coeff (n+1) n ^2 := by
  simp_rw [B.square_inner]
  rw [integral_const_mul,integral_add (B.product (n+1) (n+1)) (B.product n n),
    B.orth (n+1) (n+1) le_rfl le_rfl,B.orth n n (by omega) (by omega)]
  simp only [if_true]
  ring

omit [IsFiniteMeasure μ] in
theorem kernel_cont : Continuous (fun z : ℝ × ℝ => B.kernel z.1 z.2) :=
  continuous_finset_sum _ (fun i _ =>
    ((B.cont i).comp continuous_fst).mul ((B.cont i).comp continuous_snd))

def energy (f : ℝ → ℝ) (x y : ℝ) := ((f x - f y) * B.kernel x y)^2

omit [IsFiniteMeasure μ] in
theorem energy_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry (B.energy f)) :=
  (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).mul B.kernel_cont).pow 2

theorem section_integrable {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Integrable (B.energy f x) μ :=
  compact_integrable ((B.energy_cont hf).comp (continuous_const.prodMk continuous_id)) B.support

theorem section_bound {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) (x : ℝ) :
    (∫ y, B.energy f x y ∂μ) ≤
      L^2 * B.coeff (n+1) n ^2 * (B.P (n+1) x * B.P (n+1) x + B.P n x * B.P n x) := by
  rw [mul_assoc, ← B.square_inner x, ← integral_const_mul]
  apply integral_mono (B.section_integrable hf x) ((B.section_integrable continuous_id x).const_mul _)
  intro y
  have h := pow_le_pow_left₀ (abs_nonneg _) (hl x y) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  change ((f x - f y) * B.kernel x y)^2 ≤ L^2 * ((x-y) * B.kernel x y)^2
  rw [mul_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem outer_integrable {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) :
    Integrable (fun x => ∫ y, B.energy f x y ∂μ) μ := by
  have m := ((B.product (n+1) (n+1)).add (B.product n n)).const_mul
    (L^2 * B.coeff (n+1) n ^2)
  apply m.mono' ((B.energy_cont hf).stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
  refine Filter.Eventually.of_forall fun x => ?_
  have h : 0 ≤ ∫ y, B.energy f x y ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.norm_of_nonneg h]
  exact B.section_bound hf hl x

/-- Dimension-free bound on the half-integral of the squared difference
times the squared projection kernel. Both iterated integrals are finite. -/
theorem compact_variance {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) :
    (∫ x, ∫ y, B.energy f x y ∂μ ∂μ) / 2 ≤ L^2 * D^2 := by
  have m := ((B.product (n+1) (n+1)).add (B.product n n)).const_mul
    (L^2 * B.coeff (n+1) n ^2)
  have e := integral_mono (B.outer_integrable hf hl) m (B.section_bound hf hl)
  simp only [Pi.add_apply] at e
  rw [integral_const_mul,integral_add (B.product (n+1) (n+1)) (B.product n n),
    B.orth (n+1) (n+1) le_rfl le_rfl,B.orth n n (by omega) (by omega)] at e
  simp only [if_true] at e
  have b := pow_le_pow_left₀ (abs_nonneg _) (B.coeff_bound (i:=n+1) (j:=n) le_rfl (by omega)) 2
  rw [sq_abs] at b
  linarith only [e,mul_le_mul_of_nonneg_left b (sq_nonneg L)]

end Frame
end OPAC038.Compact

namespace OPAC038.Compact.Frame
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ} (B : Frame μ D n)

def gram (f : ℝ → ℝ) (i j : ℕ) := ∫ x, f x * (B.P i x * B.P j x) ∂μ

def bilinear (f g : ℝ → ℝ) (z : ℝ × ℝ) :=
  f z.1 * g z.2 * B.kernel z.1 z.2 ^ 2

omit [IsFiniteMeasure μ] in
theorem expansion (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    B.bilinear f g z =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        (f z.1 * (B.P i z.1 * B.P j z.1)) * (g z.2 * (B.P i z.2 * B.P j z.2)) := by
  unfold bilinear kernel
  rw [sq,Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem factor_integrable {f : ℝ → ℝ} (hf : Continuous f) (i j : ℕ) :
    Integrable (fun x => f x * (B.P i x * B.P j x)) μ :=
  compact_integrable (hf.mul ((B.cont i).mul (B.cont j))) B.support

theorem bilinear_integrable {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (B.bilinear f g) (μ.prod μ) := by
  rw [funext (B.expansion f g)]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    (B.factor_integrable hf i j).mul_prod (B.factor_integrable hg i j))

theorem bilinear_value {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ z, B.bilinear f g z ∂μ.prod μ) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), B.gram f i j * B.gram g i j := by
  have h (i j : ℕ) := (B.factor_integrable hf i j).mul_prod (B.factor_integrable hg i j)
  simp_rw [B.expansion f g]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => h i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => h i j)]
  apply sum_congr rfl
  intro j _
  exact integral_prod_mul (fun x => f x * (B.P i x * B.P j x))
    (fun y => g y * (B.P i y * B.P j y))

theorem diagonal {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z, B.bilinear f (fun _ => 1) z ∂μ.prod μ) =
      ∑ i ∈ range (n+1), B.gram f i i := by
  rw [B.bilinear_value hf continuous_const]
  apply sum_congr rfl
  intro i hi
  have h (j : ℕ) (hj : j ∈ range (n+1)) :
      B.gram (fun _ => 1) i j = if i = j then 1 else 0 := by
    simp only [gram, one_mul]
    exact B.orth i j (mem_range.mp hi).le (mem_range.mp hj).le
  calc
    _ = ∑ j ∈ range (n+1), (if i = j then B.gram f i j else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [h j hj]
      split <;> simp
    _ = _ := by simp [hi]

theorem gram_variance_eq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, ∫ y, B.energy f x y ∂μ ∂μ) / 2 =
    (∑ i ∈ range (n+1), B.gram (fun x => f x ^ 2) i i) -
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), B.gram f i j ^ 2 := by
  let q := fun x => f x ^ 2
  let unit := fun _ : ℝ => (1 : ℝ)
  have a := B.bilinear_integrable (hf.pow 2) (continuous_const (y:=1))
  have b := B.bilinear_integrable (continuous_const (y:=1)) (hf.pow 2)
  have c := (B.bilinear_integrable hf hf).const_mul 2
  have eq : Function.uncurry (B.energy f) = fun z : ℝ × ℝ =>
      B.bilinear q unit z + B.bilinear unit q z - 2 * B.bilinear f f z := by
    funext z
    simp only [Function.uncurry,energy,bilinear,q,unit]
    ring
  have int : Integrable (Function.uncurry (B.energy f)) (μ.prod μ) := by
    rw [eq]
    exact (a.add b).sub c
  have flip : (∫ z, B.bilinear unit q z ∂μ.prod μ) =
      ∫ z, B.bilinear q unit z ∂μ.prod μ := by
    rw [B.bilinear_value continuous_const (hf.pow 2),B.bilinear_value (hf.pow 2) continuous_const]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact mul_comm _ _
  have diag : (∫ z, B.bilinear q unit z ∂μ.prod μ) =
      ∑ i ∈ range (n+1), B.gram q i i := B.diagonal (hf.pow 2)
  have cross : (∫ z, B.bilinear f f z ∂μ.prod μ) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), B.gram f i j ^ 2 := by
    simp only [B.bilinear_value hf hf,sq]
  change (∫ x, ∫ y, Function.uncurry (B.energy f) (x,y) ∂μ ∂μ) / 2 = _
  rw [← integral_prod _ int, eq, integral_sub (a.add'' b) c, integral_add a b, integral_const_mul,
    flip, diag, cross]
  unfold q
  ring

/-- The trace difference tr G(f²) − tr G(f)² is bounded independently of
the matrix size and of the choice of compactly supported weight. -/
theorem gram_variance {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) :
    (∑ i ∈ range (n+1), B.gram (fun x => f x ^ 2) i i) -
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), B.gram f i j ^ 2) ≤ L^2 * D^2 :=
  (B.gram_variance_eq hf).symm.le.trans (B.compact_variance hf hl)

end OPAC038.Compact.Frame
