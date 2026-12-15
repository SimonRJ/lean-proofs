import CoupledSecant

/-!
# Uniform control of every normalized deformed power sum

The lower bounds here use only the aligned positive radii. Both
the profile and all angular displacements are absent from the final
scalar hypotheses except for the highest active frequency.
-/
noncomputable section
open MeasureTheory Finset Real
open scoped Classical
namespace OPAC038.Coupled.FiniteSource
variable {ι κ : Type} [Fintype ι] [LinearOrder ι]
variable (s : FiniteSource ι κ)

def realWeight (k : κ) (j : ι) : ℝ :=
  (s.size j : ℝ) * Real.exp (- (s.frequency k : ℝ) * s.depth j)

def aligned (k : κ) : ℝ := ∑ j, s.realWeight k j

def previous (j : ι) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g => g < j), (s.size g : ℝ)

def amplitude (R : ℝ) (j : ι) := |s.width j| * (R + 1)

def allowed (R : ℝ) (j : ι) : ℝ :=
  12 * s.amplitude R j / s.depth j * ((s.size j : ℝ) / s.previous j)

omit [LinearOrder ι] [Fintype ι] in
theorem weight_real (k : κ) (j : ι) :
    s.weight k j = (s.realWeight k j : ℂ) := by
  unfold weight realWeight
  push_cast
  rfl

omit [LinearOrder ι] [Fintype ι] in
theorem weight_nonneg (k : κ) (j : ι) : 0 ≤ s.realWeight k j := by
  unfold realWeight
  positivity

omit [LinearOrder ι] in
theorem aligned_nonneg (k : κ) : 0 ≤ s.aligned k :=
  Finset.sum_nonneg (fun j _ => s.weight_nonneg k j)

omit [LinearOrder ι] in
theorem aligned_single (k : κ) (j : ι) : s.realWeight k j ≤ s.aligned k :=
  Finset.single_le_sum (f:=s.realWeight k) (fun j _ => s.weight_nonneg k j)
    (Finset.mem_univ j)

omit [LinearOrder ι] in
theorem real_traceCost (R : ℝ) (k : κ) (j : ι) :
    s.traceCost R k j = s.realWeight k j / s.aligned k *
       (3 * (Real.exp (s.frequency k * s.amplitude R j) - 1)) := by
  have eq : (∑ i, s.weight k i) = (s.aligned k : ℂ) := by
    simp only [weight_real,aligned,Complex.ofReal_sum]
  rw [traceCost,eq,weight_real,← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (s.weight_nonneg k j) (s.aligned_nonneg k))]
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,amplitude,mul_assoc]

theorem exp_minus_one_le (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at b
  linarith only [b]

theorem one_quarter {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/24) :
    3 * (Real.exp x - 1) ≤ 1/4 := by
  have h := Real.exp_bound_div_one_sub_of_interval hx (by linarith)
  have a : (1:ℝ)/(1-x) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < (1:ℝ)-x)]
    linarith
  linarith only [hs,exp_minus_one_le x,mul_le_mul_of_nonneg_left (h.trans a) hx]

/-- Uniform on all frequencies. The growth in the complex angle
    is absorbed by the decay at a quarter of the block depth. -/
theorem scalar_tail {f d t : ℝ} (hf : 0 ≤ f) (hd : 0 < d)
    (ht : 0 ≤ t) (hs : t ≤ d/4) :
    Real.exp (-f * (d/2)) * (3 * (Real.exp (f*t) - 1)) ≤ 12*t/d := by
  have lin := mul_le_mul_of_nonneg_left (exp_minus_one_le (f*t))
    (Real.exp_pos (-f * (d/2))).le
  have shift : -f * (d/2) + f*t ≤ -(f*d/4) := by
    linarith only [mul_le_mul_of_nonneg_left hs hf]
  have cap : (f*d/4) * Real.exp (-(f*d/4)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),one_mul]
    linarith only [Real.add_one_le_exp (f*d/4)]
  calc
    _ ≤ 3 * (f*t) * Real.exp (-f*(d/2) + f*t) := by
      rw [Real.exp_add]
      linarith only [lin]
    _ ≤ 3 * (f*t) * Real.exp (-(f*d/4)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr shift) (by positivity)
    _ ≤ 12*t/d := by
      rw [le_div_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_left cap ht]

theorem aligned_earlier (p : κ) (j : ι)
    (sep : ∀ g, g < j → s.depth g ≤ s.depth j / 2) :
    s.previous j * Real.exp (-(s.frequency p : ℝ) * (s.depth j / 2)) ≤ s.aligned p := by
  unfold previous aligned
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun g => g < j) Finset.univ)
    (f := s.realWeight p) (fun l _ _ => s.weight_nonneg p l))
  apply Finset.sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sep l (Finset.mem_filter.mp hl).2)
      (neg_nonpos.mpr (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)

theorem ratio_earlier (p : κ) (j : ι) (hp : 0 < s.previous j)
    (sep : ∀ g, g < j → s.depth g ≤ s.depth j / 2) :
    s.realWeight p j / s.aligned p ≤
      (s.size j : ℝ) / s.previous j * Real.exp (-(s.frequency p : ℝ)*(s.depth j/2)) := by
  have h := s.aligned_earlier p j sep
  refine (div_le_div₀ (s.weight_nonneg p j) le_rfl
    (mul_pos hp (Real.exp_pos _)) h).trans_eq ?_
  unfold realWeight
  rw [mul_div_mul_comm,← Real.exp_sub]
  congr 2
  ring

variable {R : ℝ}

omit [LinearOrder ι] [Fintype ι] in
theorem amplitude_nonneg (hr : 0 ≤ R) (j : ι) : 0 ≤ s.amplitude R j := by
  unfold amplitude
  positivity

theorem trace_later (hr : 0 ≤ R) (p : κ) (j : ι)
    (hp : 0 < s.previous j) (hd : 0 < s.depth j)
    (sep : ∀ g, g < j → s.depth g ≤ s.depth j / 2)
    (width : s.amplitude R j ≤ s.depth j/4) :
    s.traceCost R p j ≤ s.allowed R j := by
  rw [real_traceCost,allowed]
  have hf : 0 ≤ (s.frequency p : ℝ) := Nat.cast_nonneg _
  have a := s.amplitude_nonneg hr j
  have b : 0 ≤ 3 * (Real.exp (s.frequency p * s.amplitude R j) - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hf a)))
  refine (mul_le_mul_of_nonneg_right (s.ratio_earlier p j hp sep) b).trans ?_
  rw [mul_assoc, mul_comm (12 * _ / _)]
  exact mul_le_mul_of_nonneg_left (scalar_tail hf hd a width)
    (div_nonneg (Nat.cast_nonneg _) hp.le)

omit [LinearOrder ι] in
theorem aligned_top (p : κ) (hd : s.depth s.top = 0) :
    (s.size s.top : ℝ) ≤ s.aligned p := by
  simpa [realWeight,hd] using s.aligned_single p s.top

omit [LinearOrder ι] in
theorem trace_top (hr : 0 ≤ R) (p : κ) (hd : s.depth s.top = 0)
    (hp : 0 < s.size s.top)
    (width : (s.frequency p : ℝ) * s.amplitude R s.top ≤ 1/24) :
    s.traceCost R p s.top ≤ 1/4 := by
  rw [real_traceCost]
  have hf := mul_nonneg (Nat.cast_nonneg (s.frequency p)) (s.amplitude_nonneg hr s.top)
  have hpos : (0:ℝ) < s.aligned p :=
    lt_of_lt_of_le (by exact_mod_cast hp) (s.aligned_top p hd)
  have ratio : s.realWeight p s.top / s.aligned p ≤ 1 :=
    (div_le_one hpos).mpr (s.aligned_single p s.top)
  have b : 0 ≤ 3 * (Real.exp (s.frequency p * s.amplitude R s.top) - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hf))
  exact (mul_le_mul_of_nonneg_right ratio b).trans
    ((one_mul _).le.trans (one_quarter hf width))


/-- Scalar assumptions on lengths, widths, depths and active frequencies.
    In particular there is no hypothesis on a deformed trace. -/
structure Hierarchy (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  topZero : s.depth s.top = 0
  topPos : 0 < s.size s.top
  topWidth : ∀ p, (s.frequency p : ℝ) * s.amplitude R s.top ≤ 1/24
  before : ∀ j, j ≠ s.top → 0 < s.previous j
  depth : ∀ j, j ≠ s.top → 0 < s.depth j
  separated : ∀ j, j ≠ s.top → ∀ g, g < j → s.depth g ≤ s.depth j/2
  widths : ∀ j, j ≠ s.top → s.amplitude R j ≤ s.depth j/4
  budget : ∑ j ∈ Finset.univ.erase s.top, s.allowed R j ≤ 1/4

variable {s}

theorem Hierarchy.trace (h : s.Hierarchy R) (p : κ) : ∑ j, s.traceCost R p j ≤ 1/2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.top)]
  have a := s.trace_top h.nonneg p h.topZero h.topPos (h.topWidth p)
  have b : ∑ j ∈ Finset.univ.erase s.top, s.traceCost R p j ≤ 1/4 := by
    refine (Finset.sum_le_sum ?_).trans h.budget
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    exact s.trace_later h.nonneg p j (h.before j ne) (h.depth j ne) (h.separated j ne) (h.widths j ne)
  linarith only [a,b]

variable (laws : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)]

theorem Hierarchy.uniform (h : s.Hierarchy R) (supp : ∀ j, ∀ᵐ y ∂laws j, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (p : κ) : ‖s.P laws u p - 1‖ ≤ 1/2 :=
  (s.trace_bound laws supp u bu p).trans (h.trace p)

theorem Hierarchy.re_lower (h : s.Hierarchy R) (supp : ∀ j, ∀ᵐ y ∂laws j, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (p : κ) : 1/2 ≤ (s.P laws u p).re := by
  have a := (abs_le.mp ((Complex.abs_re_le_norm _).trans (h.uniform laws supp u bu p))).1
  rw [Complex.sub_re,Complex.one_re] at a
  linarith only [a]

theorem Hierarchy.lower (h : s.Hierarchy R) (supp : ∀ j, ∀ᵐ y ∂laws j, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (p : κ) : 1/2 ≤ ‖s.P laws u p‖ :=
  (h.re_lower laws supp u bu p).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem Hierarchy.slit (h : s.Hierarchy R) (supp : ∀ j, ∀ᵐ y ∂laws j, ‖y‖ ≤ R)
    (u : ι → Disk R) (bu : ‖u‖ ≤ 1/8) (p : κ) : s.P laws u p ∈ Complex.slitPlane :=
  Or.inl (lt_of_lt_of_le (by norm_num) (h.re_lower laws supp u bu p))


/-- A simpler sufficient condition with one common bound W for the
    full rank. Widths may grow in proportion to all earlier ranks.
    This removes both the rank-dependent sum and the per-block cost test. -/
theorem hierarchy_of_rank {W F : ℝ}
    (hr : 0 ≤ R) (ht : s.depth s.top = 0) (hp : 0 < s.size s.top)
    (first : ∀ j, s.top ≤ j)
    (freq : ∀ p, (s.frequency p : ℝ) ≤ F)
    (short : F * s.amplitude R s.top ≤ 1/24)
    (rank : ∑ j, (s.size j : ℝ) ≤ W)
    (hd : ∀ j, j ≠ s.top → 0 < s.depth j)
    (sep : ∀ j, j ≠ s.top → ∀ g, g < j → s.depth g ≤ s.depth j/2)
    (scale : ∀ j, j ≠ s.top → s.amplitude R j ≤ s.depth j * s.previous j / (48*W)) :
    s.Hierarchy R := by
  have htop : 0 < (s.size s.top : ℝ) := by exact_mod_cast hp
  have hw : 0 < W := htop.trans_le ((Finset.single_le_sum
    (f := fun j => (s.size j : ℝ)) (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ s.top)).trans rank)
  have bef : ∀ j, j ≠ s.top → 0 < s.previous j := by
    intro j hj
    exact htop.trans_le (Finset.single_le_sum
      (f := fun j => (s.size j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s.top,lt_of_le_of_ne (first j) (Ne.symm hj)⟩))
  refine ⟨hr,ht,hp,fun p => (mul_le_mul_of_nonneg_right (freq p)
      (s.amplitude_nonneg hr s.top)).trans short,bef,hd,sep,?_,?_⟩
  · intro j hj
    have r : s.previous j ≤ W := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun g => g < j) Finset.univ)
      (f := fun j => (s.size j : ℝ)) (fun l _ _ => Nat.cast_nonneg _)).trans rank
    refine (scale j hj).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < 48*W)]
    linarith only [mul_le_mul_of_nonneg_left r (hd j hj).le,mul_pos (hd j hj) hw]
  · have re : ∑ j ∈ Finset.univ.erase s.top, (s.size j : ℝ) ≤ W :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset s.top Finset.univ)
        (f := fun j => (s.size j : ℝ)) (fun l _ _ => Nat.cast_nonneg _)).trans rank
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase s.top, (s.size j : ℝ) / (4*W) := by
        apply Finset.sum_le_sum
        intro j hj
        have ne := (Finset.mem_erase.mp hj).1
        have d := hd j ne
        have b := bef j ne
        unfold allowed
        refine (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (scale j ne)
            (by norm_num : (0:ℝ) ≤ 12)) d.le)
          (div_nonneg (Nat.cast_nonneg (s.size j)) b.le)).trans_eq ?_
        field_simp
        <;> ring
      _ ≤ 1/4 := by
        rw [← Finset.sum_div,div_le_iff₀ (by positivity : 0 < 4*W)]
        linarith only [re]


open Metric

/- Assemble the hypotheses of the exact finite transport theorem
    using the scalar depth hierarchy to verify its trace condition. -/
omit [∀ i, IsProbabilityMeasure (laws i)] in
theorem Hierarchy.toBounds [Fintype κ] (h : s.Hierarchy R)
    {a q : ι → ℝ} {k : ι → ι → ℝ}
    (radius : 1 ≤ R)
    (supp : ∀ j, ∀ᵐ y ∂laws j, ‖y‖ ≤ R)
    (gap : ∀ l, 0 ≤ q l ∧ q l ≤ 1/4)
    (small : ∀ l, a l ≤ 1/16)
    (pos : ∀ l j, 0 ≤ k l j)
    (rows : ∀ l, ∑ j, k l j ≤ 1/4)
    (offdiag : ∀ l, ∑ j ∈ @Finset.erase ι (fun a b => Classical.propDecidable (a=b)) Finset.univ l, k l j ≤ 8 * q l)
    (base : ∀ l z, ‖z‖ ≤ 40*R → ‖s.gradient laws (0 : ι → Disk R) l z‖ ≤ 4*a l)
    (analytic : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 → ∀ l,
    DiffContOnCl ℂ (s.gradient laws u l) (ball 0 (40*R)))
    (kernels : ∀ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 →
    ∀ v ∈ analyticSet ι R, ‖v‖ ≤ 1/8 → ∀ l z, ‖z‖ ≤ 40*R → ∀ j,
      DiffContOnCl ℂ (s.secant laws u v l z j) (ball 0 (40*R)) ∧
      ∀ w, ‖w‖ ≤ 40*R → ‖s.secant laws u v l z j w‖ ≤ k l j) :
    s.Bounds laws R a q k :=
  ⟨radius,supp,gap,small,pos,rows,offdiag,base,h.trace,analytic,kernels⟩

#print axioms hierarchy_of_rank
#print axioms Hierarchy.toBounds
#print axioms Hierarchy.uniform
#print axioms Hierarchy.slit
end OPAC038.Coupled.FiniteSource
