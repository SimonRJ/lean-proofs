import CoupledSecant
import TransportReality

/-! Reflection of the actual finite-source gradient on the logarithm branches. -/
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate Classical
namespace OPAC038.Coupled.FiniteSource
open Reality
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
variable {R : ℝ} {s : FiniteSource ι κ} {laws : ι → Measure ℂ}

structure Branches (s : FiniteSource ι κ) (R : ℝ) : Prop where
  cross : ∀ i j, i < j → ∀ x y : ℂ, ‖x‖ ≤ 16*R+1 → ‖y‖ ≤ 16*R+1 →
    let h := (s.depth i : ℂ) - (s.depth j : ℂ)
    ((1 - Complex.exp (h + Complex.I *
        ((s.width j : ℂ) * y - (s.width i : ℂ) * x))) / (1 - Complex.exp h)).arg ≠ Real.pi
  sine : ∀ i, ∀ x y : ℂ, ‖x‖ ≤ 16*R+1 → ‖y‖ ≤ 16*R+1 →
     let t := (s.width i : ℂ) * (x-y) / 2
     t ≠ 0 → (Complex.sin t / t).arg ≠ Real.pi

omit [Fintype ι] [Fintype κ] in
theorem cross_mirror (b : s.Branches R) {i j : ι} (h : i < j)
    {x y : ℂ} (hx : ‖x‖ ≤ 16*R+1) (hy : ‖y‖ ≤ 16*R+1) :
    s.crossLog i j (mirror x) (mirror y) = conj (s.crossLog i j x y) := by
  unfold crossLog
  dsimp only
  rw [← Complex.log_conj _ (b.cross i j h x y hx hy)]
  simp only [map_div₀,map_sub,map_one,map_add,map_mul,Complex.conj_I,
      Complex.conj_ofReal,← Complex.exp_conj,mirror]
  congr 5
  ring

omit [Fintype ι] [Fintype κ] in
theorem sine_mirror (b : s.Branches R) (i : ι)
    {x y : ℂ} (hx : ‖x‖ ≤ 16*R+1) (hy : ‖y‖ ≤ 16*R+1) :
    s.sineLog i (mirror x) (mirror y) = conj (s.sineLog i x y) := by
  let t := (s.width i : ℂ) * (x-y) / 2
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  have m : (s.width i : ℂ) * (mirror x - mirror y) / 2 = -conj t := by
    simp only [mirror,t,map_div₀,map_mul,map_sub,Complex.conj_ofReal,h2]
    ring
  change (if (s.width i : ℂ) * (mirror x - mirror y) / 2 = 0 then (0:ℂ)
    else Complex.log (Complex.sin ((s.width i : ℂ) * (mirror x - mirror y) / 2) /
      ((s.width i : ℂ) * (mirror x - mirror y) / 2))) =
    conj (if t = 0 then 0 else Complex.log (Complex.sin t / t))
  rw [m]
  by_cases h : t = 0
  · simp [h]
  have ne : -conj t ≠ 0 := by simpa using h
  rw [if_neg ne,if_neg h,Complex.sin_neg,neg_div_neg_eq,Complex.sin_conj,
    ← map_div₀,Complex.log_conj _ (b.sine i x y hx hy h)]


omit [Fintype ι] [Fintype κ] in
theorem pair_mirror (b : s.Branches R) (hr : 1 ≤ R) (i j : ι)
    {x y : ℂ} (hx : ‖x‖ ≤ 16*R+1) (hy : ‖y‖ ≤ 16*R+1) :
    s.pairKernel i j (mirror x) (mirror y) = conj (s.pairKernel i j x y) := by
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  have h0 : ‖(0:ℂ)‖ ≤ 16*R+1 := by rw [norm_zero]; linarith
  unfold pairKernel
  by_cases e : i = j
  · have r0 := sine_mirror b i h0 hy
    rw [mirror_zero] at r0
    rw [if_pos e,if_pos e,sine_mirror b i hx hy,r0]
    split <;> simp [mirror,h2]
  · have orients (w : ℂ) (hw : ‖w‖ ≤ 16*R+1) :
        s.oriented i j (mirror w) (mirror y) = conj (s.oriented i j w y) := by
      unfold oriented
      split
      · exact cross_mirror b (by assumption) hw hy
      · exact cross_mirror b (by exact lt_of_le_of_ne (le_of_not_gt (by assumption)) (Ne.symm e)) hy hw
    have r0 := orients 0 h0
    rw [mirror_zero] at r0
    rw [if_neg e,if_neg e,orients x hx,r0]
    simp

omit [Fintype κ] [LinearOrder ι] in
theorem A_mirror (s : FiniteSource ι κ) (k : κ) (i : ι) (z : ℂ) :
    s.A k i (mirror z) = conj (s.A k i z) := by
  have weight_conj (j : ι) : conj (s.weight k j) = s.weight k j := by
    simp [weight,← Complex.exp_conj]
  unfold A
  simp only [map_mul,map_div₀,map_sub,map_sum,weight_conj,map_one,← Complex.exp_conj,
    Complex.conj_I,map_natCast,Complex.conj_ofReal,mirror]
  congr 3
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem node_mirror {u : ι → Disk R} (r : Symmetric u) (j : ι)
    {z : ℂ} (hz : ‖z‖ ≤ 16*R) :
    node u j (mirror z) = mirror (node u j z) := by
  unfold node
  rw [r j z hz]
  simp only [mirror,map_add]
  ring

omit [Fintype κ] [LinearOrder ι] in
theorem P_real (s : FiniteSource ι κ)
    (hr : 1 ≤ R) (hs : ∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ R)
    (m : ∀ i, MeasurePreserving mirror (laws i) (laws i))
    {u : ι → Disk R} (r : Symmetric u) (k : κ) :
    s.P laws u k = conj (s.P laws u k) := by
  rw [P,map_add,map_one,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => rw [← (m j).integral_comp mirror_emb (fun y => s.A k j (node u j y))]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [hs j] with y hy
  rw [node_mirror r j (by linarith),A_mirror]

/-- The reflection assumption of Reality.reflected_solution follows
for the finite analytic gradient. The two principal branches are explicit. -/
theorem gradient_reflects (b : s.Branches R)
    (hr : 1 ≤ R) (hs : ∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ R)
    (m : ∀ i, MeasurePreserving mirror (laws i) (laws i)) :
    Reflects (s.gradient laws : Gradient ι R) := by
  intro u _ bu r i z hz
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  unfold gradient
  rw [map_add,map_add,map_sum,map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [mirror,h2]
  · apply Finset.sum_congr rfl
    intro k _
    rw [num,A_mirror,map_div₀,← s.P_real hr hs m r k]
    simp [num]
  · apply Finset.sum_congr rfl
    intro j _
    conv_lhs => rw [← (m j).integral_comp mirror_emb
      (fun y => s.pairKernel i j (mirror z) (node u j y))]
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [hs j] with y hy
    rw [node_mirror r j (by linarith)]
    exact pair_mirror b hr i j hz ((norm_add_le _ _).trans
      (by linarith [Coupled.size bu j y]))


/-- From the concrete finite gradient bounds to an analytic displacement,
the affine variation with imaginary slope, and a centred family of norm
at most 1/4. The widths used for centring are in physical units. -/
theorem transport_centred [∀ i, IsProbabilityMeasure (laws i)]
    {a q : ι → ℝ} {k : ι → ι → ℝ}
    (d : s.Bounds laws R a q k) (b : s.Branches R)
    (m : ∀ i, MeasurePreserving mirror (laws i) (laws i))
    (ht : 0 < s.width s.top) (hs : ∀ l, s.width s.top ≤ s.width l) :
    ∃ u ∈ analyticSet ι R, ‖u‖ ≤ 1/8 ∧ Symmetric u ∧
      iterate laws s.top (s.gradient laws) u = u ∧
      (∀ l, 3 * ‖u l‖ ≤ 4 * (a l + 2*(1/16)*q l)) ∧
      (∫ z, ext (u s.top) z ∂laws s.top) = 0 ∧
      (∀ l, ∃ d t : ℂ, (l ≠ s.top → t = 0) ∧ t.re = 0 ∧ ∀ x : ℂ, ‖x‖ ≤ 16*R →
          -(x+ext (u l) x)^2/2 + s.gradient laws u l (x+ext (u l) x) + x^2/2 +
             2*J (laws l) (ext (u l)) x = d + t*x) ∧
      centred s.width s.top u ∈ analyticSet ι R ∧
      ‖centred s.width s.top u‖ ≤ 1/4 ∧ Symmetric (centred s.width s.top u) ∧
      ext (centred s.width s.top u s.top) 0 = 0 := by
  obtain ⟨u,hu,bu,ru,fix,sz,mean,aff,_⟩ := reflected_solution d.toKernels.toData m
    (gradient_reflects b d.radius d.supp m) s.top (A:=1/16) (by norm_num) le_rfl d.small
  have e : ‖u‖ ≤ 1/8 := by linarith
  exact ⟨u,hu,e,ru,fix,sz,mean,aff,centred_bounds d.radius ht hs hu e ru⟩

#print axioms cross_mirror
#print axioms sine_mirror
#print axioms gradient_reflects
#print axioms transport_centred

end OPAC038.Coupled.FiniteSource
