import Dominance

/-!
# Averaging later-block costs against earlier points

In one later block, d is the set of exceptional labels. Only pairs touching d
are counted. We orient each such edge from a deleted label, with the order on
Fin N breaking ties. Each link to the earlier P points can be charged at most N
times. Constants, on the other hand, are charged only to the original pairs.
-/

noncomputable section
open Finset
namespace OPAC038.Torus.Iterated.PairAverage
variable {N P : ℕ}

/-- The orientation of a changed pair, with its first endpoint deleted. -/
def hit (d : Finset (Fin N)) (i j : Fin N) : Prop :=
  i ∈ d ∧ i ≠ j ∧ (j ∉ d ∨ i < j)

instance (d : Finset (Fin N)) (i j : Fin N) : Decidable (hit d i j) := by
  unfold hit
  infer_instance

theorem reverse_excluded {d : Finset (Fin N)} {i j : Fin N} (a : hit d i j) :
    ¬hit d j i := by
  rintro ⟨hj,_,b⟩
  exact lt_asymm (a.2.2.resolve_left (not_not.mpr hj)) (b.resolve_left (not_not.mpr a.1))

theorem covers (d : Finset (Fin N)) (i j : Fin N) :
    (hit d i j ∨ hit d j i) ↔ i ≠ j ∧ (i ∈ d ∨ j ∈ d) := by
  constructor
  · rintro (h|h)
    · exact ⟨h.2.1, Or.inl h.1⟩
    · exact ⟨Ne.symm h.2.1, Or.inr h.1⟩
  · rintro ⟨hne,h⟩
    by_cases hi : i ∈ d
    · by_cases hj : j ∈ d
      · rcases lt_or_gt_of_ne hne with a | a
        · exact Or.inl ⟨hi,hne,Or.inr a⟩
        · exact Or.inr ⟨hj,Ne.symm hne,Or.inr a⟩
      · exact Or.inl ⟨hi,hne,Or.inl hj⟩
    · exact Or.inr ⟨h.resolve_left hi,Ne.symm hne,Or.inl hi⟩

/-- The sum over changed pairs counts each unordered pair exactly once when
    the input cost is symmetric, by covers and reverse_excluded. -/
def touched (d : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :=
  ∑ i, ∑ j, if hit d i j then f i j else 0

/-- Ordered edge charging. Each vertex contributes at most N copies of
    its nonnegative cost across all incident pairs. -/
theorem incidence (d : Finset (Fin N)) (B : Fin N → ℝ) (hb : ∀ i, 0 ≤ B i) :
    touched d (fun i j => B i + B j) ≤ (N : ℝ) * ∑ i, B i := by
  have split (i j : Fin N) :
      (if hit d i j then B i + B j else 0) =
      (if hit d i j then B i else 0) + (if hit d i j then B j else 0) := by
    by_cases a : hit d i j <;> simp [a]
  unfold touched
  simp only [split,sum_add_distrib]
  rw [sum_comm (f := fun i j => if hit d i j then B j else 0),
    ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _j : Fin N, B i := by
      apply sum_le_sum
      intro j _
      by_cases a : hit d i j
      · simp [a, reverse_excluded a]
      · by_cases b : hit d j i <;> simp [a,b,hb i]
    _ = _ := by simp

/-- Only the original touched pairs pay the constant. This bound allows
    arbitrary signed costs on changed pairs. -/
theorem charge (d : Finset (Fin N)) (f : Fin N → Fin N → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (B : Fin N → ℝ) (hb : ∀ i, 0 ≤ B i)
    (h : ∀ i j, hit d i j → f i j ≤ C + (B i + B j)) :
    touched d f ≤ (d.card : ℝ) * N * C + N * ∑ i, B i := by
  have aux : (∑ i : Fin N, ∑ _j : Fin N, if i ∈ d then C else 0) =
      (d.card : ℝ) * N * C := by
    rw [sum_comm]
    simp only [← sum_filter]
    simp
    ring
  refine le_trans ?_ (add_le_add (le_of_eq aux) (incidence d B hb))
  unfold touched
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases a : hit d i j
  · simpa only [if_pos a, if_pos a.1] using h i j a
  · by_cases b : i ∈ d <;> simp [a,b,hc]

/-- The term charged to the earlier links from one label. -/
def linked (s : Finset (Fin N × Fin P)) (b : Fin N → Fin P → ℝ) (i : Fin N) :=
  ∑ k, if (i,k) ∈ s then b i k else 0

theorem linked_nonneg {s : Finset (Fin N × Fin P)} {b : Fin N → Fin P → ℝ}
    (h : ∀ i k, (i,k) ∈ s → 0 ≤ b i k) (i : Fin N) : 0 ≤ linked s b i := by
  apply sum_nonneg
  intro k _
  by_cases a : (i,k) ∈ s
  · simpa [a] using h i k a
  · simp [a]

theorem sum_links (s : Finset (Fin N × Fin P)) (b : Fin N → Fin P → ℝ) :
    (∑ i, linked s b i) = ∑ p ∈ s, b p.1 p.2 := by
  unfold linked
  have e := Finset.sum_product (univ : Finset (Fin N)) (univ : Finset (Fin P))
    (fun p => if p ∈ s then b p.1 p.2 else 0)
  simpa [← sum_filter] using e.symm

/-- For one pair and every earlier anchor, f is bounded by an additive
    constant and twice the sum of the two link costs. The selected set
    supplies a nonnegative excess b above a constant A on each link. -/
theorem one_pair (hP : 0 < P) (s : Finset (Fin N × Fin P))
    (g b : Fin N → Fin P → ℝ) {A C f : ℝ}
    (off : ∀ i k, (i,k) ∉ s → g i k ≤ A)
    (onSel : ∀ i k, (i,k) ∈ s → g i k ≤ A + b i k)
    (i j : Fin N) (h : ∀ k, f ≤ C + 2 * (g i k + g j k)) :
    f ≤ C + 4 * A + (2 / (P : ℝ) * linked s b i + 2 / (P : ℝ) * linked s b j) := by
  have z (x : Fin N) (k : Fin P) :
      g x k ≤ A + (if (x,k) ∈ s then b x k else 0) := by
    by_cases a : (x,k) ∈ s
    · simpa [a] using onSel x k a
    · simpa [a] using off x k a
  have d : (∑ _k : Fin P, f) ≤ ∑ k : Fin P, ((C + 4 * A) +
      2 * (if (i,k) ∈ s then b i k else 0) + 2 * (if (j,k) ∈ s then b j k else 0)) :=
    sum_le_sum (fun k _ => by linarith only [h k,z i k,z j k])
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at d
  have p : 0 < (P : ℝ) := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ p
  unfold linked
  field_simp
  linarith only [d]

/-- Averaging over all P earlier labels gives the factor 2N/P only on
    the selected link excess. No term proportional to the total number
    of selected links is introduced for the constant. -/
theorem average (hP : 0 < P) (d : Finset (Fin N)) (s : Finset (Fin N × Fin P))
    (f : Fin N → Fin N → ℝ) (g b : Fin N → Fin P → ℝ)
    {A C : ℝ} (hc : 0 ≤ C + 4 * A)
    (hb : ∀ i k, (i,k) ∈ s → 0 ≤ b i k)
    (off : ∀ i k, (i,k) ∉ s → g i k ≤ A)
    (onSel : ∀ i k, (i,k) ∈ s → g i k ≤ A + b i k)
    (h : ∀ i j, hit d i j → ∀ k, f i j ≤ C + 2 * (g i k + g j k)) :
    touched d f ≤ (d.card : ℝ) * N * (C + 4 * A) +
      (2 * (N : ℝ) / P) * ∑ p ∈ s, b p.1 p.2 := by
  let B (i : Fin N) := 2 / (P : ℝ) * linked s b i
  have nn (i : Fin N) : 0 ≤ B i := mul_nonneg (by positivity) (linked_nonneg hb i)
  have w := charge d f hc B nn (fun i j a =>
    one_pair hP s g b off onSel i j (h i j a))
  unfold B at w
  rw [← Finset.mul_sum, sum_links] at w
  convert w using 1
  ring

/-- Specialisation for the two angular terms from the cross-pair surplus.
    In the paper S is 1/σ² and W is M/P². The coefficient tests are scalar
    bounds on v and η. The unused half of the surplus remains available for
    the loss per exceptional label. -/
theorem half_surplus (hP : 0 < P) (d : Finset (Fin N)) (s : Finset (Fin N × Fin P))
    (f : Fin N → Fin N → ℝ) (g V U : Fin N → Fin P → ℝ)
    {A C c η S W : ℝ} (hc : 0 ≤ C + 4 * A)
    (hs : 0 ≤ η * S)
    (hv : ∀ i k, (i,k) ∈ s → 0 ≤ V i k)
    (hu : ∀ i k, (i,k) ∈ s → 0 ≤ U i k)
    (off : ∀ i k, (i,k) ∉ s → g i k ≤ A)
    (onSel : ∀ i k, (i,k) ∈ s → g i k ≤ A + (V i k + η * S * U i k))
    (h : ∀ i j, hit d i j → ∀ k, f i j ≤ C + 2 * (g i k + g j k))
    (smallV : 2 * (N : ℝ) / P ≤ c / 2)
    (smallU : 2 * (N : ℝ) / P * (η * S) ≤ c / 2 * W) :
    touched d f ≤ (d.card : ℝ) * N * (C + 4 * A) +
      c / 2 * ∑ p ∈ s, (V p.1 p.2 + W * U p.1 p.2) := by
  have b := average hP d s f g (fun i k => V i k + η * S * U i k) hc
    (fun i k a => add_nonneg (hv i k a) (mul_nonneg hs (hu i k a))) off onSel h
  refine b.trans (add_le_add le_rfl ?_)
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  have a := mul_le_mul_of_nonneg_right smallV (hv p.1 p.2 hp)
  have e := mul_le_mul_of_nonneg_right smallU (hu p.1 p.2 hp)
  linarith only [a,e]


/-- The cross-pair shapes on a normalised chord x = D/d. -/
def V (x : ℝ) := Real.log (1 + x ^ 2)
def U (x : ℝ) := min 1 (x ^ 2)

theorem link_log {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < η) :
    Real.log (1 + x * y) ≤ 1 / (4 * η) + (V x + η * y ^ 2 * U x) := by
  have quad {v : ℝ} (hv : 0 ≤ v) :
      Real.log (1 + v) ≤ 1 / (4 * η) + η * v ^ 2 := by
    have u : v - η * v ^ 2 ≤ 1 / (4 * η) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (2 * η * v - 1)]
    linarith only [u, Real.log_le_sub_one_of_pos (show 0 < 1 + v by positivity)]
  unfold V U
  by_cases a : x ≤ 1
  · rw [min_eq_right (show x ^ 2 ≤ 1 by nlinarith [mul_nonneg hx (sub_nonneg.mpr a)])]
    have z : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    linarith only [z, quad (mul_nonneg hx hy)]
  · have h1 : x ≤ x ^ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr (le_of_not_ge a))]
    have h2 : 1 ≤ x ^ 2 := (le_of_not_ge a).trans h1
    rw [min_eq_left h2]
    have h : 1 + x * y ≤ (1 + x ^ 2) * (1 + y) := by
      nlinarith only [mul_le_mul_of_nonneg_right h1 hy, hy, sq_nonneg x]
    have m := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity)] at m
    linarith only [m, quad hy]

theorem triangle_log {x u v y : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (ht : x ≤ u + v) :
    Real.log (1 + x * y) ≤ Real.log (1 + u * y) + Real.log (1 + v * y) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right ht hy,
    mul_nonneg (mul_nonneg hu hy) (mul_nonneg hv hy)]

/-- With the distance functions divided by the block depth d, use y = 1/σ
    and B a bound on D/τ for unselected connections. The triangle hypothesis
    is the ordinary triangle inequality through an arbitrary earlier point. -/
theorem log_average (hP : 0 < P) (d : Finset (Fin N)) (s : Finset (Fin N × Fin P))
    (f D : Fin N → Fin N → ℝ) (x : Fin N → Fin P → ℝ)
    {B C c y η W : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (hy : 0 ≤ y) (he : 0 < η)
    (hD : ∀ i j, 0 ≤ D i j) (hx : ∀ i k, 0 ≤ x i k)
    (ht : ∀ i j k, D i j ≤ x i k + x j k)
    (off : ∀ i k, (i,k) ∉ s → x i k * y ≤ B)
    (h : ∀ i j, hit d i j → f i j ≤ C + 2 * Real.log (1 + D i j * y))
    (smallV : 2 * (N : ℝ) / P ≤ c / 2)
    (smallU : 2 * (N : ℝ) / P * (η * y ^ 2) ≤ c / 2 * W) :
    touched d f ≤ (d.card : ℝ) * N * (C + 4 * (Real.log (1+B) + 1 / (4 * η))) +
      c / 2 * ∑ p ∈ s, (V (x p.1 p.2) + W * U (x p.1 p.2)) := by
  have a : 0 ≤ Real.log (1+B) := Real.log_nonneg (le_add_of_nonneg_right hb)
  apply half_surplus hP d s f (fun i k => Real.log (1 + x i k * y))
    (fun i k => V (x i k)) (fun i k => U (x i k))
    (by positivity) (by positivity) _ _ _ _ _ smallV smallU
  · exact fun i k _ => Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  · exact fun i k _ => le_min zero_le_one (sq_nonneg _)
  · intro i k w
    have b := hx i k
    exact le_trans (Real.log_le_log (by positivity) (add_le_add le_rfl (off i k w)))
      (le_add_of_nonneg_right (by positivity))
  · intro i k _
    linarith only [a, link_log (hx i k) hy he]
  · intro i j w k
    exact (h i j w).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (triangle_log (hD i j) (hx i k) (hx j k) hy (ht i j k)) (by norm_num)))

/-- The normalised squared Vandermonde product has a nonnegative radial
    contribution w at most one and a squared chord contribution z². -/
theorem factor_log {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Real.log (z ^ 2 + w) ≤ 2 * Real.log (1 + z) := by
  rcases (add_nonneg (sq_nonneg z) hw).eq_or_lt with a|a
  · rw [← a, Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right hz))
  · have t := Real.log_le_log a (show z ^ 2 + w ≤ (1 + z) ^ 2 by nlinarith only [hz,hw'])
    rw [Real.log_pow] at t
    simpa using t

/-- Complex chord form. Use z and a for the later and earlier phases on
    the unit circle, δ for the block depth, y for the inverse width ratio,
    and w for the radial part after division by τ². The absolute distances
    here need no choices of angular lifts. -/
theorem chord_average (hP : 0 < P) (d : Finset (Fin N)) (s : Finset (Fin N × Fin P))
    (z : Fin N → ℂ) (a : Fin P → ℂ) (w : Fin N → Fin N → ℝ)
    {B c y η W δ : ℝ} (hd : 0 < δ) (hb : 0 ≤ B) (hy : 0 ≤ y) (he : 0 < η)
    (hw : ∀ i j, hit d i j → 0 ≤ w i j ∧ w i j ≤ 1)
    (off : ∀ i k, (i,k) ∉ s → ‖z i - a k‖ / δ * y ≤ B)
    (smallV : 2 * (N : ℝ) / P ≤ c / 2)
    (smallU : 2 * (N : ℝ) / P * (η * y ^ 2) ≤ c / 2 * W) :
    touched d (fun i j => Real.log ((‖z i - z j‖ / δ * y)^2 + w i j)) ≤
      (d.card : ℝ) * N * (4 * (Real.log (1+B) + 1 / (4 * η))) +
      c / 2 * ∑ p ∈ s, (V (‖z p.1 - a p.2‖ / δ) + W * U (‖z p.1 - a p.2‖ / δ)) := by
  have tri (i j : Fin N) (k : Fin P) :
      ‖z i - z j‖ / δ ≤ ‖z i - a k‖ / δ + ‖z j - a k‖ / δ := by
    rw [← add_div, norm_sub_rev (z j)]
    apply div_le_div_of_nonneg_right _ hd.le
    simpa only [dist_eq_norm] using dist_triangle (z i) (a k) (z j)
  have h (i j : Fin N) (e : hit d i j) :
      Real.log ((‖z i - z j‖ / δ * y)^2 + w i j) ≤
        0 + 2 * Real.log (1 + ‖z i - z j‖ / δ * y) := by
    rw [zero_add]
    exact factor_log (by positivity) (hw i j e).1 (hw i j e).2
  simpa only [zero_add] using log_average hP d s
    (fun i j => Real.log ((‖z i - z j‖ / δ * y)^2 + w i j))
    (fun i j => ‖z i - z j‖ / δ) (fun i k => ‖z i - a k‖ / δ) hb
    (le_refl (0 : ℝ)) hy he (fun _ _ => by positivity) (fun _ _ => by positivity)
    tri off h smallV smallU

#print axioms factor_log
#print axioms chord_average
#print axioms link_log
#print axioms triangle_log
#print axioms log_average

/-- Squared chord decomposition for unequal node radii and unit phases. -/
theorem radial_chord {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (r t : ℝ) :
    ‖(r : ℂ) * u - (t : ℂ) * v‖ ^ 2 =
      r * t * ‖u - v‖ ^ 2 + (r - t) ^ 2 := by
  have a := congrArg (fun x : ℝ => x ^ 2) hu
  have b := congrArg (fun x : ℝ => x ^ 2) hv
  change ‖u‖ ^ 2 = (1:ℝ)^2 at a
  change ‖v‖ ^ 2 = (1:ℝ)^2 at b
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, one_pow] at a b ⊢
  linarith only [congrArg ((r*r-r*t) * ·) a, congrArg ((t*t-r*t) * ·) b]

theorem factor_quotient {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(1 - a / b) * (1 - b / a)‖ = ‖a - b‖ ^ 2 / (‖a‖ * ‖b‖) := by
  have f : 1 - a/b = (b-a)/b := by rw [sub_div,div_self hb]
  have g : 1 - b/a = (a-b)/a := by rw [sub_div,div_self ha]
  rw [norm_mul,f,g,norm_div,norm_div,norm_sub_rev b a,div_mul_div_comm,
      pow_two,mul_comm ‖b‖ ‖a‖]

/-- Exact normalised weight for a within-block pair with width δ/y. -/
theorem factor_identity {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r t δ y : ℝ} (hr : 0 < r) (ht : 0 < t) (hd : 0 < δ) (_hy : 0 < y) :
    let a := (r : ℂ) * u
    let b := (t : ℂ) * v
    ‖(1 - a/b) * (1 - b/a)‖ / (δ/y)^2 =
      (‖u-v‖ / δ * y)^2 + (r-t)^2 / (r*t*(δ/y)^2) := by
  have na : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  have nb : ‖(t : ℂ) * v‖ = t := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hv,mul_one]
  have ha : (r : ℂ)*u ≠ 0 := norm_pos_iff.mp (by rw [na]; exact hr)
  have hb : (t : ℂ)*v ≠ 0 := norm_pos_iff.mp (by rw [nb]; exact ht)
  dsimp only
  rw [factor_quotient ha hb, na, nb, radial_chord hu hv]
  field_simp
  ring

#print axioms factor_identity

/-- Full block estimate against the selected surplus for actual complex
    within-block pairs divided by their assigned (δ/y)². Only touched
    pairs need the relative radial bound. At a zero the real logarithm
    uses Lean's value zero; the associated product already vanishes. -/
theorem block (hP : 0 < P) (d : Finset (Fin N)) (s : Finset (Fin N × Fin P))
    (z : Fin N → ℂ) (a : Fin P → ℂ) (r : Fin N → ℝ)
    {B c y η W δ : ℝ} (hd : 0 < δ) (hb : 0 ≤ B) (hy : 0 < y) (he : 0 < η)
    (hz : ∀ i, ‖z i‖ = 1) (hr : ∀ i, 0 < r i)
    (rad : ∀ i j, hit d i j → (r i-r j)^2 ≤ r i*r j*(δ/y)^2)
    (off : ∀ i k, (i,k) ∉ s → ‖z i - a k‖ / δ * y ≤ B)
    (smallV : 2 * (N : ℝ) / P ≤ c / 2)
    (smallU : 2 * (N : ℝ) / P * (η * y ^ 2) ≤ c / 2 * W) :
    let Z := fun i => (r i : ℂ) * z i
    touched d (fun i j => Real.log (‖(1 - Z i/Z j) * (1 - Z j/Z i)‖ / (δ/y)^2)) ≤
      (d.card : ℝ) * N * (4 * (Real.log (1+B) + 1 / (4 * η))) +
      c / 2 * ∑ p ∈ s, (V (‖z p.1 - a p.2‖ / δ) + W * U (‖z p.1 - a p.2‖ / δ)) := by
  let w := fun i j => (r i-r j)^2 / (r i*r j*(δ/y)^2)
  have hw (i j : Fin N) (h : hit d i j) : 0 ≤ w i j ∧ w i j ≤ 1 := by
    have hi := hr i
    have hj := hr j
    unfold w
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (rad i j h)⟩
  dsimp only
  have e (i j : Fin N) :
      ‖(1 - ((r i : ℂ) * z i)/((r j : ℂ) * z j)) *
          (1 - ((r j : ℂ) * z j)/((r i : ℂ) * z i))‖ / (δ/y)^2 =
      (‖z i - z j‖ / δ * y)^2 + w i j :=
    factor_identity (hz i) (hz j) (hr i) (hr j) hd hy
  simp only [e]
  exact chord_average hP d s z a w hd hb hy.le he hw off smallV smallU

#print axioms block
#print axioms covers
#print axioms reverse_excluded
#print axioms incidence
#print axioms average
#print axioms half_surplus

end OPAC038.Torus.Iterated.PairAverage
