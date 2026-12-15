import TwoStage

/-!
# Concatenating centred contours

Use suffix coordinates relative to the selected centre. Translation then
multiplies the integrand of each constant-term test by a character of
the centre of modulus one. The suffix moment is unchanged, including
when some exponent is nonzero. This construction proves joint
integrability, the monomial factorisation, and the two integrated
coefficient identities from separate charts and a measurable pivot.
-/

noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Stage
open Character Reflection EqualBlock WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {i j r : ℕ}


/-- Real angles of two consecutive groups of nodes. -/
def joinAngles (x : T i) (y : T j) : T (i+j) := Fin.append x y

/-- Complex radial multipliers, indexed on all natural numbers. -/
def joinRadii (i : ℕ) (ρ σ : Radii) : Radii :=
  fun k => if k < i then ρ k else σ (k-i)

theorem mon_join (x : T i) (y : T j) (ρ σ : Radii) (e : Exp) :
    mon (joinRadii i ρ σ) e (joinAngles x y) =
      mon ρ e x * mon σ (fun k => e (i+k)) y := by
  unfold mon
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro a _
    have ha : (a : ℕ) < i+j := by omega
    simp only [wave, Fin.coe_castAdd, dif_pos ha, dif_pos a.isLt, joinRadii, if_pos a.isLt]
    change _ * fourier _ (Fin.append x y (Fin.castAdd j a)) = _
    rw [Fin.append_left]
  · apply Finset.prod_congr rfl
    intro a _
    have ha : i+(a : ℕ) < i+j := by omega
    simp only [wave, Fin.coe_natAdd, dif_pos ha, dif_pos a.isLt, joinRadii,
      if_neg (show ¬ i+(a : ℕ) < i by omega), Nat.add_sub_cancel_left]
    change _ * fourier _ (Fin.append x y (Fin.natAdd i a)) = _
    rw [Fin.append_right]

/-- Fourier multiplier introduced by a real translation. -/
def phase (r : ℕ) (e : Exp) := mFourier (fun k : Fin r => -(e k))

theorem mon_shifted (ρ : Radii) (e : Exp) (x p : T r) :
    mon ρ e (x+p) = phase r e p * mon ρ e x := by
  simp only [mon, wave, dif_pos (Fin.isLt _), Pi.add_apply, phase, mFourier,
    ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  ring

theorem phase_delta (e : Exp) (p : T r) :
    phase r e p * (delta r e : ℂ) = (delta r e : ℂ) := by
  unfold delta
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
  split
  · rename_i h
    have z : (fun k : Fin r => -(e k)) = 0 := by
      funext k
      simp only [h k k.isLt,neg_zero,Pi.zero_apply]
    simp only [phase,z,mFourier_zero,ContinuousMap.one_apply,one_mul]
  · simp

/-- Existing torus charts have integrable Fourier monomials against
    the chart Jacobian. -/
def ofChart (D : Chart.Param r) : Param (T r) r where
  angle := id
  radius := D.radius
  jac := D.jac
  valid e := ⟨Chart.times (Chart.kc D e) D.intJac, D.moments e⟩

variable (U : Param (T i) i) (V : Param (T j) j)
variable (p : T i → T j)

def angles (z : T i × T j) : T (i+j) :=
  joinAngles (U.angle z.1) (V.angle z.2 + p z.1)

def radii (z : T i × T j) : Radii := joinRadii i (U.radius z.1) (V.radius z.2)

def jacobian (z : T i × T j) : ℂ := U.jac z.1 * V.jac z.2

theorem mon_factor (e : Exp) (x : T i) (y : T j) :
    mon (radii U V (x,y)) e (angles U V p (x,y)) * jacobian U V (x,y) =
      (kern U e x * U.jac x) * (phase j (fun k => e (i+k)) (p x) *
         (kern V (fun k => e (i+k)) y * V.jac y)) := by
  unfold radii angles jacobian kern
  rw [mon_join,mon_shifted]
  ring

theorem joint_integrable (hp : Measurable p) (e : Exp) :
    Integrable (fun z => mon (radii U V z) e (angles U V p z) * jacobian U V z) := by
  let f := phase j (fun k => e (i+k))
  have h : Measurable (fun z : T i × T j => f (p z.1)) :=
    f.continuous.measurable.comp (hp.comp measurable_fst)
  have b := ((U.valid e).1.mul_prod (V.valid (fun k => e (i+k))).1).bdd_mul
    h.aestronglyMeasurable ⟨‖f‖, fun z => f.norm_coe_le_norm (p z.1)⟩
  convert b using 1
  funext z
  rcases z with ⟨x,y⟩
  rw [mon_factor]
  unfold kern f
  ring

/-- A measurable translation of the suffix gives a valid product-space chart.
    The variables in the suffix are relative to the chosen centre. -/
def shifted (hp : Measurable p) : Param (T i × T j) (i+j) :=
  from_slices rfl (angles U V p) (radii U V) (jacobian U V)
    (fun e x => kern U e x * U.jac x)
    (fun e x y => phase j (fun k => e (i+k)) (p x) *
       (kern V (fun k => e (i+k)) y * V.jac y))
    (joint_integrable U V p hp) (mon_factor U V p)
    (fun e => (U.valid e).2) (by
      intro e x
      unfold kern
      rw [integral_const_mul,(V.valid _).2,phase_delta])


/-- Use a common centre for all the suffix nodes. -/
def centred (U : Param (T i) i) (V : Param (T j) j)
    (P : T i → UnitAddCircle) (hP : Measurable P) (hr : r = i+j) :
    Param (T i × T j) r :=
  hr.symm ▸ shifted U V (fun x _ => P x) (measurable_pi_lambda _ (fun _ => hP))

theorem centred_AB (U : Param (T i) i) (V : Param (T j) j)
    (P : T i → UnitAddCircle) (hP : Measurable P)
    (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ) (hr : rank row = i+j)
    (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks) :
    let D := centred U V P hP hr
    let F := density n μ row ks D
    Integrable F ∧ Integrable (fun x => pair D x * F x) ∧
    (∫ x, F x) = (mass ks : ℂ) * (A n row μ : ℂ) ∧
    (∫ x, pair D x * F x) = (mass ks : ℂ) * (B n row μ : ℂ) :=
  moments_AB n μ row ks (centred U V P hP hr) lim same

/-- The remaining comparison on a centred pair of charts is an analytic
    inequality. Neither coefficient identity nor integrability of the pair
    is required as an input. -/
theorem centred_comparison (U : Param (T i) i) (V : Param (T j) j)
    (P : T i → UnitAddCircle) (hP : Measurable P)
    (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ) (hr : rank row = i+j)
    (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks)
    (C : Set (T i × T j)) (hc : MeasurableSet C) (X : ℝ) (hX : 0 < X) :
    let D := centred U V P hP hr
    let F := density n μ row ks D
    let q := (rank row : ℝ)^2
    1999 * X ≤ 2000 * (∫ x in C, F x).re →
    (∫ x in C, ‖F x‖) ≤ 2 * X →
    2000 * (∫ x in Cᶜ, ‖F x‖) ≤ X →
    (∀ x ∈ C, ‖pair D x - (q : ℂ)‖ ≤ q / 1000) →
    (∀ x, ‖pair D x - (q : ℂ)‖ ≤ 3 * q) →
    Comparison n row ks μ := by
  intro D F q a b c d e
  have h := centred_AB U V P hP n μ row ks hr lim same
  exact compare_of_stage D lim same
    (C := C) (X := X) ⟨hX,sq_nonneg _,hc,h.1,h.2.1,a,b,c,d,e⟩

namespace Pivot

/-- Use the first label attaining the minimum to break ties measurably. -/
def first (E : T i → Fin i → ℝ) (x : T i) (a : Fin i) : Prop :=
  (∀ b, E x a ≤ E x b) ∧ (∀ b, b < a → E x a < E x b)

theorem exists_first (hi : 0 < i) (E : T i → Fin i → ℝ) (x : T i) :
    ∃ a, first E x a := by
  classical
  let s : Finset (Fin i) := univ.filter (fun a => ∀ b, E x a ≤ E x b)
  have z : s.Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image univ (E x) ⟨⟨0,hi⟩,mem_univ _⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,fun b => ha b (mem_univ _)⟩⟩
  let a := s.min' z
  have ha : ∀ b, E x a ≤ E x b := (mem_filter.mp (min'_mem s z)).2
  refine ⟨a,ha,?_⟩
  intro b hb
  by_contra! hn
  have mem : b ∈ s := mem_filter.mpr ⟨mem_univ _,fun c => hn.trans (ha c)⟩
  exact not_le_of_gt hb (s.min'_le b mem)

theorem unique {E : T i → Fin i → ℝ} {x : T i} {a b : Fin i}
    (ha : first E x a) (hb : first E x b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (not_le_of_gt (hb.2 _ h) (ha.1 b)).elim
  · exact h
  · exact (not_le_of_gt (ha.2 _ h) (hb.1 a)).elim

theorem meas_first {E : T i → Fin i → ℝ} (cont : ∀ a, Continuous (fun x => E x a))
    (a : Fin i) : MeasurableSet {x | first E x a} := by
  unfold first
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun b => (isClosed_le (cont a) (cont b)).measurableSet)
  · rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro b
    by_cases h : b < a
    · simp only [h,true_implies]
      exact (isOpen_lt (cont a) (cont b)).measurableSet
    · simp [h]

def index (hi : 0 < i) (E : T i → Fin i → ℝ) (x : T i) :=
  Classical.choose (exists_first hi E x)

theorem index_spec (hi : 0 < i) (E : T i → Fin i → ℝ) (x : T i) :
    first E x (index hi E x) :=
  Classical.choose_spec (exists_first hi E x)

def centre (hi : 0 < i) (E : T i → Fin i → ℝ) (x : T i) := x (index hi E x)

theorem centre_measurable (hi : 0 < i) {E : T i → Fin i → ℝ}
    (cont : ∀ a, Continuous (fun x => E x a)) : Measurable (centre hi E) := by
  intro s hs
  have sets : centre hi E ⁻¹' s =
      ⋃ a : Fin i, {x | first E x a} ∩ {x : T i | x a ∈ s} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨index hi E x,index_spec hi E x,hx⟩
    · intro hx
      obtain ⟨a,h₁,h₂⟩ := Set.mem_iUnion.mp hx
      change x (index hi E x) ∈ s
      rw [unique (index_spec hi E x) h₁]
      exact h₂
  rw [sets]
  exact MeasurableSet.iUnion (fun a => (meas_first cont a).inter
    ((measurable_pi_apply a) hs))

/-- UnitAddCircle is measured in turns. The width τ is in radians. -/
def cost (τ ρ : ℝ) (x : T i) (a b : Fin i) :=
  (min (2 * Real.pi * dist (x a) (x b) / τ) (ρ⁻¹))^2

def energy (τ ρ : ℝ) (x : T i) (b : Fin i) := ∑ a, cost τ ρ x a b

theorem continuous_energy (τ ρ : ℝ) (b : Fin i) :
    Continuous (fun x : T i => energy τ ρ x b) := by
  unfold energy cost
  apply continuous_finset_sum
  intro a _
  exact ((continuous_const.mul ((continuous_apply a).dist (continuous_apply b))).div_const τ
    |>.min continuous_const).pow 2

def wide (hi : 0 < i) (τ ρ : ℝ) := centre hi (energy τ ρ)

theorem wide_measurable (hi : 0 < i) (τ ρ : ℝ) : Measurable (wide hi τ ρ) :=
  centre_measurable hi (continuous_energy τ ρ)

theorem wide_cost (hi : 0 < i) (τ ρ : ℝ) (x : T i) (s : Finset (Fin i))
    (far : ∀ a ∈ s, ρ⁻¹ ≤ 2 * Real.pi * dist (x a) (wide hi τ ρ x) / τ) :
    (i : ℝ) * (s.card * (ρ⁻¹)^2) ≤ ∑ b, ∑ a, cost τ ρ x a b := by
  let k := index hi (energy τ ρ) x
  have h : (s.card : ℝ) * (ρ⁻¹)^2 ≤ energy τ ρ x k := by
    calc
      _ = ∑ _a ∈ s, (ρ⁻¹)^2 := by simp
      _ = ∑ a ∈ s, cost τ ρ x a k := by
        apply sum_congr rfl
        intro a ha
        unfold cost
        rw [min_eq_right (show ρ⁻¹ ≤ 2 * Real.pi * dist (x a) (x k) / τ from far a ha)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have t : (∑ _b : Fin i, s.card * (ρ⁻¹)^2) ≤ ∑ b, ∑ a, cost τ ρ x a b :=
    sum_le_sum (fun b _ => h.trans ((index_spec hi (energy τ ρ) x).1 b))
  simpa using t


/-- A continuous choice of centre on a measurable narrow region can be
    joined to the finite minimum on the complement without any compatibility
    requirement at the interface. -/
theorem switch_measurable (hi : 0 < i) (τ ρ : ℝ)
    {S : Set (T i)} [DecidablePred fun u => u ∈ S] (hs : MeasurableSet S)
    (P : T i → UnitAddCircle) (hp : ContinuousOn P S) :
    Measurable (S.piecewise P (wide hi τ ρ)) := by
  have q : Measurable (S.piecewise P (fun _ => 0)) :=
    hp.measurable_piecewise continuousOn_const hs
  have a : Measurable (S.piecewise (S.piecewise P (fun _ => 0)) (wide hi τ ρ)) :=
    q.piecewise hs (wide_measurable hi τ ρ)
  have eq : S.piecewise (S.piecewise P (fun _ => 0)) (wide hi τ ρ) =
      S.piecewise P (wide hi τ ρ) := by
    funext x
    by_cases z : x ∈ S <;> simp [Set.piecewise,z]
  rw [eq] at a
  exact a

/-- If each small open ball around a label contains at most nine tenths
    of the list, the ordered sum of truncated squared distances is of
    order i² t². Here t is the scaled radius (R/16 in the comparison). -/
theorem many_separations {τ ρ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (hc : t ≤ ρ⁻¹)
    (x : T i) (few : ∀ b : Fin i,
      10 * (univ.filter (fun a : Fin i => 2 * Real.pi * dist (x a) (x b) < t*τ)).card ≤ 9*i) :
    (i : ℝ)^2 * t^2 ≤ 10 * ∑ b, ∑ a, cost τ ρ x a b := by
  classical
  have one (b : Fin i) : (i : ℝ) * t^2 ≤ 10 * ∑ a, cost τ ρ x a b := by
    let s := univ.filter (fun a : Fin i => 2 * Real.pi * dist (x a) (x b) < t*τ)
    have sz : i ≤ 10*sᶜ.card := by
      have v := Finset.card_add_card_compl s
      rw [Fintype.card_fin] at v
      have w : 10 * s.card ≤ 9*i := few b
      omega
    have z : (sᶜ.card : ℝ) * t^2 ≤ ∑ a, cost τ ρ x a b := by
      calc
        _ = ∑ _a ∈ sᶜ, t^2 := by simp
        _ ≤ ∑ a ∈ sᶜ, cost τ ρ x a b := by
          apply sum_le_sum
          intro a ha
          have h : t * τ ≤ 2 * Real.pi * dist (x a) (x b) := by
            by_contra! h
            exact (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,h⟩)
          exact pow_le_pow_left₀ ht (le_min ((le_div_iff₀ hτ).mpr h) hc) 2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have u : (i : ℝ) ≤ 10*(sᶜ.card : ℝ) := by exact_mod_cast sz
    linarith only [z,mul_le_mul_of_nonneg_right u (sq_nonneg t)]
  have v := sum_le_sum (s := (univ : Finset (Fin i))) (fun b _ => one b)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  rw [← mul_sum] at v
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc] using v

end Pivot

#print axioms mon_join
#print axioms shifted
#print axioms centred_AB
#print axioms centred_comparison
#print axioms Pivot.wide_measurable
#print axioms Pivot.wide_cost
#print axioms Pivot.switch_measurable
#print axioms Pivot.many_separations

end OPAC038.Torus.Iterated.Stage
