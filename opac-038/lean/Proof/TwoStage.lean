import Dominance

/-!
# Checks for the two-stage integral argument

This file is an additional check against OPAC038 v1.15.  It is independent
of the old pointwise phase criterion.  The wide-centre estimate is finite
and unconditional.  The final implication requires the analytic estimates
for one pair of integrands in each column. The moment identities are
proved here from joint integrability, factorisation and the two conditional
monomial identities. The actual contour is not constructed in this file.
-/

noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated
open Character Reflection EqualBlock WindowLaw Singletons PartitionTail Reduction
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

/-- A single centre controls both the average and every set of expensive
    labels at that centre. The double sum is over ordered pairs. -/
theorem wide_centre {N : ℕ} (hN : 0 < N) (E : Fin N → Fin N → ℝ)
    (pos : ∀ i j, 0 ≤ E i j) :
    ∃ j : Fin N, (∀ k, (∑ i, E i j) ≤ ∑ i, E i k) ∧
      ∀ (s : Finset (Fin N)) (c : ℝ), (∀ i ∈ s, c ≤ E i j) →
        (N : ℝ) * (s.card * c) ≤ ∑ k, ∑ i, E i k := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image univ
    (fun k : Fin N => ∑ i, E i k) ⟨⟨0,hN⟩, mem_univ _⟩
  refine ⟨j,fun k => hj k (mem_univ _),?_⟩
  intro s c h
  have b : (s.card : ℝ) * c ≤ ∑ i, E i j := by
    calc
      _ = ∑ _i ∈ s, c := by simp
      _ ≤ ∑ i ∈ s, E i j := sum_le_sum h
      _ ≤ ∑ i, E i j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => pos i j)
  have t : (∑ _k : Fin N, (s.card : ℝ) * c) ≤ ∑ k, ∑ i, E i k :=
    sum_le_sum (fun k hk => b.trans (hj k hk))
  simpa using t


/-- The constant term of a monomial splits into constant terms on
    the two sets of indices. -/
theorem delta_split {r i j : ℕ} (hr : r = i+j) (e : Exp) :
    delta r e = delta i e * delta j (fun k => e (i+k)) := by
  subst r
  unfold delta
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  have h : (∀ k < i+j, e k = 0) ↔ (∀ k < i, e k = 0) ∧
      (∀ k < j, e (i+k) = 0) := by
    constructor
    · intro a
      exact ⟨fun k hk => a k (by omega), fun k hk => a (i+k) (by omega)⟩
    · rintro ⟨a,b⟩ k hk
      by_cases hki : k < i
      · exact a k hki
      · simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hki)] using b (k-i) (by omega)
  by_cases p : ∀ k < i, e k = 0
  · by_cases q : ∀ k < j, e (i+k) = 0
    · rw [if_pos (h.mpr ⟨p,q⟩), if_pos p, if_pos q, one_mul]
    · have neg : ¬ ∀ k < i+j, e k = 0 := fun z => q (h.mp z).2
      simp [neg,q]
  · have neg : ¬ ∀ k < i+j, e k = 0 := fun z => p (h.mp z).1
    simp [neg,p]

namespace Stage
variable {Ω : Type} [MeasureSpace Ω] {r i j : ℕ}
variable {f g : Ω → ℂ} {a b : Coeff}

/-- Every monomial against the Jacobian is integrable. Continuity in
    the earlier variables is not part of the definition. -/
structure Param (Ω : Type) [MeasureSpace Ω] (r : ℕ) where
  angle : Ω → T r
  radius : Ω → Radii
  jac : Ω → ℂ
  valid : ∀ e : Exp, Integrable (fun x => mon (radius x) e (angle x) * jac x) ∧
    (∫ x, mon (radius x) e (angle x) * jac x) = (delta r e : ℂ)

/-- Conditional integration over the suffix first. L and H include
    their respective Jacobians. The suffix may depend on all top angles. -/
def from_slices (hr : r = i+j) (t : T i × T j → T r)
    (d : T i × T j → Radii) (J : T i × T j → ℂ)
    (L : Exp → T i → ℂ) (H : Exp → T i → T j → ℂ)
    (finite : ∀ e : Exp, Integrable (fun x => mon (d x) e (t x) * J x))
    (split : ∀ e x y, mon (d (x,y)) e (t (x,y)) * J (x,y) = L e x * H e x y)
    (top : ∀ e, (∫ x, L e x) = (delta i e : ℂ))
    (suffix : ∀ e x, (∫ y, H e x y) = (delta j (fun k => e (i+k)) : ℂ)) :
    Param (T i × T j) r where
  angle := t
  radius := d
  jac := J
  valid := by
    intro e
    refine ⟨finite e,?_⟩
    refine (integral_prod _ (finite e)).trans ?_
    simp only [split,integral_const_mul,suffix,integral_mul_const,top,delta_split hr e,Int.cast_mul]

variable {D : Param Ω r}

def kern (D : Param Ω r) (e : Exp) (x : Ω) := mon (D.radius x) e (D.angle x)

def represents (D : Param Ω r) (f : Ω → ℂ) (a : Coeff) :=
  ∀ e, Integrable (fun x => kern D e x * f x) ∧
    (∫ x, kern D e x * f x) = (a e : ℂ)

theorem start (D : Param Ω r) : represents D D.jac (delta r) := D.valid

theorem combine (hf : represents D f a) (hg : represents D g b) :
    represents D (fun x => f x+g x) (fun e => a e+b e) := by
  intro e
  simp only [mul_add,integral_add (hf e).1 (hg e).1,(hf e).2,(hg e).2,Int.cast_add]
  exact ⟨(hf e).1.add (hg e).1,True.intro⟩

theorem minus (hf : represents D f a) (hg : represents D g b) :
    represents D (fun x => f x-g x) (fun e => a e-b e) := by
  intro e
  simp only [mul_sub,integral_sub (hf e).1 (hg e).1,(hf e).2,(hg e).2,Int.cast_sub]
  exact ⟨(hf e).1.sub (hg e).1,True.intro⟩

theorem moved (hf : represents D f a) (i : ℕ) (k : ℤ) :
    represents D (fun x => wave (D.radius x) i k (D.angle x) * f x)
      (fun e => a (shift e i (-k))) := by
  intro e
  simpa only [kern,translate,mul_assoc] using hf (shift e i (-k))

theorem move_sum (hf : represents D f a) (k : ℤ) (xs : List ℕ) :
    represents D (fun x => engine (D.radius x) xs k (D.angle x) * f x)
      (fun e => (xs.map (fun i => a (shift e i (-k)))).sum) := by
  induction xs with
  | nil =>
    simp only [engine,List.map_nil,List.sum_nil,zero_mul]
    intro e
    simp only [mul_zero, Int.cast_zero]
    exact ⟨by simp, by simp⟩
  | cons i xs ih =>
    simp only [engine,List.map_cons,List.sum_cons,add_mul]
    exact combine (moved hf i k) ih

theorem ps (hf : represents D f a) (k : ℤ) :
    represents D (fun x => S (D.radius x) k (D.angle x) * f x) (power r k a) :=
  move_sum hf k (List.range r)

theorem root (hf : represents D f a) (p : Pair) :
    represents D (fun x => weyl (D.radius x) p (D.angle x) * f x) (step a p) := by
  have h := minus hf (moved (moved hf p.2 1) p.1 (-1))
  simpa only [weyl,sub_mul,one_mul,mul_assoc,step,weylPair,neg_neg] using h

theorem roots_apply (hf : represents D f a) (ps : List Pair) :
    represents D (fun x => discriminant (D.radius x) ps (D.angle x) * f x) (act ps a) := by
  induction ps generalizing f a with
  | nil =>
    simpa only [discriminant,List.map_nil,List.prod_nil,one_mul,act,List.foldl_nil] using hf
  | cons p ps ih =>
    have e : (fun x => discriminant (D.radius x) (p::ps) (D.angle x) * f x) =
             (fun x => discriminant (D.radius x) ps (D.angle x) * (weyl (D.radius x) p (D.angle x) * f x)) := by
      funext x
      simp only [discriminant,List.map_cons,List.prod_cons]
      ring
    rw [e]
    exact ih (root hf p)

theorem many (hf : represents D f a) (k : ℤ) (d : ℕ) :
    represents D (fun x => (S (D.radius x) k (D.angle x))^d * f x) (iterate (power r k) a d) := by
  induction d with
  | zero => simpa [iterate] using hf
  | succ d ih =>
    simp only [iterate,pow_succ',mul_assoc]
    exact ps ih k

theorem high (D : Param Ω r) (μ : ℕ → ℕ) (n : ℕ) :
    represents D (fun x => highProduct (D.radius x) μ n (D.angle x) *
      (discriminant (D.radius x) (roots r) (D.angle x) * D.jac x)) (higherBase r μ n) := by
  induction n with
  | zero =>
    simp only [highProduct,one_mul,higherBase,act_inside]
    exact roots_apply (start D) _
  | succ n ih =>
    simp only [highProduct,higherBase,mul_assoc]
    exact many ih _ _

theorem general (D : Param Ω r) (n : ℕ) (μ : ℕ → ℕ) :
    represents D (fun x => polynomial (D.radius x) n μ (D.angle x) * D.jac x) (base n r μ) := by
  have h := many (high D μ (n-1)) 1 (μ 1-1)
  simpa only [polynomial,mul_assoc,base] using h

def density (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (D : Param Ω (rank row)) (x : Ω) :=
  weight (D.radius x) n μ row ks (D.angle x) * D.jac x

def pair (D : Param Ω r) (x : Ω) := probe (D.radius x) (D.angle x)

theorem moments_AB (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (D : Param Ω (rank row)) (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks) :
    let F := density n μ row ks D
    Integrable F ∧ Integrable (fun x => pair D x * F x) ∧
    (∫ x, F x) = (mass ks : ℂ) * (A n row μ : ℂ) ∧
    (∫ x, pair D x * F x) = (mass ks : ℂ) * (B n row μ : ℂ) := by
  have u := roots_apply (general D n μ) (reverseAll 0 ks)
  have v := roots_apply (ps (ps (general D n μ) 1) (-1)) (reverseAll 0 ks)
  obtain ⟨ia, a⟩ := u (target row)
  obtain ⟨ib, b⟩ := v (target row)
  rw [(paired n row ks μ lim same).1] at a
  rw [(paired n row ks μ lim same).2] at b
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold density
    simpa only [weight,kern,mul_assoc] using ia
  · convert ib using 1
    funext x
    unfold density weight kern pair probe
    ring
  · simpa only [density,weight,kern,mul_assoc,Int.cast_mul,Int.cast_natCast] using a
  · rw [← Int.cast_natCast (R:=ℂ),← Int.cast_mul,← b]
    apply integral_congr_ae
    filter_upwards with x
    unfold density weight kern pair probe
    ring


end Stage


/-- After dividing out the positive reference measure the entire
    complex core can be tested by an exponential moment of ONE error.
    The phase may be large on a set of small reference probability. -/
theorem integrated_phase {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (Z : Y → ℂ)
    (hi : Integrable (fun y => Complex.exp (Z y)) ν)
    (he : Integrable (fun y => Real.exp (100001 * ‖Z y‖)) ν)
    (small : (∫ y, Real.exp (100001 * ‖Z y‖) ∂ν) ≤ 10) :
    1999 ≤ 2000 * (∫ y, Complex.exp (Z y) ∂ν).re ∧
    (∫ y, ‖Complex.exp (Z y)‖ ∂ν) ≤ 2 := by
  have ho : Integrable (fun _ : Y => (1 : ℂ)) ν := integrable_const _
  have hd : Integrable (fun y => ‖Complex.exp (Z y) - 1‖) ν := (hi.sub ho).norm
  have err : (∫ y, 100000 * ‖Complex.exp (Z y) - 1‖ ∂ν) ≤
      ∫ y, 3 * Real.exp (100001 * ‖Z y‖) ∂ν := by
    apply integral_mono (hd.const_mul (100000 : ℝ)) (he.const_mul (3 : ℝ))
    intro y
    change 100000 * ‖Complex.exp (Z y) - 1‖ ≤ 3 * Real.exp (100001 * ‖Z y‖)
    linarith only [Dominance.exp_difference (Z y),Dominance.scale_exp ‖Z y‖]
  rw [integral_const_mul,integral_const_mul] at err
  constructor
  · have b := norm_integral_le_integral_norm (μ := ν) (fun y => Complex.exp (Z y) - 1)
    rw [integral_sub hi ho] at b
    have c : (∫ _y : Y, (1:ℂ) ∂ν) = 1 := by simp
    rw [c] at b
    have d := Complex.re_le_norm (-((∫ y, Complex.exp (Z y) ∂ν) - 1))
    rw [Complex.neg_re,Complex.sub_re,Complex.one_re,norm_neg] at d
    linarith only [b,d,err,small]
  · have b : (∫ y, ‖Complex.exp (Z y)‖ ∂ν) ≤
        ∫ y, ‖Complex.exp (Z y) - 1‖ + 1 ∂ν := by
      apply integral_mono hi.norm (hd.add (integrable_const (1 : ℝ)))
      intro y
      change ‖Complex.exp (Z y)‖ ≤ ‖Complex.exp (Z y) - 1‖ + 1
      simpa only [sub_add_cancel,norm_one] using norm_add_le (Complex.exp (Z y)-1) 1
    rw [integral_add hd (integrable_const (1 : ℝ))] at b
    have c : (∫ _y : Y, (1:ℝ) ∂ν) = 1 := by simp
    rw [c] at b
    linarith only [b,err,small]

section Integrals
variable {Ω : Type} [MeasureSpace Ω]

/-- One positive scale for the core and the complement.  F already
    includes the determinant of the change of variables. -/
structure MainMass (F Q : Ω → ℂ) (C : Set Ω) (X q : ℝ) : Prop where
  positive : 0 < X
  qnonneg : 0 ≤ q
  measurable : MeasurableSet C
  intF : Integrable F
  intQF : Integrable (fun x => Q x * F x)
  core : 1999 * X ≤ 2000 * (∫ x in C, F x).re
  absolute : (∫ x in C, ‖F x‖) ≤ 2 * X
  tail : 2000 * (∫ x in Cᶜ, ‖F x‖) ≤ X
  near : ∀ x ∈ C, ‖Q x - (q : ℂ)‖ ≤ q / 1000
  allBound : ∀ x, ‖Q x - (q : ℂ)‖ ≤ 3 * q

namespace MainMass
variable {F Q : Ω → ℂ} {C : Set Ω} {X q : ℝ}

theorem positive_real (h : MainMass F Q C X q) :
    999 * X ≤ 1000 * (∫ x, F x).re := by
  have b := norm_integral_le_integral_norm (μ := volume.restrict Cᶜ) F
  have d := Complex.re_le_norm (-(∫ x in Cᶜ, F x))
  rw [Complex.neg_re, norm_neg] at d
  rw [← integral_add_compl h.measurable h.intF, Complex.add_re]
  linarith only [b,d,h.core,h.tail]

theorem bound_piece (h : MainMass F Q C X q)
    (S : Set Ω) (hs : MeasurableSet S) (a : ℝ)
    (hb : ∀ x ∈ S, ‖Q x - (q : ℂ)‖ ≤ a) :
    (∫ x in S, ‖Q x * F x - (q : ℂ) * F x‖) ≤ a * ∫ x in S, ‖F x‖ := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on (h.intQF.sub (h.intF.const_mul (q : ℂ))).norm.integrableOn
    (h.intF.norm.const_mul a).integrableOn hs
  intro x hx
  change ‖Q x * F x - (q : ℂ) * F x‖ ≤ a * ‖F x‖
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

theorem moment_error (h : MainMass F Q C X q) :
    1000 * ‖(∫ x, Q x * F x) - (q : ℂ) * (∫ x, F x)‖ ≤ 6 * q * X := by
  have hdiff : Integrable (fun x => ‖Q x * F x - (q : ℂ) * F x‖) :=
    (h.intQF.sub (h.intF.const_mul (q : ℂ))).norm
  have b := norm_integral_le_integral_norm (μ := volume)
    (fun x => Q x * F x - (q : ℂ) * F x)
  rw [integral_sub h.intQF (h.intF.const_mul (q : ℂ)), integral_const_mul,
    ← integral_add_compl h.measurable hdiff] at b
  have d := h.bound_piece C h.measurable (q/1000) h.near
  have e := h.bound_piece Cᶜ h.measurable.compl (3*q) (fun x _ => h.allBound x)
  have f := mul_le_mul_of_nonneg_left h.absolute h.qnonneg
  have g := mul_le_mul_of_nonneg_left h.tail h.qnonneg
  linarith only [b,d,e,f,g,mul_nonneg h.qnonneg h.positive.le]
end MainMass
end Integrals

variable {n M : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

/-- The full combination of coefficient identities and integral estimates
    required for a column. No continuity of the recentering map in the
    other variables is imposed. -/
def Comparison (n : ℕ) (row ks : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (i j : ℕ) (F Q : T i × T j → ℂ) (C : Set (T i × T j)) (X : ℝ),
    MainMass F Q C X ((rank row : ℝ)^2) ∧
    (∫ x, F x) = (mass ks : ℂ) * (A n row f : ℂ) ∧
    (∫ x, Q x * F x) = (mass ks : ℂ) * (B n row f : ℂ)

theorem compare_of_stage {i j : ℕ} (D : Stage.Param (T i × T j) (rank row))
    (lim : ks.sum = rank row) (same : matchesAt (target row) 0 ks)
    {C : Set (T i × T j)} {X : ℝ}
    (h : MainMass (Stage.density n f row ks D) (Stage.pair D) C X ((rank row : ℝ)^2)) :
    Comparison n row ks f := by
  have z := Stage.moments_AB n f row ks D lim same
  exact ⟨i,j,_,_,C,X,h,z.2.2⟩

theorem column (upper : rank row * rank row ≤ M) (one : 1 ≤ f 1)
    (h : Comparison n row ks f) : exception M n row f = false := by
  obtain ⟨_,_,F,Q,C,X,S,fa,fb⟩ := h
  have a := S.positive_real
  have b := S.moment_error
  rw [fa] at a
  rw [fa,fb] at b
  have eq (m : ℕ) (j : ℤ) : (m:ℂ)*(j:ℂ)=((m:ℝ)*(j:ℝ):ℝ) := by push_cast; rfl
  rw [eq,Complex.ofReal_re] at a
  rw [eq,eq,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at b
  have cap : (rank row:ℝ)^2≤M := by rw [pow_two]; exact_mod_cast upper
  have num := Spread.numeric S.positive (by exact_mod_cast EqualBlock.positive ks :
      0<(mass ks:ℝ)) (by positivity) cap a b
  rw [pow_two] at num
  have fin : 0<A n row f ∧
      50*(B n row f-(rank row:Int)*rank row*A n row f) ≤ (M:Int)*A n row f ∧
      -((M:Int)*A n row f) ≤ 50*(B n row f-(rank row:Int)*rank row*A n row f) := by
    exact_mod_cast num
  unfold WindowLaw.exception
  simp only [decide_eq_false_iff_not]
  omega

/-- Only the original fixed-point window is needed for a strict victory. -/
structure Coverage (n M : ℕ) (row ks : List ℕ) (bad : (ℕ → ℕ) → Bool) : Prop where
  large : threshold ≤ M
  lowerSquare : M*M ≤ n+M
  upperSquare : n ≤ M*M+M
  valid : Valid n row
  last : row.getLast? = some 1
  lower : 16*M ≤ 25*(rank row * rank row)
  upper : rank row * rank row ≤ M
  scarce : 1000 * ((columns n).filter bad).length ≤ 35 * p n
  onWindow : ∀ f, Profile n f → window (cut M) f = true → bad f = false →
    Comparison n row ks f

theorem single_row {bad : (ℕ → ℕ) → Bool} (h : Coverage n M row ks bad) :
    2 * negCount n row ≥ p n ∧ signCount n < negCount n row := by
  have supply := singleton_mass M n h.large h.lowerSquare h.upperSquare
  have ct := Typical.union (columns n) (window (cut M)) bad (negative n row) (by
    intro μ hμ hw hb
    have model := h.onWindow μ ((mem_columns n μ).mp hμ) hw hb
    have one : 1 ≤ μ 1 := (of_decide_eq_true hw).1
    have cert := column h.upper one model
    have a := h.large
    unfold threshold slack at a
    exact below M n row μ h.last (by omega) h.lower cert hw)
  have enough : 10 ≤ M := by
    have a := h.large
    unfold threshold slack at a
    omega
  have sq := Nat.mul_le_mul_right M enough
  have sn : 2 * signCount n < p n :=
    SignRow.sign_lt_half n (by have := h.lowerSquare; omega)
  have small := h.scarce
  unfold negCount
  omega

/-- This quantified analytic premise remains to be constructed in Lean. -/
def CofinalComparison : Prop :=
  ∀ b : ℕ, ∃ n M row ks bad, b ≤ n ∧ Coverage n M row ks bad

theorem consequence (h : CofinalComparison) : ¬EventualMaximum := by
  rintro ⟨b,hb⟩
  obtain ⟨n,M,row,ks,bad,hn,hc⟩ := h b
  exact Nat.not_lt_of_le (hb n hn row hc.valid) (single_row hc).2

#print axioms integrated_phase
#print axioms wide_centre
#print axioms delta_split
#print axioms Stage.from_slices
#print axioms Stage.moments_AB
#print axioms compare_of_stage
#print axioms MainMass.positive_real
#print axioms MainMass.bound_piece
#print axioms MainMass.moment_error
#print axioms column
#print axioms single_row
#print axioms consequence

end OPAC038.Torus.Iterated
