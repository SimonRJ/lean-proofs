import ContourLimit

/-!
# Exact finite exponential tilting of partition profiles

The variables range over a finite box, without asymptotic estimates for
partition numbers. The single-coordinate bound uses an integrated supporting
line and stays centered at the full geometric mean after truncation.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons

/-- Dimensionless Boltzmann mean of k times its multiplicity, with u=k/L. -/
def center (u : ℝ) := u * exp (-u) / (1-exp (-u))

theorem center_bounds {u : ℝ} (hu : 0 < u) : 0 ≤ center u ∧ center u ≤ 1 := by
  have a := exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at b
  unfold center
  exact ⟨div_nonneg (by positivity) (by linarith),
    (div_le_iff₀ (by linarith : 0 < 1 - exp (-u))).mpr (by linarith)⟩

/-- Integrated supporting line for the exponential, on a finite interval. -/
theorem tangent {u t : ℝ} (hu : 0 < u) (ht : t < 1) :
    (1-t) * exp (t*(1-center u)) * (1-exp (-u)) ≤ 1-exp (-(1-t)*u) := by
  let a := 1-center u
  let b := (1-t)*exp (t*a)
  let F := fun x : ℝ => -b * (1+t*(x+1-a)) * exp (-x)
  let G := fun x : ℝ => -exp (-(1-t)*x)
  let f := fun x : ℝ => b * (1+t*(x-a)) * exp (-x)
  let g := fun x : ℝ => (1-t)*exp (-(1-t)*x)
  have df (x : ℝ) : HasDerivAt F (f x) x := by
    have v := (((((hasDerivAt_id' x).add_const 1).sub_const a).const_mul t).const_add 1).const_mul (-b)
    apply (v.mul (hasDerivAt_id' x).neg.exp).congr_deriv
    unfold f
    ring
  have dg (x : ℝ) : HasDerivAt G (g x) x := by
    apply ((hasDerivAt_id' x).const_mul (-(1-t))).exp.neg.congr_deriv
    unfold g
    ring
  have cf : IntervalIntegrable f MeasureTheory.volume 0 u := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have cg : IntervalIntegrable g MeasureTheory.volume 0 u := by
    apply Continuous.intervalIntegrable
    unfold g
    fun_prop
  have mono (x : ℝ) (_ : x ∈ Set.Icc 0 u) : f x ≤ g x := by
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp (t*(x-a)))
      (show 0 ≤ b * exp (-x) by unfold b; exact mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (exp_pos _).le)
    unfold f g
    calc
      _ = b * exp (-x) * (t*(x-a)+1) := by ring
      _ ≤ _ := v
      _ = _ := by
        unfold b
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        congr 2
        ring
  have cmp := intervalIntegral.integral_mono_on hu.le cf cg mono
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x) cf,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dg x) cg] at cmp
  have ce : (1-a)*(1-exp (-u))=u*exp (-u) := by
    simp only [a,sub_sub_cancel,center]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (exp_lt_one_iff.mpr (by linarith : -u<0)).ne')
  have lhs : F u - F 0 = b * (1-exp (-u)) := by
    simp only [F,neg_zero,exp_zero]
    linear_combination b*t*ce
  rw [lhs] at cmp
  simp only [G,mul_zero,exp_zero] at cmp
  change b * _ ≤ _
  linarith only [cmp]

theorem envelope {t : ℝ} (ht : |t| ≤ 1/2) :
    exp (-t) ≤ exp (2*t^2) * (1-t) := by
  have m := (abs_le.mp ht).2
  have h := abs_le.mp (abs_exp_sub_one_sub_id_le
    (by rw [abs_neg]; linarith : |-t| ≤ 1))
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (2*t^2))
    (by linarith : 0 ≤ 1-t)
  linarith only [h.2,a,mul_nonneg (by linarith : 0 ≤ 1-2*t) (sq_nonneg t)]

theorem kernel {u t : ℝ} (hu : 0 < u) (ht : |t| ≤ 1/2) :
    (1-exp (-u)) * exp (-t*center u) ≤ exp (2*t^2) * (1-exp (-(1-t)*u)) := by
  have h := mul_le_mul_of_nonneg_left (tangent hu (show t<1 by linarith [(abs_le.mp ht).2]))
    (exp_pos (2*t^2)).le
  have a := mul_le_mul_of_nonneg_right (envelope ht)
    (mul_nonneg (exp_pos (t*(1-center u))).le
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith : -u ≤ 0))))
  rw [show -t*center u = -t+t*(1-center u) by ring,exp_add]
  linarith only [a,h]

def atom (u : ℝ) (j : ℕ) := (1-exp (-u))*exp (-u*j)
def fluct (u : ℝ) (j : ℕ) := u*j - center u

theorem atom_nonneg {u : ℝ} (hu : 0<u) (j : ℕ) : 0 ≤ atom u j :=
  mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (exp_pos _).le

theorem atom_mass (u : ℝ) (m : ℕ) :
    ∑ j : Fin m, atom u j = 1 - exp (-u*m) := by
  rw [Fin.sum_univ_eq_sum_range (atom u)]
  unfold atom
  simp_rw [mul_comm (-u) (_ : ℝ),exp_nat_mul,← Finset.mul_sum]
  rw [mul_neg_geom_sum]

/-- A finite geometric law centred at its *infinite* Boltzmann mean.
    The uniform estimate needs no assertion about partitions. -/
theorem mgf {u t : ℝ} (m : ℕ) (hu : 0 < u) (ht : |t| ≤ 1/2) :
    ∑ j : Fin m, atom u j * exp (t * fluct u j) ≤ exp (2*t^2) := by
  let v := (1-t)*u
  have hv : 0 < v := mul_pos (by linarith [(abs_le.mp ht).2]) hu
  have each (j : Fin m) : atom u j * exp (t * fluct u j) ≤ exp (2*t^2) * atom v j := by
    unfold atom fluct
    rw [mul_assoc,← exp_add,show -u*(j:ℝ) + t*(u*j - center u) =
      -t*center u + -v*j by dsimp [v]; ring,exp_add,← mul_assoc,← mul_assoc]
    have d := kernel hu ht
    rw [neg_mul (1-t)] at d
    exact mul_le_mul_of_nonneg_right d (exp_pos _).le
  refine (Finset.sum_le_sum (fun j _ => each j)).trans ?_
  rw [← Finset.mul_sum,atom_mass]
  exact mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (exp_pos _).le)

abbrev Box (N : ℕ) := Fin N → Fin (N+1)
variable {N : ℕ}

def part (i : Fin N) := i.val+1
def freq (L : ℕ) (i : Fin N) := (part i : ℝ) / (L : ℝ)
def law (L : ℕ) (x : Box N) := ∏ i, atom (freq L i) (x i)
def score (L : ℕ) (a : Fin N → ℝ) (x : Box N) :=
  ∑ i, a i * fluct (freq L i) (x i)
def variance (a : Fin N → ℝ) := ∑ i, 2*(a i)^2

variable {L : ℕ}

theorem freq_pos (h : 0 < L) (i : Fin N) : 0 < freq L i := by
  unfold freq part
  positivity

theorem law_nonneg (h : 0 < L) (x : Box N) : 0 ≤ law L x :=
  Finset.prod_nonneg (fun i _ => atom_nonneg (freq_pos h i) _)

theorem transform (h : 0 < L) (a : Fin N → ℝ) (ha : ∀ i, |a i| ≤ 1/2) :
    ∑ x : Box N, law L x * exp (score L a x) ≤ exp (variance a) := by
  simp only [law,score,variance,exp_sum,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N => Fin (N+1))
        (fun i j => atom (freq L i) j * exp (a i * fluct (freq L i) j))]
  exact Finset.prod_le_prod
    (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (atom_nonneg (freq_pos h i) _) (exp_pos _).le)
    (fun i _ => mgf _ (freq_pos h i) (ha i))

theorem product_lower {ι : Type} (s : Finset ι) (a : ι → ℝ) (h : ∀ i, a i ∈ Set.Icc 0 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1-a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have p := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h i).2)
    linarith only [p,mul_nonneg (h i).1
      (Finset.sum_nonneg (s:=s) (fun j _ => (h j).1))]

theorem mass_lower (h : 0 < L) {D : ℝ} (big : D*L ≤ (N:ℝ)+1) :
    1 - (N:ℝ)*exp (-D) ≤ ∑ x : Box N, law L x := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ : Fin N => Fin (N+1))
        (fun i j => atom (freq L i) j)]
  simp_rw [atom_mass]
  let a := fun i : Fin N => exp (-(freq L i)*((N+1:ℕ):ℝ))
  have ha (i : Fin N) : a i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (freq_pos h i).le) (by positivity))⟩
  apply le_trans _ (product_lower Finset.univ a ha)
  apply sub_le_sub_left
  calc
    _ ≤ ∑ _i : Fin N, exp (-D) := by
      apply Finset.sum_le_sum
      intro i _
      unfold a freq
      apply exp_le_exp.mpr
      rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : (0:ℝ)<L)).mpr
      push_cast
      exact big.trans (le_mul_of_one_le_left (by positivity)
        (by unfold part; norm_cast; omega))
    _ = _ := by simp

def decode (x : Box N) : ℕ → ℕ
  | 0 => 0
  | k+1 => if h : k<N then (x ⟨k,h⟩).val else 0

def deg (x : Box N) := weight N (decode x)
def Z (L N : ℕ) := ∏ i : Fin N, (1-exp (-freq L i))

theorem decode_part (x : Box N) (i : Fin N) : decode x (part i) = (x i).val := by
  simp [part,decode,i.isLt]

theorem total_fin (N : ℕ) (f : ℕ → ℕ) : OPAC038.total N f = ∑ i : Fin N, f (part i) := by
  induction N with
  | zero => simp [OPAC038.total]
  | succ N ih =>
    rw [OPAC038.total,ih,Fin.sum_univ_castSucc]
    rfl

theorem deg_sum (x : Box N) : deg x = ∑ i, part i * (x i).val := by
  unfold deg weight
  simp_rw [total_fin,decode_part]

theorem law_formula (L : ℕ) (x : Box N) :
    law L x = Z L N * exp (-((deg x:ℝ)/L)) := by
  simp only [law,atom,Finset.prod_mul_distrib,← exp_sum,Z,deg_sum]
  push_cast
  rw [Finset.sum_div,← Finset.sum_neg_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold freq
  ring

theorem decode_profile (n : ℕ) (x : Box N) (hn : n ≤ N) :
    Profile n (decode x) ↔ deg x = n := by
  constructor
  · rintro ⟨_,ext,h⟩
    unfold deg weight
    rw [Divisor.extend _ hn (by intro i hi; rw [ext _ hi,mul_zero])]
    exact h
  · intro hx
    have outside (i : ℕ) (hi : n < i) : decode x i = 0 := by
      by_cases h : i ≤ N
      · have b := total_ge N (fun j => j*decode x j) i (by omega) h
        change i*decode x i ≤ deg x at b
        by_contra bad
        have c := Nat.mul_le_mul_left i (show 1 ≤ decode x i by omega)
        omega
      · cases i with
        | zero => rfl
        | succ j => simp [decode,show ¬j<N by omega]
    refine ⟨rfl,outside,?_⟩
    unfold deg weight at hx
    rw [Divisor.extend _ hn (by intro i hi; rw [outside _ hi,mul_zero])] at hx
    exact hx

theorem encode_profile {n : ℕ} (hn : n ≤ N) (f : ℕ → ℕ) (hf : Profile n f) :
    ∃ x : Box N, decode x = f := by
  have cap (i : Fin N) : f (part i) < N+1 := by
    by_cases h : part i ≤ n
    · have b := total_ge n (fun j => j*f j) (part i) (by unfold part; omega) h
      change part i*f (part i) ≤ weight n f at b
      rw [hf.2.2] at b
      have a := Nat.mul_le_mul_right (f (part i)) (show 1≤part i by unfold part; omega)
      omega
    · rw [hf.2.1 _ (by omega)]; omega
  refine ⟨fun i => ⟨f (part i),cap i⟩,?_⟩
  funext k
  cases k with
  | zero => exact hf.1.symm
  | succ k =>
    by_cases hk : k<N
    · simp [decode,hk,part]
    · simp [decode,hk,hf.2.1 (k+1) (by omega)]

theorem fiber (L n : ℕ) (hn : n ≤ N) (bad : (ℕ → ℕ) → Bool) :
    (∑ x ∈ (Finset.univ.filter fun x : Box N => deg x = n ∧ bad (decode x) = true), law L x) =
    (((columns n).filter bad).length:ℝ) * (Z L N * exp (-((n:ℝ)/L))) := by
  classical
  let t := ((columns n).filter bad).toFinset
  have h (f : ℕ → ℕ) : f ∈ t ↔ Profile n f ∧ bad f = true := by
    simp only [t,List.mem_toFinset,List.mem_filter,mem_columns]
  have cnt : t.card = ((columns n).filter bad).length :=
    List.toFinset_card_of_nodup ((columns_nd n).filter _)
  rw [← cnt,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_bij (fun x _ => decode x) ?_ ?_ ?_ ?_
  · intro x hx
    exact (h _).mpr ⟨(decode_profile n x hn).mpr (mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2⟩
  · intro x _ y _ e
    funext i
    apply Fin.ext
    simpa only [decode_part] using congrFun e (part i)
  · intro f hf
    obtain ⟨a,b⟩ := (h f).mp hf
    obtain ⟨x,hx⟩ := encode_profile hn f a
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(decode_profile _ _ hn).mp (hx.symm ▸ a),
      by rw [hx];exact b⟩,hx⟩
  · intro x hx
    rw [law_formula,(mem_filter.mp hx).2.1]

end OPAC038.Tilt
