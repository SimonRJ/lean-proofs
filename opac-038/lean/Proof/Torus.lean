import EqualBlock
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate
namespace OPAC038.Torus
open Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one
local instance circleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! A real product torus with unit Haar probability, one circle for each
    variable. A complex unit is a nonzero radius, with an optional phase. -/
abbrev T (r : ℕ) := UnitAddTorus (Fin r)
abbrev Radii := ℕ → ℂˣ
variable {r : ℕ}

def wave (ρ : Radii) (i : ℕ) (j : ℤ) (x : T r) : ℂ :=
  if h : i < r then (ρ i : ℂ)^j * fourier j (x ⟨i,h⟩) else 1

def mon (ρ : Radii) (e : Exp) (x : T r) :=
  ∏ i : Fin r, wave ρ i (-(e i)) x

theorem wave_cont (ρ : Radii) (i : ℕ) (j : ℤ) :
    Continuous (wave (r:=r) ρ i j) := by
  unfold wave
  by_cases h : i<r
  · simp only [dif_pos h]
    exact continuous_const.mul ((fourier j).continuous.comp (continuous_apply _))
  · simp only [dif_neg h]; exact continuous_const

theorem mon_cont (ρ : Radii) (e : Exp) :
    Continuous (mon (r:=r) ρ e) :=
  continuous_finset_prod _ (fun i _ => wave_cont ρ i _)

theorem wave_add (ρ : Radii) (i : ℕ) (a b : ℤ) (x : T r) :
    wave ρ i (a+b) x = wave ρ i a x * wave ρ i b x := by
  unfold wave
  split
  · rw [zpow_add₀ (Units.ne_zero _),fourier_add]; ring
  · simp

theorem translate (ρ : Radii) (i : ℕ) (k : ℤ) (e : Exp) (x : T r) :
    mon ρ (shift e i (-k)) x = mon ρ e x * wave ρ i k x := by
  classical
  unfold mon
  let t (j : Fin r) := if i=j.val then wave ρ i k x else 1
  have z : ∏ j : Fin r, t j = wave ρ i k x := by
    by_cases h : i<r
    · rw [Finset.prod_eq_single (⟨i,h⟩ : Fin r)]
      · simp [t]
      · intro j _ hj
        exact if_neg (fun h' => hj (Fin.ext h'.symm))
      · simp
    · have a (j : Fin r) : t j = 1 :=
        if_neg (show i≠j.val by omega)
      simp [a,wave,h]
  rw [← z,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases b : i=j.val
  · subst i
    simp only [t,shift,if_true,neg_add,neg_neg,wave_add]
  · simp [t,shift,b]

def coeff (ρ : Radii) (f : T r → ℂ) (e : Exp) :=
  ∫ x, mon ρ e x * f x

def models (ρ : Radii) (f : T r → ℂ) (a : Coeff) :=
  Continuous f ∧ ∀ e, coeff ρ f e = (a e : ℂ)

theorem origin (ρ : Radii) : models ρ (fun _ : T r => (1:ℂ)) (delta r) := by
  refine ⟨continuous_const,?_⟩
  intro e
  classical
  let v : Fin r → ℤ := fun i => e i
  let z : ℂ := ∏ i : Fin r, (ρ i : ℂ)^(-e i)
  have m (x : T r) : mon ρ e x = z * conj (mFourier v x) := by
    rw [← mFourier_neg]
    simp only [mon,wave,dif_pos (Fin.isLt _),mFourier,ContinuousMap.coe_mk,
      Pi.neg_apply,z,v,Finset.prod_mul_distrib]
  have orth := orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin r)) v 0
  simp only [mFourierLp,ContinuousMap.inner_toLp,mFourier_zero,
    ContinuousMap.one_apply,one_mul] at orth
  unfold coeff
  simp only [m,mul_one,integral_const_mul]
  rw [orth]
  have test : (List.range r).all (fun i => e i == 0) = true ↔ v=0 := by
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
    constructor
    · intro h; funext i; exact h i i.isLt
    · intro h i hi; exact congrFun h ⟨i,hi⟩
  unfold delta
  by_cases h : v=0
  · have eq (i : Fin r) : e i=0 := congrFun h i
    simp [test,h,z,eq]
  · simp [test,h]

variable {ρ : Radii} {f g : T r → ℂ} {a b : Coeff}

theorem integrable (hf : Continuous f) (ρ : Radii) (e : Exp) :
    Integrable (fun x => mon ρ e x * f x) :=
  ((mon_cont ρ e).mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem subtract (hf : models ρ f a) (hg : models ρ g b) :
    models ρ (fun x => f x-g x) (fun e => a e-b e) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  intro e
  simp only [coeff,mul_sub,integral_sub (integrable hf.1 ρ e) (integrable hg.1 ρ e),
    Int.cast_sub]
  exact congrArg₂ (· - ·) (hf.2 e) (hg.2 e)

theorem plus (hf : models ρ f a) (hg : models ρ g b) :
    models ρ (fun x => f x+g x) (fun e => a e+b e) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro e
  simp only [coeff,mul_add,integral_add (integrable hf.1 ρ e) (integrable hg.1 ρ e),
    Int.cast_add]
  exact congrArg₂ (· + ·) (hf.2 e) (hg.2 e)

theorem shift_model (hf : models ρ f a) (i : ℕ) (k : ℤ) :
    models ρ (fun x => wave ρ i k x * f x) (fun e => a (shift e i (-k))) := by
  refine ⟨(wave_cont _ _ _).mul hf.1,?_⟩
  intro e
  rw [← hf.2]; simp only [coeff,translate,mul_assoc]

def engine (ρ : Radii) (xs : List ℕ) (k : ℤ) (x : T r) :=
    (xs.map fun i => wave ρ i k x).sum

theorem multiply (hf : models ρ f a) (k : ℤ) (xs : List ℕ) :
    models ρ (fun x => engine ρ xs k x * f x)
      (fun e => (xs.map (fun i => a (shift e i (-k)))).sum) := by
  induction xs with
  | nil =>
    simp only [engine,List.map_nil,List.sum_nil,zero_mul]
    exact ⟨continuous_const,by intro e; simp [coeff]⟩
  | cons i xs ih =>
    simp only [engine,List.map_cons,List.sum_cons,add_mul]
    exact plus (shift_model hf i k) ih

def S (ρ : Radii) (k : ℤ) (x : T r) := engine ρ (List.range r) k x

theorem power_model (hf : models ρ f a) (k : ℤ) :
    models ρ (fun x => S ρ k x * f x) (power r k a) :=
  multiply hf k (List.range r)

def weyl (ρ : Radii) (p : Pair) (x : T r) :=
    1 - wave ρ p.1 (-1) x * wave ρ p.2 1 x

theorem weyl_model (hf : models ρ f a) (p : Pair) :
    models ρ (fun x => weyl ρ p x * f x) (step a p) := by
  have h := subtract hf (shift_model (shift_model hf p.2 1) p.1 (-1))
  simpa only [weyl,sub_mul,one_mul,mul_assoc,step,weylPair,neg_neg] using h

def discriminant (ρ : Radii) (ps : List Pair) (x : T r) :=
    (ps.map fun p => weyl ρ p x).prod

theorem factors (hf : models ρ f a) (ps : List Pair) :
    models ρ (fun x => discriminant ρ ps x * f x) (act ps a) := by
  induction ps generalizing f a with
  | nil =>
    simpa only [discriminant,List.map_nil,List.prod_nil,one_mul,act,List.foldl_nil] using hf
  | cons p ps ih =>
    have e : (fun x => discriminant (r:=r) ρ (p::ps) x * f x) =
             (fun x => discriminant ρ ps x * (weyl ρ p x * f x)) := by
      funext x
      simp only [discriminant,List.map_cons,List.prod_cons]
      ring
    rw [e]
    exact ih (weyl_model hf p)

theorem init_model (r : ℕ) (ρ : Radii) :
    models ρ (discriminant (r:=r) ρ (roots r)) (inside r) := by
  rw [act_inside]
  simpa only [mul_one] using factors (origin (r:=r) ρ) (roots r)

theorem repeated (hf : models ρ f a) (k : ℤ) (d : ℕ) :
    models ρ (fun x => (S ρ k x)^d * f x) (iterate (power r k) a d) := by
  induction d with
  | zero => simpa [iterate] using hf
  | succ d ih =>
    simp only [iterate,pow_succ',mul_assoc]
    exact power_model ih k

def highProduct (ρ : Radii) (μ : ℕ → ℕ) : ℕ → T r → ℂ
  | 0,_ => 1
  | n+1,x => S ρ (↑(n+2 : ℕ)) x ^ (μ (n+2)) * highProduct ρ μ n x

theorem higher_model (r : ℕ) (ρ : Radii) (μ : ℕ → ℕ) (n : ℕ) :
    models ρ (fun x : T r => highProduct ρ μ n x * discriminant ρ (roots r) x)
        (higherBase r μ n) := by
  induction n with
  | zero => simpa [highProduct,higherBase] using init_model r ρ
  | succ n ih =>
    simp only [highProduct,higherBase,mul_assoc]
    exact repeated ih _ _

def polynomial (ρ : Radii) (n : ℕ) (μ : ℕ → ℕ) (x : T r) :=
  (S ρ 1 x)^(μ 1-1) * highProduct ρ μ (n-1) x * discriminant ρ (roots r) x

theorem exact_base (r : ℕ) (ρ : Radii) (n : ℕ) (μ : ℕ → ℕ) :
    models ρ (polynomial (r:=r) ρ n μ) (base n r μ) := by
  have h := repeated (higher_model r ρ μ (n-1)) 1 (μ 1-1)
  unfold polynomial
  simpa only [mul_assoc,base] using h

open WindowLaw

def weight (ρ : Radii) (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (x : T (rank row)) : ℂ :=
  mon ρ (target row) x *
    (discriminant ρ (reverseAll 0 ks) x * polynomial ρ n μ x)

def probe (ρ : Radii) (x : T r) : ℂ := S ρ (-1) x * S ρ 1 x

theorem integral_A (ρ : Radii) (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks) :
    (∫ x, weight ρ n μ row ks x) = (mass ks : ℂ) * (A n row μ : ℂ) := by
  have h := (factors (exact_base (rank row) ρ n μ) (reverseAll 0 ks)).2 (target row)
  rw [(paired n row ks μ lim same).1] at h
  simpa only [coeff,Int.cast_mul,Int.cast_natCast] using h

theorem integral_B (ρ : Radii) (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks) :
    (∫ x, probe ρ x * weight ρ n μ row ks x) = (mass ks : ℂ) * (B n row μ : ℂ) := by
  have h := (factors (power_model (power_model (exact_base (rank row) ρ n μ) 1) (-1))
    (reverseAll 0 ks)).2 (target row)
  rw [(paired n row ks μ lim same).2] at h
  rw [← Int.cast_natCast (R:=ℂ),← Int.cast_mul,← h]
  unfold coeff
  apply integral_congr_ae
  filter_upwards with x
  unfold weight probe
  ring

theorem weight_cont (ρ : Radii) (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ) :
    Continuous (weight ρ n μ row ks) :=
  (mon_cont _ _).mul (factors (exact_base (rank row) ρ n μ) (reverseAll 0 ks)).1

theorem probe_cont (ρ : Radii) : Continuous (probe (r:=r) ρ) := by
  have c (k : ℤ) : Continuous (S (r:=r) ρ k) := by
    simpa using (power_model (origin (r:=r) ρ) k).1
  exact (c _).mul (c _)

theorem character_integral (ρ : Radii) (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (last : row.getLast?=some 1) (hm : 1≤μ 1)
    (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks) :
    (∫ x, ((μ 1 : ℂ) - probe ρ x) * weight ρ n μ row ks x) =
      (mass ks : ℂ) * (value n row μ : ℂ) := by
  have h := weight_cont ρ n μ row ks
  have c := ((continuous_const (y:=(μ 1:ℂ))).mul h).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  have d := ((probe_cont ρ).mul h).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  simp only [sub_mul, integral_sub c d]
  rw [integral_const_mul, integral_A _ _ _ _ _ lim same, integral_B _ _ _ _ _ lim same,
    WindowLaw.identity n row μ last hm]
  push_cast
  ring

/- Curves whose moment conditions are independent of all character data. -/
namespace Chart

structure Param (r : ℕ) where
  radius : T r → Radii
  cont : ∀ i j, Continuous (fun x => wave (radius x) i j x)
  jac : T r → ℂ
  intJac : Integrable jac
  moments : ∀ e : Exp, (∫ x, mon (radius x) e x * jac x) = (delta r e : ℂ)

def plain (r : ℕ) (ρ : Radii) : Param r where
  radius := fun _ => ρ
  cont := fun i j => wave_cont ρ i j
  jac := fun _ => 1
  intJac := integrable_const _
  moments := (origin ρ).2

theorem times {g f : T r → ℂ} (gg : Continuous g) (ff : Integrable f) :
    Integrable (fun x => g x * f x) :=
  ff.bdd_mul gg.aestronglyMeasurable ⟨‖(⟨g,gg⟩ : C(T r,ℂ))‖,
     fun x => ContinuousMap.norm_coe_le_norm (⟨g,gg⟩ : C(T r,ℂ)) x⟩

variable {D : Param r}

def kern (D : Param r) (e : Exp) (x : T r) := mon (D.radius x) e x

theorem kc (D : Param r) (e : Exp) : Continuous (kern D e) :=
  continuous_finset_prod (Finset.univ : Finset (Fin r)) (fun i _ => D.cont i (-(e i)))

def integral (D : Param r) (f : T r → ℂ) (e : Exp) :=
  ∫ x, kern D e x * f x

def represents (D : Param r) (f : T r → ℂ) (a : Coeff) :=
  Integrable f ∧ ∀ e, integral D f e = (a e : ℂ)

theorem start (D : Param r) : represents D D.jac (delta r) :=
  ⟨D.intJac,D.moments⟩

theorem combine (hf : represents D f a) (hg : represents D g b) :
    represents D (fun x => f x+g x) (fun e => a e+b e) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro e
  simp only [integral,mul_add,integral_add (times (kc D e) hf.1) (times (kc D e) hg.1),
    Int.cast_add]
  exact congrArg₂ (· + ·) (hf.2 e) (hg.2 e)

theorem minus (hf : represents D f a) (hg : represents D g b) :
    represents D (fun x => f x-g x) (fun e => a e-b e) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  intro e
  simp only [integral,mul_sub,integral_sub (times (kc D e) hf.1) (times (kc D e) hg.1),
    Int.cast_sub]
  exact congrArg₂ (· - ·) (hf.2 e) (hg.2 e)

theorem moved (hf : represents D f a) (i : ℕ) (k : ℤ) :
    represents D (fun x => wave (D.radius x) i k x * f x) (fun e => a (shift e i (-k))) := by
  refine ⟨times (D.cont _ _) hf.1,?_⟩
  intro e
  rw [← hf.2]; simp only [integral,kern,translate,mul_assoc]

theorem move_sum (hf : represents D f a) (k : ℤ) (xs : List ℕ) :
    represents D (fun x => engine (D.radius x) xs k x * f x)
      (fun e => (xs.map (fun i => a (shift e i (-k)))).sum) := by
  induction xs with
  | nil =>
    simp only [engine,List.map_nil,List.sum_nil,zero_mul]
    exact ⟨integrable_const _,by intro e; simp [integral]⟩
  | cons i xs ih =>
    simp only [engine,List.map_cons,List.sum_cons,add_mul]
    exact combine (moved hf i k) ih

theorem ps (hf : represents D f a) (k : ℤ) :
    represents D (fun x => S (D.radius x) k x * f x) (power r k a) :=
  move_sum hf k (List.range r)

theorem root (hf : represents D f a) (p : Pair) :
    represents D (fun x => weyl (D.radius x) p x * f x) (step a p) := by
  have h := minus hf (moved (moved hf p.2 1) p.1 (-1))
  simpa only [weyl,sub_mul,one_mul,mul_assoc,step,weylPair,neg_neg] using h

theorem roots_apply (hf : represents D f a) (ps : List Pair) :
    represents D (fun x => discriminant (D.radius x) ps x * f x) (act ps a) := by
  induction ps generalizing f a with
  | nil =>
    simpa only [discriminant,List.map_nil,List.prod_nil,one_mul,act,List.foldl_nil] using hf
  | cons p ps ih =>
    have e : (fun x => discriminant (D.radius x) (p::ps) x * f x) =
             (fun x => discriminant (D.radius x) ps x * (weyl (D.radius x) p x * f x)) := by
      funext x
      simp only [discriminant,List.map_cons,List.prod_cons]
      ring
    rw [e]
    exact ih (root hf p)

theorem many (hf : represents D f a) (k : ℤ) (d : ℕ) :
    represents D (fun x => (S (D.radius x) k x)^d * f x) (iterate (power r k) a d) := by
  induction d with
  | zero => simpa [iterate] using hf
  | succ d ih =>
    simp only [iterate,pow_succ',mul_assoc]
    exact ps ih k

theorem high (D : Param r) (μ : ℕ → ℕ) (n : ℕ) :
    represents D (fun x => highProduct (D.radius x) μ n x *
      (discriminant (D.radius x) (roots r) x * D.jac x)) (higherBase r μ n) := by
  induction n with
  | zero =>
    simp only [highProduct,one_mul,higherBase,act_inside]
    exact roots_apply (start D) _
  | succ n ih =>
    simp only [highProduct,higherBase,mul_assoc]
    exact many ih _ _

theorem general (D : Param r) (n : ℕ) (μ : ℕ → ℕ) :
    represents D (fun x => polynomial (D.radius x) n μ x * D.jac x) (base n r μ) := by
  have h := many (high D μ (n-1)) 1 (μ 1-1)
  simpa only [polynomial,mul_assoc,base] using h

def density (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (D : Param (rank row)) (x : T (rank row)) :=
  weight (D.radius x) n μ row ks x * D.jac x

def pair (D : Param r) (x : T r) := probe (D.radius x) x

theorem moments_AB (n : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (D : Param (rank row)) (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks) :
    let F := density n μ row ks D
    Integrable F ∧ Integrable (fun x => pair D x * F x) ∧
    (∫ x, F x) = (mass ks : ℂ) * (A n row μ : ℂ) ∧
    (∫ x, pair D x * F x) = (mass ks : ℂ) * (B n row μ : ℂ) := by
  have u := roots_apply (general D n μ) (reverseAll 0 ks)
  have v := roots_apply (ps (ps (general D n μ) 1) (-1)) (reverseAll 0 ks)
  have a := u.2 (target row)
  have b := v.2 (target row)
  rw [(paired n row ks μ lim same).1] at a
  rw [(paired n row ks μ lim same).2] at b
  have ia := times (kc D (target row)) u.1
  have ib := times (kc D (target row)) v.1
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold density
    simpa only [weight,kern,mul_assoc] using ia
  · convert ib using 1
    funext x
    unfold density weight kern pair probe
    ring
  · simpa only [density,weight,integral,kern,mul_assoc,Int.cast_mul,Int.cast_natCast] using a
  · rw [← Int.cast_natCast (R:=ℂ),← Int.cast_mul,← b]
    unfold integral
    apply integral_congr_ae
    filter_upwards with x
    unfold density weight kern pair probe
    ring

end Chart

namespace Spread
open Chart

def entry (D : Param r) (k : ℤ) (x : T r) (i : Fin r) :=
  wave (D.radius x) i k x

theorem inverse (D : Param r) (x : T r) (i : Fin r) :
    entry D (-1) x i * entry D 1 x i = 1 := by
  unfold entry
  rw [← wave_add, show (-1:ℤ)+1=0 by decide]
  simp [wave,i.isLt]

theorem sum_form (ρ : Radii) (x : T r) (k : ℤ) :
    S ρ k x = ∑ i : Fin r, wave ρ i k x := by
  unfold S engine
  rw [Fin.sum_univ_eq_sum_range (fun i => wave ρ i k x)]
  rw [← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext n
  simp

theorem product_formula (D : Param r) (x : T r) :
    pair D x = (∑ i : Fin r, entry D (-1) x i) * ∑ j : Fin r, entry D 1 x j := by
  unfold pair probe
  rw [sum_form,sum_form]
  rfl

theorem center (f g : Fin r → ℂ) (h : ∀ i, f i*g i=1) :
    ∑ i, ∑ j, (f i-f j)*(g j-g i) =
      2 * ((∑ i, f i) * ∑ j, g j - (r:ℂ)^2) := by
  have t (i j : Fin r) : (f i-f j)*(g j-g i)=f i*g j+f j*g i-2 := by
    rw [sub_mul,mul_sub,mul_sub,h,h]; ring
  simp only [t,Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def Near (D : Param r) (x : T r) (c : ℝ) : Prop :=
   ∀ i j : Fin r, ‖entry D (-1) x i-entry D (-1) x j‖ *
     ‖entry D 1 x j-entry D 1 x i‖ ≤ c

theorem quantitative (D : Param r) (x : T r) {c : ℝ} (h : Near D x c) :
    2*‖pair D x-(r:ℂ)^2‖ ≤ (r:ℝ)^2*c := by
  let f := entry D (-1) x
  let g := entry D 1 x
  let term (i j : Fin r) := (f i-f j)*(g j-g i)
  have a : ‖∑ i, ∑ j, term i j‖ ≤ ∑ _i : Fin r, ∑ _j : Fin r, c := by
    apply le_trans (norm_sum_le _ _)
    apply Finset.sum_le_sum
    intro i _
    apply le_trans (norm_sum_le _ _)
    apply Finset.sum_le_sum
    intro j _
    rw [show term i j=(f i-f j)*(g j-g i) from rfl,norm_mul]
    exact h i j
  unfold term at a
  rw [center f g (inverse D x),norm_mul] at a
  rw [product_formula]
  change 2 * ‖(∑ i, f i) * ∑ j, g j - (r:ℂ)^2‖ ≤ _
  have two : ‖(2:ℂ)‖=(2:ℝ) := by norm_num
  simpa only [two, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, pow_two,mul_assoc] using a

/-- A nonnegative reference density on a cluster. None of these data contain A or B. -/
structure Close (D : Param r) (F : T r → ℂ) (U : T r → ℝ) : Prop where
  integrableU : Integrable U
  nonneg : ∀ x, 0 ≤ U x
  positive : 0 < ∫ x, U x
  localSpread : ∀ x, 0 < U x → Near D x (1/400)
  globalSpread : ∀ x, Near D x 9
  error : 1000 * (∫ x, ‖F x - (U x : ℂ)‖) ≤ ∫ x, U x

variable {U : T r → ℝ} {D : Param r} {F : T r → ℂ}

theorem point (h : Close D F U) (x : T r) :
    ‖pair D x * F x-(r:ℂ)^2 * F x‖ ≤
    ((r:ℝ)^2/2) * (U x/400+9*‖F x-(U x:ℂ)‖) := by
  rw [← sub_mul, norm_mul]
  have t := quantitative D x (h.globalSpread x)
  have y : ‖F x‖ ≤ U x + ‖F x - (U x:ℂ)‖ := by
    have b := norm_add_le (U x:ℂ) (F x - (U x:ℂ))
    rw [add_sub_cancel, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)] at b
    exact b
  calc
    _ ≤ ‖pair D x-(r:ℂ)^2‖ * (U x + ‖F x - (U x:ℂ)‖) :=
        mul_le_mul_of_nonneg_left y (norm_nonneg _)
    _ ≤ _ := by
      have u : 2 * ‖pair D x-(r:ℂ)^2‖ * U x ≤ (r:ℝ)^2*(1/400)*U x := by
        by_cases a : 0 < U x
        · exact mul_le_mul_of_nonneg_right (quantitative D x (h.localSpread x a)) a.le
        · have b := (h.nonneg x).antisymm (le_of_not_gt a)
          rw [← b]; simp
      have t' := mul_le_mul_of_nonneg_right t (norm_nonneg (F x-(U x:ℂ)))
      linarith only [u,t']

theorem calc_upper {y u e t : ℝ} (a : y ≤ t^2/2*(u/400+9*e))
    (v : 1000*e ≤ u) (w : 0 < u) : 1000*y ≤ 6*t^2*u := by
  have h₁ := mul_le_mul_of_nonneg_left v (sq_nonneg t)
  have h₂ := mul_nonneg (sq_nonneg t) w.le
  linarith only [a,h₁,h₂]

theorem error_mass {p q : T r → ℝ} (z : ℝ)
    (p0 : Integrable p) (q0 : Integrable q) :
    (∫ x, (z^2/2) * (p x/400 + 9*q x)) =
     z^2/2 * ((∫ x, p x)/400 + 9*(∫ x,q x)) := by
  rw [integral_const_mul, integral_add (p0.div_const (400:ℝ)) (q0.const_mul (9:ℝ)),
      integral_div, integral_const_mul]

theorem bound_by {g f : T r → ℂ} {u : T r → ℝ}
    (hg : Integrable g) (hf : Integrable f) (hu : Integrable u)
    (a : ∀ x, ‖g x - f x‖ ≤ u x) :
    ‖(∫ x, g x)-(∫ x, f x)‖ ≤ ∫ x, u x := by
  rw [← integral_sub hg hf]
  have j : Integrable (fun x => ‖g x - f x‖) := (hg.sub hf).norm
  exact (norm_integral_le_integral_norm (μ:=volume)
    (fun x => g x - f x)).trans (integral_mono j hu a)

theorem asC (hu : Integrable U) : Integrable (fun x => (U x:ℂ)) :=
  hu.ofReal

theorem scaled_error (h : Close D F U) (hf : Integrable F)
    (hp : Integrable (fun x => pair D x * F x)) :
    1000 * ‖(∫ x, pair D x * F x)-(r:ℂ)^2 * (∫ x, F x)‖ ≤
      6 * (r:ℝ)^2 * (∫ x, U x) := by
  have k : Integrable (fun x => ‖F x - (U x:ℂ)‖) :=
    (hf.sub (asC h.integrableU)).norm
  have c : Integrable (fun x => ((r:ℝ)^2/2) * (U x/400+9*‖F x-(U x:ℂ)‖)) :=
    ((h.integrableU.div_const (400:ℝ)).add (k.const_mul (9:ℝ))).const_mul ((r:ℝ)^2/2)
  have b := bound_by hp (hf.const_mul ((r:ℂ)^2)) c (point h)
  rw [integral_const_mul, error_mass _ h.integrableU k] at b
  exact calc_upper b h.error h.positive

theorem real_lower (h : Close D F U) (hf : Integrable F) :
    999 * (∫ x, U x) ≤ 1000 * (∫ x, F x).re := by
  have b := norm_integral_le_integral_norm (μ:=volume) (fun x => F x-(U x:ℂ))
  rw [integral_sub hf (asC h.integrableU),integral_complex_ofReal] at b
  have c := Complex.re_le_norm (-((∫ x, F x)-Complex.ofReal (∫ x, U x)))
  rw [Complex.neg_re,Complex.sub_re,Complex.ofReal_re,norm_neg] at c
  linarith only [b,c,h.error]

theorem numeric {X α β m p q : ℝ} (hX : 0<X) (hm : 0<m)
    (hp : 0≤p) (hq : q≤p)
    (a : 999 * X ≤ 1000 * (m * α))
    (b : 1000 * |m*β-q*(m*α)| ≤ 6 * q * X) :
    0<α ∧ 50*(β-q*α) ≤ p*α ∧ -(p*α) ≤ 50*(β-q*α) := by
  have pos : 0 < m*α := by linarith
  have pos' : 0 < α := pos_of_mul_pos_right pos hm.le
  have lhs := mul_le_mul_of_nonneg_right hq hX.le
  have rhs := mul_le_mul_of_nonneg_left a hp
  obtain ⟨u,v⟩ := abs_le.mp (show |m*β-q*(m*α)| ≤ 6*q*X/1000 by linarith only [b])
  refine ⟨pos',?_,?_⟩
  · apply le_of_mul_le_mul_left _ hm
    linarith only [u,v,lhs,rhs,mul_nonneg hp hX.le]
  · apply le_of_mul_le_mul_left _ hm
    linarith only [u,v,lhs,rhs,mul_nonneg hp hX.le]

theorem good_column (n M : ℕ) (μ : ℕ → ℕ) (row ks : List ℕ)
    (D : Param (rank row)) (lim : ks.sum=rank row) (same : matchesAt (target row) 0 ks)
    (upper : rank row*rank row≤M) (singleton : 1≤μ 1)
    {U : T (rank row) → ℝ} (h : Close D (density n μ row ks D) U) :
    WindowLaw.exception M n row μ = false := by
  obtain ⟨hf,hp,fa,fb⟩ := moments_AB n μ row ks D lim same
  have a := real_lower h hf
  have b := scaled_error h hf hp
  rw [fa] at a
  rw [fa,fb] at b
  have eq (m : ℕ) (j : ℤ) : (m:ℂ)*(j:ℂ)=((m:ℝ)*(j:ℝ):ℝ) := by push_cast; rfl
  rw [eq] at a
  rw [Complex.ofReal_re] at a
  rw [eq,eq] at b
  have sq : (rank row:ℂ)^2=(((rank row:ℝ)^2:ℝ):ℂ) := by push_cast; rfl
  rw [sq,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at b
  have cap : (rank row:ℝ)^2≤M := by rw [pow_two]; exact_mod_cast upper
  have num := numeric h.positive (by exact_mod_cast EqualBlock.positive ks :
      0<(mass ks:ℝ)) (by positivity) cap a b
  rw [pow_two] at num
  have fin : 0<A n row μ ∧
      50*(B n row μ-(rank row:Int)*rank row*A n row μ) ≤ (M:Int)*A n row μ ∧
      -((M:Int)*A n row μ) ≤ 50*(B n row μ-(rank row:Int)*rank row*A n row μ) := by
    exact_mod_cast num
  unfold WindowLaw.exception
  simp only [decide_eq_false_iff_not]
  omega

end Spread

end OPAC038.Torus
