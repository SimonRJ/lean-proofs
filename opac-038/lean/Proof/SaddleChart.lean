import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import AnalyticHeights
import CombinedIntegral
import ContourLimit

noncomputable section
open MeasureTheory Real Finset UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038
open Torus Torus.Chart Torus.Spread Torus.Deformation Tilt Tilt.Growth Tilt.Sweep
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace Pivot

/-!
A smooth periodic family in relative angles. A mode is a frequency and
two node indices. The matrices below use coordinates in turns.
-/
variable {r : ℕ}
abbrev Mode (r : ℕ) := Fin r × Fin r × ℤ

def mode (m : Mode r) (x : T r) :=
  wave 1 m.1 m.2.2 x * wave 1 m.2.1 (-m.2.2) x

def mult (m : Mode r) (j : Fin r) :=
  turn * (m.2.2:ℂ) * ((1 : Mat r) m.1 j - (1 : Mat r) m.2.1 j)

theorem mode_cont (m : Mode r) : Continuous (mode m) :=
  (wave_cont _ _ _).mul (wave_cont _ _ _)

theorem mode_norm (m : Mode r) (x : T r) : ‖mode m x‖ = 1 := by
  simp only [mode,wave,dif_pos (Fin.isLt _),Pi.one_apply,Units.val_one,one_zpow,one_mul,
    norm_mul,fourier_apply,Circle.norm_coe,mul_one]

theorem mode_zero (m : Mode r) : mode m 0 = 1 := by
  simp [mode,wave]

theorem mode_move (m : Mode r) (x : T r) (j : Fin r) (t : ℝ) :
    mode m (x + axis j t) = mode m x * Complex.exp (mult m j * t) := by
  unfold mode
  rw [move_axis,move_axis,mul_mul_mul_comm,← Complex.exp_add]
  unfold mult
  push_cast
  ring_nf

theorem mode_grad (m : Mode r) (j : Fin r) :
    Along axis j (mode m) (fun x => mode m x * mult m j) := by
  intro x t
  simp_rw [mode_move]
  have a := (((hasDerivAt_id' t).ofReal_comp.const_mul (mult m j)).cexp).const_mul (mode m x)
  apply a.congr_deriv
  rw [Complex.ofReal_one]
  ring

structure Series (r : ℕ) where
  support : Finset (Mode r)
  coeff : Fin r → Mode r → ℂ

namespace Series
variable (F : Series r)

def shift (i : Fin r) (x : T r) :=
  ∑ m ∈ F.support, F.coeff i m * (mode m x - 1)

def first (i j : Fin r) (x : T r) :=
  ∑ m ∈ F.support, F.coeff i m * (mode m x * mult m j)

def jac (x : T r) : Mat r := Matrix.of fun i j => (1 : Mat r) i j + F.first i j x

def second (x : T r) : Hess r := fun i j k =>
  ∑ m ∈ F.support, F.coeff i m * (mode m x * mult m k * mult m j)

theorem grad (i j : Fin r) :
    Along axis j (F.shift i) (F.first i j) := by
  intro x t
  exact HasDerivAt.sum (u:=F.support)
    (A:=fun m y => F.coeff i m * (mode m (x + axis j y) - 1))
    (fun m _ => ((mode_grad m j x t).sub_const 1).const_mul (F.coeff i m))

theorem hessian (i j k : Fin r) :
    Along axis k (F.first i j) (fun x => F.second x i j k) := by
  intro x t
  exact HasDerivAt.sum (u:=F.support)
    (A:=fun m y => F.coeff i m * (mode m (x + axis k y) * mult m j))
    (fun m _ => ((mode_grad m k x t).mul_const (mult m j)).const_mul (F.coeff i m))

def smooth : Smooth r where
  d := F.shift
  J := F.jac
  second := F.second
  cont i := continuous_finset_sum _ fun m _ =>
    continuous_const.mul ((mode_cont m).sub continuous_const)
  grad i j := by simpa only [jac,Matrix.of_apply,add_sub_cancel_left] using F.grad i j
  closed := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      exact continuous_const.add (continuous_finset_sum _ fun m _ =>
        continuous_const.mul ((mode_cont m).mul continuous_const))
    · intro i j k x t
      exact (F.hessian i j k x t).const_add ((1 : Mat r) i j)
    · intro i j k
      exact continuous_finset_sum _ fun m _ =>
        continuous_const.mul (((mode_cont m).mul continuous_const).mul continuous_const)
    · intro x i j k
      exact sum_congr rfl fun m _ => by ring

end Series

/-- A smooth deformation is an exact approximant to itself. This embedding
    keeps the limit interface available for nonsmooth displacement fields. -/
def asLimit (D : Smooth r) (ρ : Radii) : Limit.Data r where
  seq _ := Deformation.param D ρ
  R := Deformation.radial D ρ
  J := (Deformation.param D ρ).jac
  major x := ‖(Deformation.param D ρ).jac x‖
  C i k := ‖(⟨_, (Deformation.param D ρ).cont i k⟩ : C(T r,ℂ))‖
  cont i := by
    by_cases e : i < r
    · simp only [Deformation.radial,dif_pos e,Units.val_mul,Units.val_mk0]
      exact continuous_const.mul (continuous_const.mul (D.cont ⟨i,e⟩)).cexp
    · simp only [Deformation.radial,dif_neg e];exact continuous_const
  ji := (Deformation.param D ρ).intJac
  mi := (Deformation.param D ρ).intJac.norm
  bound _ := Filter.Eventually.of_forall (fun _ => le_rfl)
  waveBound _ x i k := ContinuousMap.norm_coe_le_norm
    (⟨_, (Deformation.param D ρ).cont i k⟩ : C(T r,ℂ)) x
  radii := Filter.Eventually.of_forall (fun _ _ => tendsto_const_nhds)
  jacobians := Filter.Eventually.of_forall (fun _ => tendsto_const_nhds)

def slot : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::ks, i => if i < c then 0 else slot ks (i-c)+1

theorem slot_le (ks : List ℕ) (i : ℕ) (h : i < ks.sum) : slot ks i < ks.length := by
  induction ks generalizing i with
  | nil => simp at h
  | cons c ks ih =>
    rw [slot,List.length_cons]
    rw [List.sum_cons] at h
    split
    · omega
    · exact Nat.succ_lt_succ (ih _ (by omega))

def depth (M : ℕ) (ks : List ℕ) (i : ℕ) :=
  Saddle.delta M (ks.length-1) (slot ks i)
def base (M : ℕ) (ks : List ℕ) : Radii :=
  fun i => Units.mk0 (Complex.exp (-(depth M ks i:ℂ))) (Complex.exp_ne_zero _)

def chart (M : ℕ) (ks : List ℕ) (D : Smooth r) : Param r :=
  Limit.param (asLimit D (base M ks))

theorem chart_moments (M : ℕ) (ks : List ℕ) (D : Smooth r) (e : Character.Exp) :
    (∫ x, mon ((chart M ks D).radius x) e x * (chart M ks D).jac x) =
      (Character.delta r e : ℂ) := Limit.moments (asLimit D (base M ks)) e

variable {u n M : ℕ} {ks : List ℕ}

theorem tiny (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    {i : ℕ} (hi : i < ks.sum) : 0 ≤ depth M ks i ∧ depth M ks i ≤ 1/1000 := by
  have b := Saddle.large h S
  have m : 0 < M := by have := big_M S;omega
  have p : (1:ℝ) ≤ M := by exact_mod_cast m
  have v : 1000000000 ≤ (M:ℝ) := by
    unfold Saddle.T at b
    linarith only [b,log_le_self (Nat.cast_nonneg (α:=ℝ) M)]
  unfold depth
  by_cases e : slot ks i = 0
  · simp [e,Saddle.delta]
  have sl := slot_le ks i hi
  have le : (slot ks i:ℝ) ≤ ((ks.length-1:ℕ):ℝ)+1 := by
    have z : slot ks i ≤ ks.length-1 := by omega
    linarith only [show (slot ks i:ℝ) ≤ ↑(ks.length-1:ℕ) by exact_mod_cast z]
  have ex : -(2:ℝ)/3+slot ks i/(3*(((ks.length-1:ℕ):ℝ)+1)) ≤ -(1/3:ℝ) := by
    have a : (slot ks i:ℝ)/(3*(((ks.length-1:ℕ):ℝ)+1)) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)];linarith
    linarith
  rw [Saddle.delta,if_neg e]
  refine ⟨by positivity,(rpow_le_rpow_of_exponent_le p ex).trans ?_⟩
  rw [rpow_neg (by positivity),← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [← rpow_mul_natCast (by positivity),show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
  linarith only [v]

def angle (x : T r) (i : Fin r) : ℂ := fourier 1 (x i)
def drift (M : ℕ) (ks : List ℕ) (D : Smooth r) (i : Fin r) (x : T r) :=
  -(depth M ks i:ℂ) + turn * D.d i x

def Small (D : Smooth r) : Prop := ∀ i x, ‖turn * D.d i x‖ ≤ 1/1000

theorem forward (M : ℕ) (ks : List ℕ) (D : Smooth r) (x : T r) (i : Fin r) :
    entry (chart M ks D) 1 x i = Complex.exp (drift M ks D i x) * angle x i := by
  change wave (Deformation.radial D (base M ks) x) i 1 x = _
  simp only [wave,dif_pos i.isLt,zpow_one,Deformation.radial,Units.val_mul,
    base,Units.val_mk0,drift,Complex.exp_add,angle]

theorem angle_norm (x : T r) (i : Fin r) : ‖angle x i‖ = 1 := by
  simp only [angle,fourier_apply,Circle.norm_coe]

theorem near_angle (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : ks.sum = r) {D : Smooth r} (sm : Small D) (x : T r) (i : Fin r) :
    ‖entry (chart M ks D) 1 x i - angle x i‖ ≤ 1/250 := by
  obtain ⟨p,a⟩ := tiny h S (ks:=ks) (i:=i) (by rw [len];exact i.isLt)
  have q : ‖drift M ks D i x‖ ≤ 1/500 := by
    apply (norm_add_le _ _).trans
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg p]
    linarith only [a,sm i x]
  rw [forward,← sub_one_mul,norm_mul,angle_norm,mul_one]
  apply (Complex.norm_exp_sub_one_le (q.trans (by norm_num))).trans
  linarith

theorem uniform (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : ks.sum = r) {D : Smooth r} (sm : Small D) (x : T r) (i : Fin r) :
    ‖entry (chart M ks D) 1 x i‖ ≤ 3/2 ∧ ‖entry (chart M ks D) (-1) x i‖ ≤ 3/2 := by
  have a := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (near_angle h S len sm x i)))
  rw [angle_norm] at a
  have e := congrArg norm (Spread.inverse (chart M ks D) x i)
  rw [norm_mul,norm_one] at e
  refine ⟨by linarith,?_⟩
  linarith only [mul_le_mul_of_nonneg_left a.1 (norm_nonneg (entry (chart M ks D) (-1) x i)),e,
    norm_nonneg (entry (chart M ks D) (-1) x i)]

def core (r : ℕ) : Set (T r) :=
  {x | ∀ i j : Fin r, ‖angle x i - angle x j‖ < 1/100}

theorem core_open (r : ℕ) : IsOpen (core r) := by
  have a (i : Fin r) : Continuous (fun x : T r => angle x i) :=
    (fourier 1).continuous.comp (continuous_apply _)
  simp only [core,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((a i).sub (a j)).norm continuous_const

theorem core_zero (r : ℕ) : (0 : T r) ∈ core r := by
  intro i j
  simp [angle]

theorem global_near (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : ks.sum = r) {D : Smooth r} (sm : Small D) (x : T r) :
    Near (chart M ks D) x 9 :=
  Cluster.global_bound _ x (fun i => (uniform h S len sm x i).1)
    (fun i => (uniform h S len sm x i).2)

theorem core_near (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : ks.sum = r) {D : Smooth r} (sm : Small D) (x : T r) (hx : x ∈ core r) :
    Near (chart M ks D) x (1/400) := by
  by_cases p : 0 < r
  · let j : Fin r := ⟨0,p⟩
    apply Cluster.local_bound _ x (angle x j) (fun i => (uniform h S len sm x i).2)
    intro i
    apply (norm_sub_le_norm_sub_add_norm_sub _ (angle x i) _).trans
    linarith only [near_angle h S len sm x i,hx i j]
  · intro i
    exact False.elim (by have := i.isLt;omega)

/-- Top indices. The first harmonic of the relative-angle kernel is a
    smooth dispersion statistic, invariant under a common rotation.
    This chart uses the whole top block. It does not implement the
    clipped implicit root or the fixed point transport of the manuscript. -/
def top (ks : List ℕ) (r : ℕ) := univ.filter (fun i : Fin r => slot ks i = 0)
def pairs (ks : List ℕ) (r : ℕ) : Finset (Mode r) :=
  top ks r ×ˢ (top ks r ×ˢ {1})

def pivotSeries (M : ℕ) (ks : List ℕ) (r : ℕ) : Series r where
  support := pairs ks r
  coeff i _ := ((depth M ks i:ℂ) / (2*((pairs ks r).card+1:ℂ))) / turn

def pivot (M : ℕ) (ks : List ℕ) (r : ℕ) := (pivotSeries M ks r).smooth
def path (M : ℕ) (ks : List ℕ) (r : ℕ) := chart M ks (pivot M ks r)

def offset (ks : List ℕ) (x : T r) :=
  (∑ m ∈ pairs ks r, (mode m x - 1)) / (2*((pairs ks r).card+1:ℂ))

theorem displacement (M : ℕ) (ks : List ℕ) (i : Fin r) (x : T r) :
    turn * (pivot M ks r).d i x = (depth M ks i:ℂ) * offset ks x := by
  change turn * (pivotSeries M ks r).shift i x = _
  simp only [Series.shift,pivotSeries,offset,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_assoc, mul_div_cancel₀ _ turn_ne]
  ring

theorem offset_bound (ks : List ℕ) (x : T r) : ‖offset ks x‖ ≤ 1 := by
  have a (m : Mode r) (_ : m ∈ pairs ks r) : ‖mode m x - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [mode_norm,norm_one];norm_num
  have b := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ a)
  rw [nsmul_eq_mul] at b
  have e : (2*((pairs ks r).card+1:ℂ)) = (↑(2*((pairs ks r).card+1:ℝ)):ℂ) := by push_cast;rfl
  rw [offset,norm_div,e,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith only [b]

theorem pivot_small (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : ks.sum = r) : Small (pivot M ks r) := by
  intro i x
  obtain ⟨p,a⟩ := tiny h S (ks:=ks) (i:=i) (by rw [len];exact i.isLt)
  rw [displacement,norm_mul,Complex.norm_real,Real.norm_of_nonneg p]
  exact (mul_le_of_le_one_right p (offset_bound ks x)).trans a

theorem flat_zero (M : ℕ) (ks : List ℕ) (i : Fin r) :
    entry (path M ks r) 1 0 i = Complex.exp (-(depth M ks i:ℂ)) := by
  simp [path,forward,drift,displacement,angle,offset,mode_zero]

theorem pivot_entry (M : ℕ) (ks : List ℕ) (x : T r) (i j : Fin r)
    (h : i ∈ top ks r ∨ j ∉ top ks r) :
    (pivot M ks r).J x i j = (1:Mat r) i j := by
  change (1:Mat r) i j + (pivotSeries M ks r).first i j x = _
  rw [add_eq_left]
  apply sum_eq_zero
  intro m hm
  rcases h with hi|hj
  · have a := (mem_filter.mp hi).2
    simp [pivotSeries,depth,a,Saddle.delta]
  · change m ∈ pairs ks r at hm
    obtain ⟨a,b⟩ := mem_product.mp hm
    have c := (mem_product.mp b).1
    have d : m.1 ≠ j := fun e => hj (e ▸ a)
    have e : m.2.1 ≠ j := fun w => hj (w ▸ c)
    simp [mult,Matrix.one_apply,d,e]

theorem pivot_jac (M : ℕ) (ks : List ℕ) (x : T r) :
    (path M ks r).jac x = 1 := by
  change ((pivot M ks r).J x).det = 1
  rw [Matrix.det_apply',Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · have a (i : Fin r) : (pivot M ks r).J x i i = 1 := by
      rw [pivot_entry _ _ _ _ _ (em _),Matrix.one_apply,if_pos rfl]
    simp [a]
  · intro σ _ ne
    have v : ∃ i, σ i ≠ i := by
      by_contra! w
      exact ne (Equiv.ext w)
    obtain ⟨i,hi⟩ := v
    have w : ∃ j, (pivot M ks r).J x (σ j) j = 0 := by
      by_cases g : i ∈ top ks r
      · refine ⟨σ.symm i,?_⟩
        have u : i ≠ σ.symm i := fun e => hi ((congrArg σ e).trans (σ.apply_symm_apply i))
        rw [Equiv.apply_symm_apply,pivot_entry M ks x i _ (.inl g),Matrix.one_apply,if_neg u]
      · exact ⟨i,by rw [pivot_entry M ks x _ i (.inr g),Matrix.one_apply,if_neg hi]⟩
    obtain ⟨j,hj⟩ := w
    rw [Finset.prod_eq_zero (f:=fun i => (pivot M ks r).J x (σ i) i) (mem_univ j) hj,mul_zero]
  · simp

theorem rotation (ks : List ℕ) (x : T r) (a : UnitAddCircle) :
    offset ks (fun i => x i + a) = offset ks x := by
  unfold offset
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have h (k : ℤ) (i : Fin r) :
      fourier k (x i + a) = fourier k (x i) * fourier k a := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  simp only [mode,wave,dif_pos (Fin.isLt _),Pi.one_apply,Units.val_one,one_zpow,one_mul,h]
  rw [mul_mul_mul_comm,← fourier_add,add_neg_cancel,fourier_zero,mul_one]

theorem path_properties (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : ks.sum = r) :
    MeasurableSet (core r) ∧
    (∀ x, Near (path M ks r) x 9) ∧
    (∀ x ∈ core r, Near (path M ks r) x (1/400)) :=
  ⟨(core_open _).measurableSet,global_near h S len (pivot_small h S len),
    core_near h S len (pivot_small h S len)⟩

end Pivot

open WindowLaw
/-- The explicit relative-angle chart on every adjusted row. The phase
    estimate for the transported chart is a separate question. -/
theorem SaddleChart {u n M : ℕ} (h : Saddle.threshold ≤ u) (S : Joint (index u) n M)
    (t : List ℕ) (g : Recipe M t) (x y : ℕ)
    (a : Tilt.Layout.Built n (plan g (Saddle.analyticHeights h S.toSampling g)) x y) :
    let P := plan g (Saddle.analyticHeights h S.toSampling g)
    let r := rank (P.row x y)
    let D := Pivot.path M P.ks r
    MeasurableSet (Pivot.core r) ∧ (∀ z, Near D z 9) ∧
    (∀ z ∈ Pivot.core r, Near D z (1/400)) ∧ (∀ z, D.jac z = 1) ∧
    (∀ e, (∫ z, mon (D.radius z) e z * D.jac z) = (Character.delta r e:ℂ)) := by
  obtain ⟨m,q,c⟩ := Pivot.path_properties h S.toSampling a.len
  exact ⟨m,q,c,Pivot.pivot_jac _ _,Pivot.chart_moments _ _ _⟩

namespace Pivot

local instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {r : ℕ}

/-- Almost-everywhere convergence in Limit.Data is sufficient to pass the
    nodal inequalities to every point, including the seams of a chart. -/
theorem limit_bound (L : Limit.Data r) (i : Fin r) (k : ℤ)
    (c : T r → ℂ) (hc : Continuous c) (b : ℝ)
    (a : ∀ m x, ‖entry (L.seq m) k x i - c x‖ ≤ b) :
    ∀ x, ‖entry (Limit.param L) k x i - c x‖ ≤ b := by
  let f (x : T r) := ‖entry (Limit.param L) k x i - c x‖
  have cont : Continuous f := (((Limit.param L).cont i k).sub hc).norm
  have eq : (fun x => min (f x) b) = f := by
    apply Measure.eq_of_ae_eq (μ:=volume) _ (cont.min continuous_const) cont
    filter_upwards [L.radii] with x hx
    apply min_eq_left
    refine le_of_tendsto (x:=Filter.atTop) ?_ (Filter.Eventually.of_forall fun m => a m x)
    simp only [f,entry,wave,dif_pos i.isLt,Limit.param]
    exact (((hx i).zpow₀ k (.inl (Units.ne_zero _))).mul_const _).sub_const _ |>.norm
  intro x
  exact min_eq_left_iff.mp (congrFun eq x)

theorem limit_geometry {u n M : ℕ} {ks : List ℕ}
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = r)
    (L : Limit.Data r) (D : ℕ → Smooth r) (sm : ∀ j, Small (D j))
    (eq : ∀ j, L.seq j = Deformation.param (D j) (base M ks)) :
    (∀ x, Near (Limit.param L) x 9) ∧
    (∀ x ∈ core r, Near (Limit.param L) x (1/400)) := by
  have a (k : ℤ) (w : k=1 ∨ k= -1) (x) (i : Fin r) :
      ‖entry (Limit.param L) k x i‖ ≤ 3/2 := by
    have z := limit_bound L i k (fun _ => 0) continuous_const (3/2)
    simp only [sub_zero] at z
    refine z ?_ x
    intro j t
    rw [eq j]
    rcases w with rfl | rfl
    · exact (uniform h S len (sm j) t i).1
    · exact (uniform h S len (sm j) t i).2
  refine ⟨fun x => Cluster.global_bound _ _ (a 1 (.inl rfl) x) (a (-1) (.inr rfl) x),?_⟩
  intro x hx
  by_cases p : 0 < r
  · let k : Fin r := ⟨0,p⟩
    apply Cluster.local_bound _ x (angle x k) (a (-1) (.inr rfl) x)
    intro i
    have b := limit_bound L i 1 (fun y => angle y i)
      ((fourier 1).continuous.comp (continuous_apply _)) (1/250)
      (by intro j t;rw [eq j];exact near_angle h S len (sm j) t i) x
    apply (norm_sub_le_norm_sub_add_norm_sub _ (angle x i) _).trans
    linarith only [b,hx i k]
  · intro i
    exact False.elim (by have := i.isLt;omega)

end Pivot

end OPAC038

namespace OPAC038
/-!
The clipped pivot in real turns. Here R is the physical cutoff divided by
the full period, so the triangular return starts at 1/4 and ends at 1/2.
-/
namespace Clipped
open Set
variable {R x y : ℝ} {N : ℕ}

def saw (R x : ℝ) := min (min x R) (2*R-4*R*x)
def lifted (R x : ℝ) := if 0 ≤ x then saw R x else -saw R (-x)

structure Cut (R : ℝ) : Prop where
  pos : 0 < R
  small : R ≤ 1/16

theorem saw_zero (h : Cut R) : saw R 0 = 0 := by
  unfold saw
  rw [min_eq_left h.pos.le,min_eq_left (by linarith [h.pos])]

theorem odd (h : Cut R) (x : ℝ) : lifted R (-x) = -lifted R x := by
  rcases lt_trichotomy x 0 with p|p|p
  · simp [lifted,not_le.mpr p,neg_nonneg.mpr p.le]
  · simp [p,lifted,saw_zero h]
  · simp [lifted,not_le.mpr (neg_neg_of_pos p),p.le]

theorem linear_pos (h : Cut R) (x : ℝ) (p : 0 ≤ x) (q : x ≤ R) : lifted R x = x := by
  rw [lifted,if_pos p,saw,min_eq_left q,min_eq_left]
  linarith only [q,mul_le_mul_of_nonneg_left (q.trans h.small) h.pos.le,h.pos]

theorem linear (h : Cut R) (x : ℝ) (p : |x| ≤ R) : lifted R x = x := by
  rcases le_total 0 x with a|a
  · exact linear_pos h x a (abs_le.mp p).2
  · have eq := linear_pos h (-x) (neg_nonneg.mpr a) (by rwa [← abs_of_nonpos a])
    rw [odd h] at eq
    exact neg_injective eq

theorem end_pos (h : Cut R) (p : 1/4 ≤ x) : lifted R x = 2*R-4*R*x := by
  rw [lifted,if_pos (by linarith : 0 ≤ x),saw,min_eq_right (by linarith [h.small] : R ≤ x),
    min_eq_right]
  linarith only [mul_le_mul_of_nonneg_left p h.pos.le]

theorem wrap (h : Cut R) (l : -(3:ℝ)/4 ≤ x) (u : x ≤ -1/4) :
    lifted R (x+1) = lifted R x := by
  have a := end_pos h (show 1/4 ≤ -x by linarith)
  rw [odd h] at a
  rw [end_pos h (show 1/4 ≤ x+1 by linarith)]
  linarith only [a]

theorem min_change {a b c d e : ℝ} (p : |a-b| ≤ e) (q : |c-d| ≤ e) :
    |min a c - min b d| ≤ e := by
  obtain ⟨w,v⟩ := abs_le.mp p
  obtain ⟨s,t⟩ := abs_le.mp q
  rw [abs_le]
  rcases le_total a c with h|h <;> rcases le_total b d with g|g <;>
    simp only [min_eq_left, min_eq_right,h,g] <;> constructor <;> linarith

theorem saw_change (h : Cut R) (x y : ℝ) : |saw R x-saw R y| ≤ |x-y| := by
  apply min_change (min_change le_rfl (by rw [sub_self,abs_zero];exact abs_nonneg _))
  rw [show 2*R-4*R*x-(2*R-4*R*y) = -(4*R)*(x-y) by ring,abs_mul,abs_neg,
    abs_of_nonneg (show 0 ≤ 4*R by linarith [h.pos])]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [h.small])

theorem lift_size (h : Cut R) (x : ℝ) : |lifted R x| ≤ |x| := by
  have a (y : ℝ) : |saw R y| ≤ |y| := by
    simpa only [saw_zero h,sub_zero] using saw_change h y 0
  rw [lifted]
  split
  · exact a x
  · rw [abs_neg];simpa using a (-x)

theorem lift_change (h : Cut R) (x y : ℝ) : |lifted R x-lifted R y| ≤ |x-y| := by
  have b := (abs_sub _ _).trans (add_le_add (lift_size h x) (lift_size h y))
  by_cases i : 0 ≤ x <;> by_cases j : 0 ≤ y
  · rw [lifted,lifted,if_pos i,if_pos j];exact saw_change h x y
  · rwa [abs_of_nonneg i,abs_of_neg (not_le.mp j),← sub_eq_add_neg,
      ← abs_of_nonneg (show 0 ≤ x-y by linarith)] at b
  · rw [abs_of_neg (not_le.mp i),abs_of_nonneg j] at b
    rwa [abs_of_neg (show x-y < 0 by linarith),neg_sub,sub_eq_neg_add y]
  · rw [lifted,lifted,if_neg i,if_neg j,neg_sub_neg,abs_sub_comm (saw R (-y))]
    simpa only [neg_sub_neg,abs_sub_comm y] using saw_change h (-x) (-y)

theorem lift_cap (h : Cut R) (hx : |x| ≤ 3/4) : |lifted R x| ≤ R := by
  have a (z : ℝ) (p : 0 ≤ z) (v : z ≤ 3/4) : |saw R z| ≤ R := by
    apply abs_le.mpr
    have := mul_le_mul_of_nonneg_left v h.pos.le
    exact ⟨le_min (le_min (by linarith [h.pos]) (by linarith [h.pos])) (by linarith),
      (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨b,c⟩ := abs_le.mp hx
  rw [lifted]
  split
  · exact a x (by assumption) c
  · rw [abs_neg];exact a _ (by linarith) (by linarith)

def centered (x : ℝ) := toIcoMod (zero_lt_one : (0:ℝ)<1) (-1/2) x
def psi (R x : ℝ) := lifted R (centered x)

theorem rep (x : ℝ) : |centered x| ≤ 1/2 ∧ ∃ z : ℤ, x = centered x + z := by
  have a := (toIcoMod_eq_iff (zero_lt_one : (0:ℝ)<1) (a:=-1/2) (b:=x)
    (c:=centered x)).mp rfl
  obtain ⟨⟨v,w⟩,z,e⟩ := a
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,z,by simpa using e⟩

theorem periodic (R x : ℝ) (z : ℤ) : psi R (x+z) = psi R x := by
  unfold psi centered
  have e := toIcoMod_add_zsmul (zero_lt_one : (0:ℝ)<1) (-1/2) x z
  simpa using congrArg (lifted R) e

theorem chart (h : Cut R) (hx : |x| ≤ 3/4) : psi R x = lifted R x := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  have c (t : ℝ) (a : -1/2 ≤ t) (b : t < 1/2) : psi R t = lifted R t := by
    rw [psi,centered,(toIcoMod_eq_self zero_lt_one).mpr ⟨a,by linarith⟩]
  by_cases a : -1/2 ≤ x
  · by_cases b : x < 1/2
    · exact c _ a b
    · have t := periodic R (x-1) 1
      rw [Int.cast_one,sub_add_cancel,c (x-1) (by linarith) (by linarith)] at t
      exact t.trans (by simpa only [sub_add_cancel] using (wrap h (x:=x-1) (by linarith) (by linarith)).symm)
  · have t := periodic R x 1
    rw [Int.cast_one,c _ (by linarith) (by linarith)] at t
    exact t.symm.trans (wrap h (by linarith) (by linarith))

theorem cap (h : Cut R) (x : ℝ) : |psi R x| ≤ R :=
  lift_cap h ((rep x).1.trans (by norm_num))

theorem local_eq (h : Cut R) (p : |x| ≤ R) : psi R x = x :=
  (chart h (p.trans (by linarith [h.small]))).trans (linear h x p)

theorem psi_change (h : Cut R) (x y : ℝ) : |psi R x-psi R y| ≤ |x-y| := by
  by_cases b : |x-y| ≤ 1/4
  · obtain ⟨cw,j,e⟩ := rep x
    have v : |y-j| ≤ 3/4 := by
      have w : y-j = centered x - (x-y) := by linarith
      rw [w];exact (abs_sub _ _).trans (by linarith)
    have a := periodic R (y-j) j
    rw [sub_add_cancel] at a
    rw [a,chart h v,psi]
    exact (lift_change h _ _).trans (le_of_eq (congrArg abs (by linarith)))
  · exact (abs_sub _ _).trans (by linarith [cap h x,cap h y,h.small])

theorem psi_cont (h : Cut R) : Continuous (psi R) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa [Real.dist_eq] using psi_change h a b

def balance (R : ℝ) (X : Fin N → ℝ) (z : ℝ) := ∑ i, psi R (X i-z)

theorem balance_cont (h : Cut R) (X : Fin N → ℝ) : Continuous (balance R X) :=
  continuous_finset_sum _ fun _ _ => (psi_cont h).comp (continuous_const.sub continuous_id')

structure Patch (R : ℝ) (X : Fin N → ℝ) (c : ℝ) (I : Finset (Fin N)) : Prop where
  npos : 0 < N
  size : 9*N ≤ 10*I.card
  near : ∀ i ∈ I, |X i - c| ≤ R/8

variable {X Y : Fin N → ℝ} {c : ℝ} {I : Finset (Fin N)}

theorem patch_sum (a : Patch R X c I) (F : Fin N → ℝ)
    (q : y ≤ x) (inside : ∀ i ∈ I, x ≤ F i) (outside : ∀ i, y ≤ F i) :
    (N:ℝ)*(9*x+y)/10 ≤ ∑ i, F i := by
  have b : ∀ i ∈ Iᶜ, y ≤ F i := fun i _ => outside i
  have u := add_le_add (sum_le_sum inside) (sum_le_sum b)
  have v : I.card ≤ N := by simpa using card_le_univ I
  rw [sum_add_sum_compl,sum_const,sum_const,card_compl,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub v] at u
  have w : 9*(N:ℝ) ≤ 10*I.card := by exact_mod_cast a.size
  linarith only [u,mul_le_mul_of_nonneg_right w (sub_nonneg.mpr q)]

theorem around (h : Cut R) (a : Patch R X c I) (i : Fin N) (hi : i ∈ I)
    (v : |x-c| ≤ 3*R/4) : psi R (X i-x) = X i-x := by
  apply local_eq h
  rw [show X i-x=(X i-c)-(x-c) by ring]
  exact (abs_sub _ _).trans (by linarith [h.pos,a.near i hi])

theorem slope (h : Cut R) (a : Patch R X c I)
    (v : |x-c| ≤ 3*R/4) (w : |y-c| ≤ 3*R/4) (e : x ≤ y) :
    4*(N:ℝ)*(y-x)/5 ≤ balance R X x - balance R X y := by
  let F := fun i => psi R (X i-x) - psi R (X i-y)
  have k (i : Fin N) (hi : i ∈ I) : y-x ≤ F i := by
    unfold F
    rw [around h a i hi v,around h a i hi w];linarith
  have m (i : Fin N) : -(y-x) ≤ F i := by
    have z := psi_change h (X i-x) (X i-y)
    rw [show X i-x-(X i-y) = y-x by ring,abs_of_nonneg (sub_nonneg.mpr e)] at z
    exact (abs_le.mp z).1
  rw [balance,balance,← sum_sub_distrib]
  change _ ≤ ∑ i, F i
  linarith only [patch_sum a F (x:=y-x) (y:=-(y-x)) (by linarith) k m]

theorem center_error (h : Cut R) (a : Patch R X c I) :
    |balance R X c| ≤ (N:ℝ)*R/4 := by
  let F (i : Fin N) := -|psi R (X i-c)|
  have b : ∀ i ∈ I, -(R/8) ≤ F i := by
    intro i hi
    have z := a.near i hi
    unfold F
    rw [local_eq h (z.trans (by linarith [h.pos]))]
    exact neg_le_neg z
  have d := patch_sum a F (show -R ≤ -(R/8) by linarith [h.pos]) b
    (fun i => neg_le_neg (cap h (X i-c)))
  unfold F at d
  rw [Finset.sum_neg_distrib] at d
  exact (abs_sum_le_sum_abs _ _).trans
    (by linarith only [d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) h.pos.le])

theorem root_exists (h : Cut R) (a : Patch R X c I) :
    ∃ z, |z-c| ≤ R/3 ∧ balance R X z = 0 := by
  have b := center_error h a
  have p := h.pos
  have e : |c-c| ≤ 3*R/4 := by rw [sub_self,abs_zero];linarith
  have l := slope h a (x:=c-R/3) (by rw [abs_le]; constructor <;> linarith) e (by linarith)
  have u := slope h a e (y:=c+R/3) (by rw [abs_le]; constructor <;> linarith) (by linarith)
  have w := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) p.le
  have z : (0:ℝ) ∈ Set.Icc (balance R X (c+R/3)) (balance R X (c-R/3)) := by
    constructor <;> linarith only [l,u,(abs_le.mp b).1,(abs_le.mp b).2,w]
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' (by linarith : c-R/3 ≤ c+R/3)
    (balance_cont h X).continuousOn z
  exact ⟨x,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,eq⟩

theorem root_shift (h : Cut R) (a : Patch R X c I)
    (v : |x-c| ≤ 3*R/4) (w : |y-c| ≤ 3*R/4) :
    4*(N:ℝ)*|x-y|/5 ≤ |balance R X x - balance R X y| := by
  rcases le_total x y with p|p
  · rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr p)]
    exact (slope h a v w p).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr p),abs_sub_comm (balance R X x)]
    exact (slope h a w v p).trans (le_abs_self _)

theorem unique (h : Cut R) (a : Patch R X c I)
    (v : |x-c| ≤ 3*R/4) (w : |y-c| ≤ 3*R/4)
    (l : balance R X x = 0) (u : balance R X y = 0) : x = y := by
  have b := root_shift h a v w
  rw [l,u,sub_zero,abs_zero] at b
  have pn : 0 < (N:ℝ) := by exact_mod_cast a.npos
  by_contra ne
  exact (not_lt_of_ge b) (div_pos (mul_pos (by positivity)
    (abs_pos.mpr (sub_ne_zero.mpr ne))) (by norm_num))

theorem stable (h : Cut R) (a : Patch R X c I)
    (v : |x-c| ≤ 3*R/4) (w : |y-c| ≤ 3*R/4)
    (l : balance R X x = 0) (u : balance R Y y = 0)
    {d : ℝ} (dist : ∀ i, |X i - Y i| ≤ d) : |x-y| ≤ 5*d/4 := by
  have b := root_shift h a v w
  rw [l,abs_sub_comm (0:ℝ),← u] at b
  have z : |balance R X y-balance R Y y| ≤ (N:ℝ)*d := by
    rw [balance,balance,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have t (i : Fin N) (_ : i ∈ Finset.univ) :
        |psi R (X i-y)-psi R (Y i-y)| ≤ d :=
      (psi_change h _ _).trans (by rw [sub_sub_sub_cancel_right];exact dist i)
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_card_nsmul _ _ _ t
  apply le_of_mul_le_mul_left _ (by exact_mod_cast a.npos : 0 < (N:ℝ))
  linarith only [b,z]

theorem independent (h : Cut R) (a : Patch R X c I)
    {c' : ℝ} {J : Finset (Fin N)} (b : Patch R X c' J)
    (v : |x-c| ≤ R/3) (w : |y-c'| ≤ R/3)
    (l : balance R X x = 0) (u : balance R X y = 0) : x = y := by
  have join : (I ∩ J).Nonempty := by
    by_contra z
    have e := Finset.card_union_add_card_inter I J
    rw [Finset.not_nonempty_iff_eq_empty.mp z,Finset.card_empty] at e
    have d := Finset.card_le_univ (I ∪ J)
    rw [Fintype.card_fin] at d
    have := a.size
    have := b.size
    have := a.npos
    omega
  obtain ⟨i,hi⟩ := join
  obtain ⟨k,t⟩ := Finset.mem_inter.mp hi
  have d : |c'-c| ≤ R/4 := by
    rw [show c'-c=(X i-c)-(X i-c') by ring]
    exact (abs_sub _ _).trans (by linarith [a.near i k,b.near i t])
  have e : |y-c| ≤ 3*R/4 := by
    rw [show y-c=(y-c')+(c'-c) by ring]
    exact (abs_add_le _ _).trans (by linarith [h.pos])
  exact unique h a (by linarith [h.pos]) e l u

/-- Real lifts of angles measured in turns. All choices of representatives
    are allowed independently. -/
def CloseMod (x y d : ℝ) := ∃ j : ℤ, |x - (y + j)| ≤ d

structure Arc (R : ℝ) (X : Fin N → ℝ) (c : ℝ) (I : Finset (Fin N)) : Prop where
  npos : 0 < N
  size : 9*N ≤ 10*I.card
  near : ∀ i ∈ I, CloseMod (X i) c (R/8)

theorem balance_int (R : ℝ) (X : Fin N → ℝ) (m : Fin N → ℤ) (p : ℝ) (j : ℤ) :
    balance R (fun i => X i + m i) (p+j) = balance R X p := by
  apply sum_congr rfl
  intro i _
  rw [show X i + m i - (p + j) = (X i-p) + ↑(m i-j) by push_cast;ring,periodic]

theorem lift_patch (a : Arc R X c I) :
    ∃ m : Fin N → ℤ, Patch R (fun i => X i + m i) c I := by
  have e (i) : ∃ j : ℤ, i ∈ I → |X i + j - c| ≤ R/8 := by
    by_cases hi : i ∈ I
    · obtain ⟨z,b⟩ := a.near i hi
      exact ⟨-z,fun _ => by rw [Int.cast_neg,show X i + -↑z - c = X i - (c+z) by ring];exact b⟩
    · exact ⟨0,fun t => (hi t).elim⟩
  choose m hm using e
  exact ⟨m,a.npos,a.size,hm⟩

theorem arc_root (h : Cut R) (a : Arc R X c I) :
    ∃ z, |z-c| ≤ R/3 ∧ balance R X z = 0 := by
  obtain ⟨m,hm⟩ := lift_patch a
  obtain ⟨z,q,e⟩ := root_exists h hm
  have b := balance_int R X m z 0
  rw [Int.cast_zero,add_zero,e] at b
  exact ⟨z,q,b.symm⟩

def Candidate (R : ℝ) (X : Fin N → ℝ) (p : ℝ) :=
  balance R X p = 0 ∧ ∃ c I, Arc R X c I ∧ |p-c| ≤ R/3

theorem overlap {J : Finset (Fin N)} {c' : ℝ} (a : Arc R X c I) (b : Arc R Y c' J) :
    (I ∩ J).Nonempty := by
  by_contra z
  have e := Finset.card_union_add_card_inter I J
  rw [Finset.not_nonempty_iff_eq_empty.mp z,Finset.card_empty] at e
  have d := Finset.card_le_univ (I ∪ J)
  rw [Fintype.card_fin] at d
  have := a.size
  have := b.size
  have := a.npos
  omega

theorem mod_stable (h : Cut R) (a : Candidate R X x) (b : Candidate R Y y)
    {d : ℝ} (small : d ≤ R/6) (dist : ∀ i, CloseMod (X i) (Y i) d) :
    CloseMod x y (5*d/4) := by
  obtain ⟨e,c,I,patch,v⟩ := a
  obtain ⟨e',c',J,patch',v'⟩ := b
  obtain ⟨i,hi⟩ := overlap patch patch'
  obtain ⟨l,t⟩ := Finset.mem_inter.mp hi
  obtain ⟨z,az⟩ := patch.near i l
  obtain ⟨z',bz⟩ := patch'.near i t
  choose m hm using dist
  let j := z' + m i - z
  have cclose : |c'+j-c| ≤ R/4+d := by
    obtain ⟨a₀,a₁⟩ := abs_le.mp az
    obtain ⟨b₀,b₁⟩ := abs_le.mp bz
    obtain ⟨w₀,w₁⟩ := abs_le.mp (hm i)
    unfold j
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have near : |y+j-c| ≤ 3*R/4 := by
    rw [show y+j-c=(y-c')+(c'+j-c) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨k,p⟩ := lift_patch patch
  have left := balance_int R X k x 0
  rw [Int.cast_zero,add_zero,e] at left
  have right := (balance_int R Y (fun i => m i+k i) y j).trans e'
  refine ⟨j,stable h p (by linarith [h.pos] : |x-c| ≤ 3*R/4) near left right ?_⟩
  intro q
  dsimp only
  rw [Int.cast_add,show X q + k q - (Y q + (↑(m q) + ↑(k q))) = X q - (Y q + m q) by ring]
  exact hm q

theorem mod_unique (h : Cut R) (a : Candidate R X x) (b : Candidate R X y) :
    ∃ j : ℤ, x = y+j := by
  obtain ⟨j,p⟩ := mod_stable h a b (d:=0) (by linarith [h.pos]) (fun i => ⟨0,by simp⟩)
  norm_num at p
  exact ⟨j,sub_eq_zero.mp p⟩

theorem rotate (a : Candidate R X x) (s : ℝ) :
    Candidate R (fun i => X i+s) (x+s) := by
  obtain ⟨e,c,I,p,v⟩ := a
  refine ⟨?_,c+s,I,⟨p.npos,p.size,?_⟩,?_⟩
  · simp only [balance,add_sub_add_right_eq_sub] at *
    exact e
  · intro i hi
    obtain ⟨j,w⟩ := p.near i hi
    exact ⟨j,by rw [show X i+s-(c+s+j) = X i-(c+j) by ring];exact w⟩
  · rwa [add_sub_add_right_eq_sub]

open Torus

theorem close_iff {d : ℝ} : CloseMod x y d ↔ dist (x:UnitAddCircle) (y:UnitAddCircle) ≤ d := by
  rw [dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq]
  simp only [inv_one,one_mul,mul_one]
  constructor
  · rintro ⟨j,p⟩
    apply (round_le (x-y) j).trans
    rwa [sub_sub]
  · intro w
    exact ⟨round (x-y),by rwa [← sub_sub]⟩

def turns (X : Fin N → ℝ) : T N := fun i => (X i : UnitAddCircle)

def Active (R : ℝ) (U : T N) :=
  ∃ X c I, turns X = U ∧ Arc R X c I

def Represents (R : ℝ) (U : T N) (p : UnitAddCircle) :=
  ∃ X, ∃ z : ℝ, turns X = U ∧ (z:UnitAddCircle) = p ∧ Candidate R X z

theorem pivot_exists {U : T N} (h : Cut R) (a : Active R U) :
    ∃ z, Represents R U z := by
  obtain ⟨X,c,I,e,k⟩ := a
  obtain ⟨z,v,w⟩ := arc_root h k
  exact ⟨_,X,z,e,rfl,w,c,I,k,v⟩

theorem pivot_stable (h : Cut R) {U V : T N} {p q : UnitAddCircle}
    (a : Represents R U p) (b : Represents R V q) (d : dist U V ≤ R/6) :
    dist p q ≤ 5*dist U V/4 := by
  obtain ⟨X,x,rfl,rfl,v⟩ := a
  obtain ⟨Y,y,rfl,rfl,w⟩ := b
  exact close_iff.mp (mod_stable h v w d
    (fun i => close_iff.mpr (dist_le_pi_dist (turns X) (turns Y) i)))

theorem pivot_unique (h : Cut R) {U : T N} {p q : UnitAddCircle}
    (a : Represents R U p) (b : Represents R U q) : p=q := by
  have e := pivot_stable h a b (by rw [dist_self]; linarith [h.pos])
  rw [dist_self] at e
  exact dist_le_zero.mp (by linarith)

open Classical in
def pivot (R : ℝ) (U : T N) : UnitAddCircle :=
  if e : ∃ z, Represents R U z then choose e else 0

theorem pivot_spec {U : T N} (h : Cut R) (a : Active R U) : Represents R U (pivot R U) := by
  rw [pivot,dif_pos (pivot_exists h a)]
  exact Classical.choose_spec _

theorem pivot_rotate {U : T N} (h : Cut R) (a : Active R U) (s : ℝ) :
    pivot R (fun i => U i + (s:UnitAddCircle)) = pivot R U + (s:UnitAddCircle) := by
  have b : Represents R (fun i => U i + (s:UnitAddCircle))
      (pivot R U + (s:UnitAddCircle)) := by
    obtain ⟨X,x,j,k,t⟩ := pivot_spec h a
    refine ⟨fun i => X i+s,x+s,?_,?_,rotate t s⟩
    · rw [← j];funext i;exact AddCircle.coe_add _ _ _
    · rw [AddCircle.coe_add,k]
  apply pivot_unique h _ b
  obtain ⟨X,x,j,_,_,c,I,t,_⟩ := b
  exact pivot_spec h ⟨X,c,I,j,t⟩

theorem pivot_continuous (h : Cut R) :
    ContinuousOn (pivot (N:=N) R) {U | Active R U} := by
  intro U hu
  rw [Metric.continuousWithinAt_iff]
  intro e pe
  refine ⟨min (R/6) (e/2),lt_min (by linarith [h.pos]) (by linarith),?_⟩
  intro V hv b
  obtain ⟨a,c⟩ := lt_min_iff.mp b
  exact (pivot_stable h (pivot_spec h hv) (pivot_spec h hu) a.le).trans_lt (by linarith)

def radii (U : T N) := {v : ℝ | 0 ≤ v ∧ ∃ (c : UnitAddCircle) (I : Finset (Fin N)),
    9*N ≤ 10*I.card ∧ ∀ i ∈ I, dist (U i) c ≤ v}

def rad (U : T N) := sInf (radii U)

theorem below (U : T N) : BddBelow (radii U) := ⟨0,fun _ h => h.1⟩

theorem exists_radius (U : T N) : (radii U).Nonempty := by
  refine ⟨dist U 0,dist_nonneg,0,Finset.univ,?_,fun i _ => dist_le_pi_dist U 0 i⟩
  rw [card_univ,Fintype.card_fin];omega

theorem rad_nonneg (U : T N) : 0 ≤ rad U := le_csInf (exists_radius U) (fun _ h => h.1)

theorem rad_one (U V : T N) : rad U - dist U V ≤ rad V := by
  apply le_csInf (exists_radius V)
  rintro v ⟨pv,c,I,n,h⟩
  rw [sub_le_iff_le_add]
  apply csInf_le (below U)
  refine ⟨add_nonneg pv dist_nonneg,c,I,n,?_⟩
  intro i hi
  apply (dist_triangle _ (V i) _).trans
  rw [add_comm]
  exact add_le_add (h i hi) (dist_le_pi_dist U V i)

theorem rad_lip (U V : T N) : |rad U - rad V| ≤ dist U V := by
  have a := rad_one V U
  rw [dist_comm V U] at a
  exact abs_le.mpr ⟨by linarith,by linarith [rad_one U V]⟩

theorem lifts (u : UnitAddCircle) : ∃ x : ℝ, (x:UnitAddCircle) = u :=
  QuotientAddGroup.mk_surjective u

theorem active_of_lt (hn : 0 < N) {U : T N} (p : rad U < R/8) : Active R U := by
  obtain ⟨v,⟨_,c,I,size,d⟩,w⟩ := exists_lt_of_csInf_lt (exists_radius U) p
  choose X e using fun i => lifts (U i)
  obtain ⟨z,j⟩ := lifts c
  refine ⟨X,z,I,funext e,hn,size,?_⟩
  intro i hi
  apply close_iff.mpr
  rw [e,j]
  exact (d i hi).trans w.le

def gate (R : ℝ) (U : T N) := max 0 (min 1 (2-16*rad U/R))

theorem gate_unit (R : ℝ) (U : T N) : 0 ≤ gate R U ∧ gate R U ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem gate_full (h : Cut R) {U : T N} (a : rad U ≤ R/16) : gate R U = 1 := by
  have v : 16*rad U/R ≤ 1 := (div_le_iff₀ h.pos).mpr (by linarith)
  rw [gate,min_eq_left (by linarith : 1 ≤ 2-16*rad U/R),max_eq_right zero_le_one]

theorem gate_active (h : Cut R) (hn : 0 < N) {U : T N} (g : gate R U ≠ 0) :
    Active R U := by
  apply active_of_lt hn
  by_contra! v
  have b : 2 ≤ 16*rad U/R := (le_div_iff₀ h.pos).mpr (by linarith)
  exact g (max_eq_left ((min_le_right _ _).trans (by linarith : 2-16*rad U/R ≤ 0)))

theorem gate_lip (h : Cut R) (U V : T N) :
    |gate R U-gate R V| ≤ 16/R*dist U V := by
  have p := h.pos
  have a : |(2-16*rad U/R)-(2-16*rad V/R)| ≤ 16/R*dist U V := by
    rw [show (2-16*rad U/R)-(2-16*rad V/R) = -(16/R)*(rad U-rad V) by ring,
      abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 16/R)]
    exact mul_le_mul_of_nonneg_left (rad_lip U V) (by positivity)
  have v := min_change (a:=1) (b:=1) (by rw [sub_self,abs_zero];positivity) a
  have e (a b : ℝ) : |max 0 a - max 0 b| ≤ |a-b| := by
    rcases le_total 0 a with i|i <;> rcases le_total 0 b with j|j <;>
      simp only [max_eq_left,max_eq_right,i,j] <;>
      first | exact le_rfl | apply abs_le.mpr;constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  exact (e _ _).trans v

/-- Multiply the top displacement by the cutoff, in turns.
    The value of the chosen pivot off the active set drops out. -/
def gated (R : ℝ) (f : UnitAddCircle → ℂ) (U : T N) (i : Fin N) : ℂ :=
  gate R U • f (U i-pivot R U)

variable {K L : ℝ} {f : UnitAddCircle → ℂ}

theorem gated_bound (size : ∀ y, ‖f y‖ ≤ K) (R : ℝ) (U : T N) (i : Fin N) :
    ‖gated R f U i‖ ≤ gate R U * K := by
  rw [gated,norm_smul,Real.norm_eq_abs,abs_of_nonneg (gate_unit R U).1]
  exact mul_le_mul_of_nonneg_left (size _) (gate_unit R U).1

theorem gated_lip (h : Cut R) (pl : 0 ≤ L) (size : ∀ y, ‖f y‖ ≤ K)
    (lip : ∀ x y, ‖f x-f y‖ ≤ L*dist x y) (U V : T N) (i : Fin N) :
    ‖gated R f U i-gated R f V i‖ ≤ (16/R*K + 9/4*L)*dist U V := by
  have pk := (norm_nonneg _).trans (size 0)
  have pd := dist_nonneg (x:=U) (y:=V)
  have g := mul_le_mul_of_nonneg_right (gate_lip h U V) pk
  have l := mul_nonneg pl pd
  have hn : 0 < N := Nat.zero_lt_of_lt i.isLt
  by_cases a : gate R U = 0
  · rw [show gated R f U i = 0 by rw [gated,a,zero_smul],zero_sub,norm_neg]
    rw [a,zero_sub,abs_neg,abs_of_nonneg (gate_unit R V).1] at g
    exact (gated_bound size R V i).trans (by linarith only [g,l])
  by_cases b : gate R V = 0
  · rw [show gated R f V i = 0 by rw [gated,b,zero_smul],sub_zero]
    rw [b,sub_zero,abs_of_nonneg (gate_unit R U).1] at g
    exact (gated_bound size R U i).trans (by linarith only [g,l])
  by_cases d : dist U V ≤ R/6
  · have w := pivot_stable h (pivot_spec h (gate_active h hn a))
      (pivot_spec h (gate_active h hn b)) d
    have e : dist (U i-pivot R U) (V i-pivot R V) ≤ 9/4*dist U V :=
      (dist_sub_sub_le _ _ _ _).trans (by linarith only [dist_le_pi_dist U V i,w])
    have z := (lip _ _).trans (mul_le_mul_of_nonneg_left e pl)
    unfold gated
    apply (norm_sub_le_norm_sub_add_norm_sub _ (gate R V • f (U i-pivot R U)) _).trans
    rw [← sub_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (gate_unit R V).1]
    have t := (mul_le_mul_of_nonneg_left (size (U i-pivot R U))
      (abs_nonneg (gate R U-gate R V))).trans g
    have s := (mul_le_of_le_one_left (norm_nonneg _) (gate_unit R V).2).trans z
    linarith only [t,s]
  · have e : 2 ≤ 16/R*dist U V := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ h.pos).mpr (by linarith [h.pos])
    have z (X : T N) := (gated_bound size R X i).trans
      (mul_le_of_le_one_left pk (gate_unit R X).2)
    exact (norm_sub_le _ _).trans (by linarith only [z U,z V,mul_le_mul_of_nonneg_right e pk,l])

theorem gated_continuous (h : Cut R) (pl : 0 ≤ L) (size : ∀ y, ‖f y‖ ≤ K)
    (lip : ∀ x y, ‖f x-f y‖ ≤ L*dist x y) (i : Fin N) :
    Continuous (fun U : T N => gated R f U i) := by
  have pk := (norm_nonneg _).trans (size 0)
  have pr := h.pos
  apply LipschitzWith.continuous (K:=⟨16/R*K + 9/4*L,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [dist_eq_norm]
  exact gated_lip h pl size lip U V i

/-- A shortest lift of the angular difference. The tie at the antipode
    has no effect on the inlier sum. -/
def rel (u : UnitAddCircle) : ℝ :=
  let t := Classical.choose (lifts u)
  t-round t

theorem cast_rel (u : UnitAddCircle) : (rel u:UnitAddCircle) = u := by
  have z (j : ℤ) : ((j:ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨j,by simp⟩
  simp only [rel,AddCircle.coe_sub,z,sub_zero,Classical.choose_spec (lifts u)]

theorem abs_rel (u : UnitAddCircle) : |rel u| = ‖u‖ := by
  have b := AddCircle.norm_eq (1:ℝ) (x:=Classical.choose (lifts u))
  simpa only [rel,Classical.choose_spec (lifts u),inv_one,one_mul,mul_one] using b.symm

theorem psi_eq (R : ℝ) {a b : ℝ} (e : (a:UnitAddCircle) = (b:UnitAddCircle)) :
    psi R a = psi R b := by
  have w : CloseMod a b 0 := close_iff.mpr (by rw [e,dist_self])
  obtain ⟨j,p⟩ := w
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp p),periodic]

def inside (R : ℝ) (U : T N) : Finset (Fin N) := {i ∈ Finset.univ | dist (U i) (pivot R U) ≤ R}

theorem equilibrium (h : Cut R) {U : T N} (a : Active R U) :
    ∑ i, psi R (rel (U i-pivot R U)) = 0 := by
  obtain ⟨X,z,e,j,b⟩ := pivot_spec h a
  refine Eq.trans ?_ b.1
  apply sum_congr rfl
  intro i _
  apply psi_eq
  rw [cast_rel,AddCircle.coe_sub,j,← e]
  rfl

theorem outliers (h : Cut R) {U : T N} (a : Active R U) :
    10 * (inside R U)ᶜ.card ≤ N := by
  obtain ⟨X,z,e,j,_,c,I,w,b⟩ := pivot_spec h a
  have sub : I ⊆ inside R U := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← j,← e]
    change dist (X i:UnitAddCircle) (z:UnitAddCircle) ≤ R
    have t := close_iff.mp (w.near i hi)
    have s : dist (z:UnitAddCircle) (c:UnitAddCircle) ≤ R/3 :=
      close_iff.mp ⟨0,by simpa using b⟩
    rw [dist_comm (z:UnitAddCircle)] at s
    exact (dist_triangle _ (c:UnitAddCircle) _).trans (by linarith [h.pos])
  rw [Finset.card_compl,Fintype.card_fin]
  have := Finset.card_le_card sub
  have := w.size
  omega

theorem trace_control (h : Cut R) {U : T N} (a : Active R U) :
    |∑ i ∈ inside R U, rel (U i-pivot R U)| ≤ ((inside R U)ᶜ.card:ℝ)*R := by
  let F (i : Fin N) := psi R (rel (U i-pivot R U))
  have t := sum_add_sum_compl (inside R U) F
  rw [show ∑ i, F i = 0 from equilibrium h a] at t
  have e : ∑ i ∈ inside R U, rel (U i-pivot R U) = ∑ i ∈ inside R U, F i := by
    apply sum_congr rfl
    intro i hi
    apply (local_eq h _).symm
    rw [abs_rel,← dist_eq_norm]
    exact (Finset.mem_filter.mp hi).2
  rw [e,eq_neg_of_add_eq_zero_left t,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul ((inside R U)ᶜ) (fun i => |F i|) R
    (fun i _ => cap h _)

theorem narrow_trace (h : Cut R) (hn : 0 < N) {U : T N} (e : rad U ≤ R/16) :
    gate R U = 1 ∧ 10 * (inside R U)ᶜ.card ≤ N ∧
    |∑ i ∈ inside R U, rel (U i-pivot R U)| ≤ ((inside R U)ᶜ.card:ℝ)*R := by
  have a := active_of_lt (R:=R) hn (e.trans_lt (by linarith [h.pos]))
  exact ⟨gate_full h e,outliers h a,trace_control h a⟩

theorem main_pivot (h : Cut R) (hn : 0 < N)
    (s : ∑ i, X i = 0) (b : ∀ i, |X i| ≤ R) (w : rad (turns X) ≤ R/16) :
    pivot R (turns X) = 0 := by
  obtain ⟨v,⟨_,u,J,n,d⟩,hv⟩ := exists_lt_of_csInf_lt (exists_radius (turns X))
    (w.trans_lt (show R/16 < R/12 by linarith [h.pos]))
  let c := rel u
  have e (i : Fin N) : ‖(X i:UnitAddCircle)‖ = |X i| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one];linarith [h.small,b i])
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have pc : |c| ≤ R+R/12 := by
    rw [show |c| = ‖u‖ from abs_rel u,← dist_zero_right]
    apply (dist_triangle _ (turns X k) _).trans
    rw [dist_comm u,dist_zero_right,turns,e]
    have t : dist (X k:UnitAddCircle) u ≤ v := d k hk
    linarith [b k]
  have a (i) (hi : i ∈ J) : |X i-c| ≤ R/12 := by
    have r : |X i-c| ≤ |(1:ℝ)|/2 := by
      rw [abs_one]
      exact (abs_sub _ _).trans (by linarith [h.small,b i])
    rw [← (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr r,AddCircle.coe_sub,
      ← dist_eq_norm,show (c:UnitAddCircle) = u from cast_rel u]
    exact (d i hi).trans hv.le
  have p : Patch R X c J := ⟨hn,n,fun i hi => (a i hi).trans (by linarith [h.pos])⟩
  have f := patch_sum p (fun i => -|X i-c|) (show -(R+(R+R/12)) ≤ -(R/12) by linarith [h.pos])
    (fun i hi => neg_le_neg (a i hi))
    (fun i => neg_le_neg ((abs_sub _ _).trans (add_le_add (b i) pc)))
  rw [sum_neg_distrib] at f
  have z := abs_sum_le_sum_abs (fun i => X i-c) Finset.univ
  rw [sum_sub_distrib,s,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,zero_sub,
    abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at z
  have pos : 0 < (N:ℝ) := by exact_mod_cast hn
  have ct : |(0:ℝ)-c| ≤ R/3 := by
    rw [zero_sub,abs_neg]
    apply le_of_mul_le_mul_left _ pos
    linarith only [z,f,mul_pos pos h.pos]
  have ar : Arc R X c J := ⟨hn,n,fun i hi => ⟨0,by simpa using p.near i hi⟩⟩
  apply pivot_unique h (pivot_spec h ⟨X,c,J,rfl,ar⟩)
  refine ⟨X,0,rfl,by simp,?_,c,J,ar,ct⟩
  refine Eq.trans ?_ s
  apply sum_congr rfl
  intro i _
  rw [sub_zero,local_eq h (b i)]

end Clipped

end OPAC038

namespace OPAC038
namespace Mollify
open Torus Torus.Deformation Torus.Chart Clipped Filter Topology
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r : ℕ}
abbrev E (r : ℕ) := Fin r → ℝ

def pick (U : T r) : E r := fun i => (AddCircle.measurableEquivIoc 1 0 (U i)).1

theorem picked (U : T r) : turns (pick U) = U := by
  funext i
  exact (AddCircle.measurableEquivIoc 1 0).symm_apply_apply (U i)

theorem pick_meas : Measurable (pick (r:=r)) :=
  measurable_pi_lambda _ fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 0).measurable.comp (measurable_pi_apply i))

theorem turns_lip : LipschitzWith 1 (turns (N:=r)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  apply close_iff.mp
  exact ⟨0,by simpa [Real.dist_eq] using dist_le_pi_dist x y i⟩

theorem quotient : IsQuotientMap (turns (N:=r)) := by
  have op : IsOpenMap (turns (N:=r)) := IsOpenMap.piMap
    (f:=fun _ : Fin r => ((↑) : ℝ → UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenMap_coe) (Eventually.of_forall fun _ => lifts)
  exact op.isQuotientMap turns_lip.continuous (fun U => ⟨_,picked U⟩)

def cube (r : ℕ) := Set.univ.pi (fun _ : Fin r => Set.Ioc (0:ℝ) (0+1))

theorem pick_measure : Measure.map (pick (r:=r)) volume = volume.restrict (cube r) := by
  have h : MeasurePreserving (turns (N:=r)) (volume.restrict (cube r)) volume := by
    unfold cube
    rw [show (volume : Measure (E r)) = Measure.pi (fun _ : Fin r => (volume : Measure ℝ)) from rfl,
      Measure.restrict_pi_pi]
    exact measurePreserving_pi _ (fun _ : Fin r => (volume : Measure UnitAddCircle))
      (fun _ => by
        have b := UnitAddCircle.measurePreserving_mk 0
        rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at b
        exact b)
  have eq : (pick (r:=r)) ∘ turns =ᵐ[volume.restrict (cube r)] id := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=cube r)
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
    funext i
    exact congrArg Subtype.val ((AddCircle.measurableEquivIoc 1 0).apply_symm_apply
      ⟨x i,hx i (Set.mem_univ _)⟩)
  calc
    _ = Measure.map pick (Measure.map (turns (N:=r)) (volume.restrict (cube r))) :=
      congrArg (Measure.map pick) h.map_eq.symm
    _ = _ := by rw [Measure.map_map pick_meas h.measurable,Measure.map_congr eq,Measure.map_id]

theorem transfer {P : E r → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ U : T r, P (pick U) := by
  apply ae_of_ae_map pick_meas.aemeasurable (p:=P)
  rw [pick_measure]
  exact ae_restrict_of_ae h

/-- Descent for the displacement and its first two derivatives. -/
def Desc {G : Type} (F : E r → G) := ∀ x y, turns x = turns y → F x = F y

theorem turns_add (x y : E r) : turns (x+y) = turns x + turns y :=
  funext fun _ => AddCircle.coe_add _ _ _

theorem turns_sub (x y : E r) : turns (x-y) = turns x - turns y :=
  funext fun _ => AddCircle.coe_sub _ _ _

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E r → G}

theorem Desc.der (p : Desc F) : Desc (fderiv ℝ F) := by
  intro x y eq
  have e : (fun z => F (x+z)) = fun z => F (y+z) := by
    funext z
    apply p
    rw [turns_add,turns_add,eq]
  have g := congrArg (fun u => fderiv ℝ u (0:E r)) e
  simpa only [fderiv_comp_add_left,add_zero] using g

omit [NormedSpace ℝ G] in
theorem Desc.cont (p : Desc F) (c : Continuous F) : Continuous (fun U => F (pick U)) := by
  apply quotient.continuous_iff.mpr
  convert c using 1
  exact funext fun x => p _ x (picked _)

def vec (j : Fin r) : E r := fun i => if i=j then 1 else 0

theorem turns_line (x : E r) (j : Fin r) (t : ℝ) :
    turns (x+t • vec j) = turns x + axis j t := by
  rw [turns_add]
  congr 1
  funext i
  by_cases e : i=j <;> simp [turns,axis,vec,e]

theorem Desc.line (p : Desc F) (c : Differentiable ℝ F) (U : T r) (j : Fin r) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (pick (U+axis j s)))
      (fderiv ℝ F (pick (U+axis j t)) (vec j)) t := by
  have e (s : ℝ) : turns (pick (U+axis j s)) = turns (pick U+s • vec j) := by
    rw [picked,turns_line,picked]
  have h : HasDerivAt (fun s : ℝ => pick U + s • vec j) (vec j) t := by
    simpa using ((hasDerivAt_id' t).smul_const (vec j)).const_add (pick U)
  simp_rw [fun s => p _ _ (e s),p.der _ _ (e t)]
  exact (c _).hasFDerivAt.comp_hasDerivAt t h

variable (D : Fin r → E r → ℂ)

def matrix (x : E r) : Mat r :=
  Matrix.of fun i j => (1:Mat r) i j + fderiv ℝ (D i) x (vec j)

def hessian (x : E r) : Hess r :=
  fun i j k => fderiv ℝ (fderiv ℝ (D i)) x (vec k) (vec j)

theorem closed_partial (p : ∀ i, Desc (D i)) (c : ∀ i, ContDiff ℝ 2 (D i))
    (i j k : Fin r) (U : T r) (t : ℝ) :
    HasDerivAt (fun s => matrix D (pick (U+axis k s)) i j)
      (hessian D (pick (U+axis k t)) i j k) t := by
  have d : ContDiff ℝ 1 (fderiv ℝ (D i)) := (c i).fderiv_right (by norm_num)
  have a := (p i).der.line (d.differentiable le_rfl) U k t
  exact (((ContinuousLinearMap.apply ℝ ℂ (vec j)).hasFDerivAt.comp_hasDerivAt t a)).const_add
    ((1:Mat r) i j)

def smooth (p : ∀ i, Desc (D i)) (c : ∀ i, ContDiff ℝ 2 (D i)) :
    Smooth r where
  d i U := D i (pick U)
  J U := matrix D (pick U)
  second U := hessian D (pick U)
  cont i := (p i).cont (c i).continuous
  grad i j := by
    intro U t
    simp only [matrix,Matrix.of_apply,add_sub_cancel_left]
    exact (p i).line ((c i).differentiable (by norm_num)) U j t
  closed := by
    refine ⟨?_,closed_partial D p c,?_,?_⟩
    · intro i j
      exact continuous_const.add (((p i).der.cont
        ((c i).continuous_fderiv (by norm_num))).clm_apply continuous_const)
    · intro i j k
      have a : ContDiff ℝ 1 (fderiv ℝ (D i)) := (c i).fderiv_right (by norm_num)
      exact (((p i).der.der.cont (a.continuous_fderiv le_rfl)).clm_apply
        continuous_const).clm_apply continuous_const
    · intro x i j k
      exact (c i).contDiffAt.isSymmSndFDerivAt (by simp) (vec k) (vec j)

/-- A row-sum estimate with a dimension-free constant, even when the
    derivative is real linear and the values are complex. -/
theorem row_norm (A : E r →L[ℝ] ℂ) : ∑ j, ‖A (vec j)‖ ≤ 2*‖A‖ := by
  have part (g : ℂ →L[ℝ] ℝ) (hg : ∀ z, |g z| ≤ ‖z‖) :
      ∑ j, |g (A (vec j))| ≤ ‖A‖ := by
    let s (j) : ℝ := if 0 ≤ g (A (vec j)) then 1 else -1
    have b : ‖∑ j, s j • vec j‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro k
      simp only [Finset.sum_apply,Pi.smul_apply,vec,smul_eq_mul,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,if_true]
      unfold s
      split <;> simp
    have z : ∑ j, |g (A (vec j))| = g (A (∑ j, s j • vec j)) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,map_smul,smul_eq_mul]
      unfold s
      split
      · rename_i p;rw [abs_of_nonneg p,one_mul]
      · rename_i p;rw [abs_of_neg (not_le.mp p),neg_one_mul]
    rw [z]
    exact (le_abs_self _).trans ((hg _).trans ((A.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) b)))
  refine (Finset.sum_le_sum (fun j _ => Complex.norm_le_abs_re_add_abs_im (A (vec j)))).trans ?_
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (part Complex.reCLM Complex.abs_re_le_norm)
    (part Complex.imCLM Complex.abs_im_le_norm)

theorem det_bound (B : Mat r) : ‖B.det‖ ≤ ∏ i, ∑ j, ‖B i j‖ := by
  let V (σ : Fin r → Fin r) := ∏ i, ‖B i (σ i)‖
  let w : Equiv.Perm (Fin r) → (Fin r → Fin r) := fun σ => σ
  rw [← Matrix.det_transpose,Matrix.det_apply',Fintype.prod_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ σ ∈ Finset.univ.image w, V σ)
  · rw [sum_image ((show Function.Injective w from Equiv.coe_fn_injective).injOn)]
    apply Finset.sum_le_sum
    intro σ _
    rw [norm_mul,norm_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
      simp [h,V,w]
  · exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _)

theorem jac_bound (x : E r) (L : ℝ) (b : ∀ i, ‖fderiv ℝ (D i) x‖ ≤ L) :
    ‖(matrix D x).det‖ ≤ (1+2*L)^r := by
  apply (det_bound _).trans
  rw [show (1+2*L)^r = ∏ _ : Fin r, (1+2*L) by simp]
  apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
  intro i _
  apply (sum_le_sum (fun j _ => norm_add_le ((1:Mat r) i j)
    (fderiv ℝ (D i) x (vec j)))).trans
  rw [sum_add_distrib]
  apply add_le_add _ ((row_norm _).trans (by linarith only [b i]))
  simp [Matrix.one_apply,apply_ite norm]

/-- The determinant for real derivatives of periodic complex displacements. -/
def derivDet (d : Fin r → T r → ℂ) (U : T r) :=
  (matrix (fun i => d i ∘ turns) (pick U)).det

def shifted (d : Fin r → T r → ℂ) (ρ : Radii) (U : T r) (i : ℕ) : ℂˣ :=
  if hi : i < r then ρ i * Units.mk0 (Complex.exp (turn * d ⟨i,hi⟩ U))
    (Complex.exp_ne_zero _) else ρ i

theorem det_limit (S : ℕ → Fin r → E r → ℂ)
    (conv : ∀ i, ∀ᵐ x, Tendsto (fun n => fderiv ℝ (S n i) x) atTop
      (𝓝 (fderiv ℝ (D i) x))) :
    ∀ᵐ U : T r, Tendsto (fun n => (matrix (S n) (pick U)).det) atTop
      (𝓝 (matrix D (pick U)).det) := by
  apply transfer (P:=fun x => Tendsto (fun n => (matrix (S n) x).det) atTop
    (𝓝 (matrix D x).det))
  filter_upwards [ae_all_iff.mpr conv] with x hx
  simp only [Matrix.det_apply',matrix,Matrix.of_apply]
  apply tendsto_finset_sum
  intro σ _
  apply tendsto_const_nhds.mul
  apply tendsto_finset_prod
  intro i _
  exact tendsto_const_nhds.add
    (((ContinuousLinearMap.apply ℝ ℂ (vec i)).continuous.tendsto _).comp (hx (σ i)))

theorem wave_bound (A : Smooth r) (ρ : Radii) {K : ℝ}
    (b : ∀ i x, ‖A.d i x‖ ≤ K) (x : T r) (i : Fin r) (k : ℤ) :
    ‖wave (radial A ρ x) i k x‖ ≤ ‖(ρ i:ℂ)^k‖ * Real.exp (‖turn*k‖*K) := by
  rw [form,norm_mul]
  have e : ‖wave ρ i k x‖ = ‖(ρ i:ℂ)^k‖ := by
    simp [wave,i.isLt,fourier_apply]
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [norm_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (b i x) (norm_nonneg _))

variable {L : NNReal} {d : Fin r → T r → ℂ}

theorem det_size (lip : ∀ i, LipschitzWith L (d i)) (U : T r) :
    ‖derivDet d U‖ ≤ (1+2*(L:ℝ))^r := by
  apply jac_bound
  intro i
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=pick U) ((lip i).comp turns_lip)

def assemble (ρ : Radii) (lip : ∀ i, LipschitzWith L (d i))
    (S : ℕ → Smooth r) {K : ℝ}
    (b : ∀ n i x, ‖(S n).d i x‖ ≤ K)
    (a : ∀ n x, ‖((S n).J x).det‖ ≤ (1+2*(L:ℝ))^r)
    (s : ∀ i U, Tendsto (fun n => (S n).d i U) atTop (𝓝 (d i U)))
    (j : ∀ᵐ U, Tendsto (fun n => ((S n).J U).det) atTop (𝓝 (derivDet d U))) :
    Limit.Data r where
  seq n := Deformation.param (S n) ρ
  R := shifted d ρ
  J := derivDet d
  major _ := (1+2*(L:ℝ))^r
  C i k := ‖(ρ i:ℂ)^k‖ * Real.exp (‖turn*k‖*K)
  cont i := by
    by_cases p : i < r
    · simp only [shifted,dif_pos p,Units.val_mul,Units.val_mk0]
      exact continuous_const.mul (continuous_const.mul (lip ⟨i,p⟩).continuous).cexp
    · simp only [shifted,dif_neg p]
      exact continuous_const
  ji := (integrable_const ((1+2*(L:ℝ))^r)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
      (Deformation.det_int (S n).closed).aestronglyMeasurable) j)
    (Eventually.of_forall (det_size lip))
  mi := integrable_const _
  bound n := Eventually.of_forall (a n)
  waveBound n := wave_bound (S n) ρ (b n)
  radii := by
    apply Eventually.of_forall
    intro U i
    simp only [Deformation.param,radial,shifted,dif_pos i.isLt,Units.val_mul,Units.val_mk0]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (s i U)).cexp
  jacobians := j

/-- Smoothing on the covering space. The support of the kernel is
    compact, while the displacement is periodic. -/
def average (w : E r → ℝ) (g : E r → G) (x : E r) := ∫ t, w t • g (x-t)

variable {g : E r → ℂ} {w : E r → ℝ}

theorem avg_desc (w : E r → ℝ) (p : Desc g) : Desc (average w g) := by
  intro x y e
  apply integral_congr_ae
  filter_upwards with t
  have h : g (x-t) = g (y-t) := p _ _ (by rw [turns_sub,turns_sub,e])
  rw [h]

theorem avg_bound [CompleteSpace G] {f : E r → G} {b : ℝ}
    (hw : Integrable w) (nn : ∀ t, 0 ≤ w t) (mass : ∫ t, w t = 1)
    (bd : ∀ x, ‖f x‖ ≤ b) (x : E r) : ‖average w f x‖ ≤ b := by
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (b:=∫ t, w t * b)
  · apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hw.mul_const b)
    filter_upwards with t
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nn t)]
    exact mul_le_mul_of_nonneg_left (bd _) (nn t)
  · rw [integral_mul_const,mass,one_mul]

theorem diff_local (lip : LipschitzWith L g) : LocallyIntegrable (fderiv ℝ g) := by
  apply (continuous_const (y:=(L:ℝ))).locallyIntegrable.mono
    (measurable_fderiv ℝ g).aestronglyMeasurable
  filter_upwards with x
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) lip

theorem avg_fderiv (lip : LipschitzWith L g) (diff : ∀ᵐ x, DifferentiableAt ℝ g x)
    (cw : Continuous w) (supp : HasCompactSupport w) (x : E r) :
    fderiv ℝ (average w g) x = average w (fderiv ℝ g) x := by
  let H := fun y t => w t • g (y-t)
  have c (y : E r) : Continuous (H y) :=
    cw.smul (lip.continuous.comp (continuous_const.sub continuous_id'))
  have hi : Integrable (H x) := (c x).integrable_of_hasCompactSupport
    (supp.smul_right (f':=fun t => g (x-t)))
  have m : MeasurePreserving (fun t : E r => x-t) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜:=ℝ) (F:=H)
    (F':=fun t => w t • fderiv ℝ g (x-t)) (bound:=fun t => ‖w t‖ * (L:ℝ))
    zero_lt_one (fun y _ => (c y).aestronglyMeasurable) hi ?_ ?_
    ((cw.integrable_of_hasCompactSupport supp).norm.mul_const _) ?_).2.fderiv
  · exact (cw.measurable.smul ((measurable_fderiv ℝ g).comp m.measurable)).aestronglyMeasurable
  · filter_upwards with t y _
    unfold H
    rw [← smul_sub,norm_smul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [sub_sub_sub_cancel_right] using lip.norm_sub_le (y-t) (x-t)
  · filter_upwards [m.quasiMeasurePreserving.ae diff] with t ht
    exact (ht.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const t)).const_smul (w t)

def bump (r n : ℕ) : ContDiffBump (0:E r) where
  rIn := (1/((n:ℝ)+1))/2
  rOut := 1/((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

def kernel (r n : ℕ) := (bump r n).normed volume

theorem shrink (r : ℕ) : Tendsto (fun n => (bump r n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem radius_ratio (r : ℕ) : ∀ᶠ n in atTop, (bump r n).rOut ≤ 2*(bump r n).rIn :=
  Eventually.of_forall fun n => by simp only [bump];linarith

theorem regular (cg : Continuous g) (n : ℕ) :
    ContDiff ℝ 2 (average (kernel r n) g) :=
  (bump r n).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (n:=2) (bump r n).contDiff_normed cg.locallyIntegrable

theorem kernel_bound [CompleteSpace G] {f : E r → G} {b : ℝ} (bd : ∀ x, ‖f x‖ ≤ b) (n : ℕ) (x : E r) :
    ‖average (kernel r n) f x‖ ≤ b :=
  avg_bound (bump r n).integrable_normed (bump r n).nonneg_normed
    (bump r n).integral_normed bd x

theorem kernel_lim (cg : Continuous g) (x : E r) :
    Tendsto (fun n => average (kernel r n) g x) atTop (𝓝 (g x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (μ:=volume) (shrink r) cg x

theorem kernel_der (lip : LipschitzWith L g) (diff : ∀ᵐ x, DifferentiableAt ℝ g x) (n : ℕ) (x : E r) :
    fderiv ℝ (average (kernel r n) g) x = average (kernel r n) (fderiv ℝ g) x :=
  avg_fderiv lip diff (bump r n).continuous_normed (bump r n).hasCompactSupport_normed x

theorem kernel_der_bound (lip : LipschitzWith L g) (diff : ∀ᵐ x, DifferentiableAt ℝ g x)
    (n : ℕ) (x : E r) : ‖fderiv ℝ (average (kernel r n) g) x‖ ≤ L := by
  rw [kernel_der lip diff]
  exact kernel_bound (fun _ => norm_fderiv_le_of_lipschitz ℝ lip) n x

theorem kernel_der_lim (lip : LipschitzWith L g) (diff : ∀ᵐ x, DifferentiableAt ℝ g x) :
    ∀ᵐ x, Tendsto (fun n => fderiv ℝ (average (kernel r n) g) x) atTop (𝓝 (fderiv ℝ g x)) := by
  simp_rw [kernel_der lip diff]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (shrink r) (radius_ratio r) (diff_local lip)

def approx (d : Fin r → T r → ℂ) (n : ℕ) (i : Fin r) :=
  average (kernel r n) (d i ∘ turns)

theorem lifted_lip (lip : ∀ i, LipschitzWith L (d i)) (i : Fin r) :
    LipschitzWith L (d i ∘ turns) := by simpa using (lip i).comp turns_lip

def path (lip : ∀ i, LipschitzWith L (d i)) (n : ℕ) : Smooth r :=
  smooth (approx d n) (fun i => avg_desc _ (fun _ _ e => congrArg (d i) e))
    (fun i => regular (lifted_lip lip i).continuous n)

theorem bounded (d : Fin r → T r → ℂ) (c : ∀ i, Continuous (d i)) :
    ∃ b : ℝ, ∀ i x, ‖d i x‖ ≤ b := by
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi (fun i => c i)).continuousOn
  exact ⟨b,fun i x => (norm_le_pi_norm (fun j => d j x) i).trans (hb x (Set.mem_univ _))⟩

theorem approx_bound (lip : ∀ i, LipschitzWith L (d i)) {b : ℝ}
    (bd : ∀ i x, ‖d i x‖ ≤ b) (n : ℕ) (i : Fin r) (U : T r) :
    ‖(path lip n).d i U‖ ≤ b :=
  kernel_bound (f:=d i ∘ turns) (fun x => bd i (turns x)) n (pick U)

theorem approx_lim (lip : ∀ i, LipschitzWith L (d i)) (i : Fin r) (U : T r) :
    Tendsto (fun n => (path lip n).d i U) atTop (𝓝 (d i U)) := by
  have z := kernel_lim (lifted_lip lip i).continuous (pick U)
  rw [Function.comp_apply,picked] at z
  exact z

def data (ρ : Radii) (lip : ∀ i, LipschitzWith L (d i)) : Limit.Data r :=
  let diff : ∀ i, ∀ᵐ x, DifferentiableAt ℝ (d i ∘ turns) x :=
    fun i => (lifted_lip lip i).ae_differentiableAt
  assemble ρ lip (path lip)
    (approx_bound lip (Classical.choose_spec (bounded d (fun i => (lip i).continuous))))
    (fun n U => jac_bound (approx d n) (pick U) L
      (fun i => kernel_der_bound (lifted_lip lip i) (diff i) n _))
    (approx_lim lip) (det_limit (fun i => d i ∘ turns) (approx d)
      (fun i => kernel_der_lim (lifted_lip lip i) (diff i)))

def chart (ρ : Radii) (lip : ∀ i, LipschitzWith L (d i)) :=
  Limit.param (data ρ lip)

theorem lipschitz_moments (ρ : Radii) (lip : ∀ i, LipschitzWith L (d i)) (e : Character.Exp) :
    (∫ x, mon (shifted d ρ x) e x * derivDet d x) = (Character.delta r e:ℂ) :=
  Limit.moments (data ρ lip) e

open Tilt Tilt.Growth Tilt.Sweep Torus.Spread

theorem chart_geometry {u n M : ℕ} {ks : List ℕ}
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = r)
    (lip : ∀ i, LipschitzWith L (d i)) {K : ℝ} (size : ∀ i x, ‖d i x‖ ≤ K)
    (small : ‖turn‖*K ≤ 1/1000) :
    (∀ x, Near (chart (Pivot.base M ks) lip) x 9) ∧
    (∀ x ∈ Pivot.core r, Near (chart (Pivot.base M ks) lip) x (1/400)) := by
  apply Pivot.limit_geometry h S len (data (Pivot.base M ks) lip) (path lip) _ (fun _ => rfl)
  intro j i U
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (approx_bound lip size j i U) (norm_nonneg _)).trans small

/- The same clipped pivot can move later nodes. Their inputs need
    not belong to the collection used in the balance equation. -/
variable {N : ℕ} {R K : ℝ}

def field (hn : N ≤ r) (R : ℝ) (F : Fin r → UnitAddCircle → ℂ) (i : Fin r) (U : T r) :=
  let X : T N := U ∘ Fin.castLE hn
  gate R X • F i (U i-pivot R X)

variable {F : Fin r → UnitAddCircle → ℂ}

theorem field_bound (hn : N ≤ r) (R : ℝ) (b : ∀ i y, ‖F i y‖ ≤ K)
    (i : Fin r) (U : T r) : ‖field hn R F i U‖ ≤ K := by
  let X : T N := U ∘ Fin.castLE hn
  change ‖gate R X • F i (U i-pivot R X)‖ ≤ K
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gate_unit R X).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gate_unit R X).2).trans (b i _)

theorem field_change (hn : N ≤ r) (npos : 0 < N) (h : Cut R)
    (b : ∀ i y, ‖F i y‖ ≤ K) (lip : ∀ i, LipschitzWith L (F i))
    (i : Fin r) (U V : T r) :
    ‖field hn R F i U-field hn R F i V‖ ≤ (16/R*K+17/4*L)*dist U V := by
  let j : Fin N := ⟨0,npos⟩
  let X : T N := U ∘ Fin.castLE hn
  let Y : T N := V ∘ Fin.castLE hn
  let f := fun z => F i (z+(U i-X j))
  have d : dist X Y ≤ dist U V :=
    (dist_pi_le_iff dist_nonneg).mpr fun k => dist_le_pi_dist U V (Fin.castLE hn k)
  have a : ∀ x y, ‖f x-f y‖ ≤ L*dist x y := by
    intro x y
    rw [← dist_eq_norm]
    exact ((lip i).dist_le_mul _ _).trans (by rw [dist_add_right])
  have t := gated_lip h L.coe_nonneg (fun _ => b i _) a X Y j
  have se : field hn R F i U = gated R f X j := by
    change gate R X • F i (U i-pivot R X) = _
    rw [gated,show f (X j-pivot R X) = F i (U i-pivot R X) from congrArg (F i) (by abel)]
  have e : ‖gated R f Y j-field hn R F i V‖ ≤ L*(2*dist U V) := by
    change ‖gate R Y • F i (Y j-pivot R Y+(U i-X j))-gate R Y • F i (V i-pivot R Y)‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (gate_unit R Y).1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (gate_unit R Y).2).trans
    rw [← dist_eq_norm]
    apply ((lip i).dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [show Y j-pivot R Y+(U i-X j) = (U i-X j) - (pivot R Y-Y j) by abel,
      show V i-pivot R Y = (V i-Y j) - (pivot R Y-Y j) by abel,dist_sub_right]
    exact (dist_sub_sub_le _ _ _ _).trans (by linarith only [dist_le_pi_dist U V i, (dist_le_pi_dist X Y j).trans d])
  have pk := (norm_nonneg _).trans (b i 0)
  have pr := h.pos
  have v := t.trans (mul_le_mul_of_nonneg_left d (by positivity))
  rw [se]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (gated R f Y j) _).trans
  linarith only [v,e]

theorem field_chart {u n M : ℕ} {ks : List ℕ}
    (hu : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = r)
    (hn : N ≤ r) (npos : 0 < N) (h : Cut R)
    (b : ∀ i y, ‖F i y‖ ≤ K) (lip : ∀ i, LipschitzWith L (F i))
    (small : ‖turn‖*K ≤ 1/1000) :
    ∃ P : Param r, P.radius = shifted (field hn R F) (Pivot.base M ks) ∧
      P.jac = derivDet (field hn R F) ∧
      (∀ U, ‖P.jac U‖ ≤ (1+2*(16/R*K+17/4*L))^r) ∧
      (∀ U, Near P U 9) ∧ (∀ U ∈ Pivot.core r, Near P U (1/400)) := by
  have pk := (norm_nonneg _).trans (b ⟨0,npos.trans_le hn⟩ 0)
  have pr := h.pos
  let C : NNReal := ⟨16/R*K+17/4*L,by positivity⟩
  have pl : ∀ i, LipschitzWith C (field hn R F i) := by
    intro i
    apply LipschitzWith.of_dist_le_mul
    intro U V
    rw [dist_eq_norm]
    exact field_change hn npos h b lip i U V
  exact ⟨chart (Pivot.base M ks) pl,rfl,rfl,det_size pl,
    chart_geometry hu S len pl (field_bound hn R b) small⟩

open WindowLaw

theorem top_le {M n x y : ℕ} {P : Layout.Plan M} (a : Layout.Built n P x y) :
    2^P.k ≤ rank (P.row x y) := by
  rw [← a.len,Layout.Plan.ks,List.sum_cons]
  exact Nat.le_add_right _ _

/-- For the actual top multiplicity and the fitted rank. On the narrow
    region the common gate is one, including on the later nodes. -/
theorem clipped_chart {u n M : ℕ} {P : Layout.Plan M} {x y : ℕ}
    (hu : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (a : Layout.Built n P x y) (h : Cut R)
    {F : Fin (rank (P.row x y)) → UnitAddCircle → ℂ}
    (b : ∀ i z, ‖F i z‖ ≤ K) (lip : ∀ i, LipschitzWith L (F i))
    (small : ‖turn‖*K ≤ 1/1000) :
    let m := rank (P.row x y)
    let D := field (top_le a) R F
    ∃ Q : Param m, Q.radius = shifted D (Pivot.base M P.ks) ∧
      Q.jac = derivDet D ∧ (∀ U, ‖Q.jac U‖ ≤ (1+2*(16/R*K+17/4*L))^m) ∧
      (∀ U, Near Q U 9) ∧ (∀ U ∈ Pivot.core m, Near Q U (1/400)) ∧
      (∀ e, (∫ U, mon (Q.radius U) e U * Q.jac U) = (Character.delta m e:ℂ)) ∧
      (∀ U : T m, let X := U ∘ Fin.castLE (top_le a)
        rad X ≤ R/16 → (∀ i, D i U = F i (U i-pivot R X)) ∧
        10 * (inside R X)ᶜ.card ≤ 2^P.k ∧
        |∑ i ∈ inside R X, rel (X i-pivot R X)| ≤ ((inside R X)ᶜ.card:ℝ)*R) := by
  have hn : 0 < 2^P.k := by positivity
  obtain ⟨Q,radial,det,bound,glob,near⟩ := field_chart hu S a.len (top_le a) hn h b lip small
  refine ⟨Q,radial,det,bound,glob,near,Q.moments,?_⟩
  intro U X narrow
  obtain ⟨e,c,v⟩ := narrow_trace h hn narrow
  refine ⟨?_,c,v⟩
  intro i
  change gate R X • F i (U i-pivot R X) = _
  rw [e,one_smul]

def mean (hn : N ≤ r) : E r →L[ℝ] ℝ :=
  (N:ℝ)⁻¹ • ∑ j : Fin N, ContinuousLinearMap.proj (Fin.castLE hn j)

theorem mean_apply (hn : N ≤ r) (x : E r) :
    mean hn x = (N:ℝ)⁻¹ * ∑ j : Fin N, x (Fin.castLE hn j) := by
  simp [mean,ContinuousLinearMap.sum_apply]

theorem mean_le (hn : N ≤ r) (npos : 0 < N) (x : E r) (q : ℝ)
    (w : ∀ j : Fin N, |x (Fin.castLE hn j)| ≤ q) :
    |mean hn x| ≤ q := by
  have p : 0 < (N:ℝ) := by exact_mod_cast npos
  rw [mean_apply,abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul Finset.univ _ _ (fun j _ => w j)

theorem box_mean (hn : N ≤ r) (npos : 0 < N) (h : Cut R) {x : E r}
    (w : ∀ j : Fin N, |x (Fin.castLE hn j)| ≤ R/16) :
    let X := turns x ∘ Fin.castLE hn
    gate R X = 1 ∧ pivot R X = (mean hn x : UnitAddCircle) := by
  let Y := x ∘ Fin.castLE hn
  have a : Arc R Y 0 Finset.univ := by
    refine ⟨npos, by rw [card_univ,Fintype.card_fin];omega,?_⟩
    intro i _
    exact ⟨0,by simp only [Int.cast_zero,add_zero,sub_zero]; exact (w i).trans (by linarith [h.pos])⟩
  have n : rad (turns Y) ≤ R/16 := by
    apply csInf_le (below _)
    refine ⟨by linarith [h.pos],((0:ℝ):UnitAddCircle),Finset.univ,a.size,?_⟩
    intro i _
    exact close_iff.mp ⟨0,by simpa using w i⟩
  have m := mean_le hn npos x _ w
  refine ⟨gate_full h n,pivot_unique h (pivot_spec h ⟨Y,0,Finset.univ,rfl,a⟩) ?_⟩
  refine ⟨Y,mean hn x,rfl,rfl,?_,0,Finset.univ,a,by rw [sub_zero];linarith [h.pos]⟩
  have p : 0 < (N:ℝ) := by exact_mod_cast npos
  unfold balance
  have lin (i : Fin N) : psi R (Y i-mean hn x) = Y i-mean hn x :=
    local_eq h ((abs_sub _ _).trans (by change |x (Fin.castLE hn i)| + _ ≤ _;linarith [w i,h.pos]))
  simp_rw [lin]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mean_apply,
    ← mul_assoc,mul_inv_cancel₀ p.ne',one_mul,Y,Function.comp_apply,sub_self]

theorem rad_rotate (U : T N) (s : UnitAddCircle) :
    rad (fun i => U i + s) = rad U := by
  have e : radii (fun i => U i + s) = radii U := by
    ext v
    constructor
    · rintro ⟨p,c,I,m,w⟩
      refine ⟨p,c-s,I,m,?_⟩
      intro i hi
      rw [← dist_add_right (U i) _ s,sub_add_cancel]
      exact w i hi
    · rintro ⟨p,c,I,m,w⟩
      refine ⟨p,c+s,I,m,?_⟩
      intro i hi
      exact (dist_add_right _ _ _).le.trans (w i hi)
  unfold rad
  rw [e]

def offset (hn : N ≤ r) (x : E r) : E N := fun j => x (Fin.castLE hn j) - mean hn x

def Interior (hn : N ≤ r) (R : ℝ) (x : E r) :=
  rad (turns (offset hn x)) < R/16 ∧ ∀ j, |offset hn x j| < R

theorem offset_sum (hn : N ≤ r) (npos : 0 < N) (x : E r) :
    ∑ j, offset hn x j = 0 := by
  have p : 0 < (N:ℝ) := by exact_mod_cast npos
  simp only [offset,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mean_apply,
    ← mul_assoc,mul_inv_cancel₀ p.ne',one_mul,sub_self]

theorem interior_mean (hn : N ≤ r) (npos : 0 < N) (h : Cut R) {x : E r} (w : Interior hn R x) :
    let X := turns x ∘ Fin.castLE hn
    gate R X = 1 ∧ pivot R X = (mean hn x : UnitAddCircle) := by
  have a := active_of_lt (R:=R) npos (w.1.trans (by linarith [h.pos]))
  have e : turns x ∘ Fin.castLE hn =
      fun j => turns (offset hn x) j + (mean hn x:UnitAddCircle) := by
    funext j
    simp [turns,offset,AddCircle.coe_sub]
  dsimp only
  rw [e,pivot_rotate h a,main_pivot h npos (offset_sum hn npos x) (fun j => (w.2 j).le) w.1.le,
    zero_add]
  exact ⟨gate_full h (by rw [rad_rotate];exact w.1.le),rfl⟩

theorem interior_nhds (hn : N ≤ r) {x : E r} (w : Interior hn R x) :
    ∀ᶠ y in 𝓝 x, Interior hn R y := by
  have c : Continuous (offset hn) := continuous_pi fun i =>
    (continuous_apply (Fin.castLE hn i)).sub (mean hn).continuous
  have cr : LipschitzWith 1 (rad (N:=N)) := by
    apply LipschitzWith.of_dist_le_mul
    intro U V
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact rad_lip U V
  apply Eventually.and
  · exact (cr.continuous.comp (turns_lip.continuous.comp c)).continuousAt.eventually
      (gt_mem_nhds w.1)
  · apply Filter.eventually_all.mpr
    intro j
    exact ((continuous_apply j).comp c).abs.continuousAt.eventually (gt_mem_nhds (w.2 j))

theorem origin_interior (hn : N ≤ r) (h : Cut R) : Interior hn R 0 := by
  have z : offset hn 0 = 0 := by ext; simp [offset]
  unfold Interior
  rw [z]
  have v : rad (turns (0 : E N)) ≤ 0 := by
    apply csInf_le (below _)
    refine ⟨le_rfl,0,Finset.univ,by rw [card_univ,Fintype.card_fin];omega,?_⟩
    intro i _
    simp [turns]
  exact ⟨by linarith [h.pos],fun _ => by simpa using h.pos⟩

theorem local_field (hn : N ≤ r) (npos : 0 < N) (h : Cut R) {x : E r}
    (w : Interior hn R x)
    (F : Fin r → UnitAddCircle → ℂ) (i : Fin r) :
    (field hn R F i ∘ turns) =ᶠ[𝓝 x]
      (fun y => F i ((y i-mean hn y:ℝ):UnitAddCircle)) := by
  filter_upwards [interior_nhds hn w] with y hy
  obtain ⟨a,b⟩ := interior_mean hn npos h hy
  simp only [Function.comp_apply,field,a,b,one_smul,AddCircle.coe_sub]
  rfl

theorem local_entry (hn : N ≤ r) (npos : 0 < N) (h : Cut R) {x : E r}
    (w : Interior hn R x)
    (i j : Fin r) {a : ℂ}
    (df : HasDerivAt (fun t : ℝ => F i (t:UnitAddCircle)) a (x i - mean hn x)) :
    matrix (fun k => field hn R F k ∘ turns) x i j =
      (1 + a) * (1:Mat r) i j - a * (mean hn (vec j):ℂ) := by
  let A : E r →L[ℝ] ℝ := ContinuousLinearMap.proj i - mean hn
  have d : HasDerivAt (fun t : ℝ => F i (t:UnitAddCircle)) a (A x) := df
  have z := (d.hasFDerivAt.comp x A.hasFDerivAt).congr_of_eventuallyEq
    (local_field hn npos h w F i)
  rw [matrix,Matrix.of_apply,z.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,Complex.real_smul]
  simp only [A,ContinuousLinearMap.sub_apply,ContinuousLinearMap.proj_apply,
    Matrix.one_apply,Complex.ofReal_sub]
  by_cases b : i=j <;> simp [vec,b] <;> ring

theorem weight_pos (hn : N ≤ r) (j : Fin r) : 0 ≤ mean hn (vec j) := by
  rw [mean_apply]
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro k _
  unfold vec
  split <;> norm_num

theorem weight_sum (hn : N ≤ r) (npos : 0 < N) : ∑ j, mean hn (vec j) = 1 := by
  rw [← map_sum]
  have e : ∑ j : Fin r, vec j = (1:E r) := by
    funext i
    simp [vec,Finset.sum_apply]
  rw [e,mean_apply]
  have p : 0 < (N:ℝ) := by exact_mod_cast npos
  simp [inv_mul_cancel₀ p.ne']

open Matrix

def perturb (u v : Fin r → ℂ) (s : Finset (Fin r)) : Mat r :=
  Matrix.of fun i j => (1:Mat r) i j + if i ∈ s then u i * v j else 0

theorem perturb_insert (u v : Fin r → ℂ) (s : Finset (Fin r)) (a : Fin r) (h : a ∉ s) :
    perturb u v (insert a s) =
      (perturb u v s).updateRow a (perturb u v s a + u a • v) := by
  ext i j
  by_cases e : i=a <;> simp [updateRow_apply,e,perturb,h]

theorem perturbed_row (u v : Fin r → ℂ) (s : Finset (Fin r)) (i : Fin r) (hi : i ∉ s) :
    ((perturb u v s).updateRow i v).det = v i := by
  induction s using Finset.induction_on with
  | empty =>
    have one : perturb u v ∅ = 1 := by ext; simp [perturb]
    have e : ∑ j, v j • (1:Mat r) j = v := by
      funext j
      simp [Finset.sum_apply,Matrix.one_apply]
    have t := det_updateRow_sum (1:Mat r) i v
    rw [e,det_one,smul_eq_mul,mul_one] at t
    rw [one]; exact t
  | @insert a s ha ih =>
    obtain ⟨ne,k⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
    let B := (perturb u v s).updateRow i v
    have e : (perturb u v (insert a s)).updateRow i v =
        B.updateRow a (B a + u a • B i) := by
      rw [perturb_insert u v s a ha]
      ext l j
      by_cases p : l=i
      · subst l; simp [B,updateRow_apply,ne]
      · simp [B,updateRow_apply,p,(Ne.symm ne)]
    rw [e,det_updateRow_add_smul_self B (Ne.symm ne),ih k]

theorem det_perturb (u v : Fin r → ℂ) (s : Finset (Fin r)) :
    (perturb u v s).det = 1 + ∑ i ∈ s, u i * v i := by
  induction s using Finset.induction_on with
  | empty =>
    have one : perturb u v ∅ = 1 := by ext; simp [perturb]
    simp [one]
  | @insert a s ha ih =>
    rw [perturb_insert _ _ _ _ ha,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,
      perturbed_row u v s a ha,ih,Finset.sum_insert ha]
    ring

def correction (hn : N ≤ r) (a : Fin r → ℂ) :=
  ∑ j, (mean hn (vec j):ℂ)/(1+a j)

theorem correction_eq (hn : N ≤ r) (npos : 0 < N) (a : Fin r → ℂ)
    (z : ∀ j, 1+a j ≠ 0) :
    correction hn a = 1 + ∑ j, (-a j/(1+a j)) * (mean hn (vec j):ℂ) := by
  have e : ∑ j, (mean hn (vec j):ℂ) = 1 := by exact_mod_cast weight_sum hn npos
  unfold correction
  conv_rhs => lhs;rw [← e]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  field_simp [z j]
  ring

theorem local_jacobian (hn : N ≤ r) (npos : 0 < N) (h : Cut R) {x : E r}
    (w : Interior hn R x)
    {a : Fin r → ℂ}
    (df : ∀ i, HasDerivAt (fun t : ℝ => F i (t:UnitAddCircle)) (a i) (x i - mean hn x))
    (z : ∀ j, 1+a j ≠ 0) :
    derivDet (field hn R F) (turns x) = (∏ i, (1+a i)) * correction hn a := by
  let u := fun j => -a j/(1+a j)
  let v := fun j => (mean hn (vec j):ℂ)
  have eq : matrix (fun i => field hn R F i ∘ turns) (pick (turns x)) =
      diagonal (fun i => 1+a i) * perturb u v Finset.univ := by
    ext i j
    have p : Desc (field hn R F i ∘ turns) := fun _ _ e => congrArg (field hn R F i) e
    have t := local_entry hn npos h w i j (df i)
    simp only [matrix,Matrix.of_apply] at t ⊢
    rw [p.der _ x (picked _),t,diagonal_mul]
    simp only [perturb,Matrix.of_apply,mem_univ,if_true,u,v]
    field_simp [z i]
    ring
  rw [derivDet,eq,det_mul,det_diagonal,det_perturb,correction_eq hn npos a z]

theorem away_zero {a : ℂ} (b : ‖a‖ ≤ 1/2) : 1/2 ≤ ‖1+a‖ := by
  have p := norm_sub_norm_le (1:ℂ) (-a)
  rw [norm_one,norm_neg,sub_neg_eq_add] at p
  linarith

theorem correction_close (hn : N ≤ r) (npos : 0 < N) {a : Fin r → ℂ}
    {ε : ℝ} (p : ε ≤ 1/2) (b : ∀ i, ‖a i‖ ≤ ε) :
    ‖correction hn a-1‖ ≤ 2*ε := by
  have v (j) := away_zero ((b j).trans p)
  have z (j) : 1+a j ≠ 0 := norm_pos_iff.mp (by linarith [v j])
  rw [correction_eq hn npos a z,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ j, (2*ε)*mean hn (vec j))
  · apply sum_le_sum
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos hn j),norm_div,norm_neg]
    apply mul_le_mul_of_nonneg_right _ (weight_pos hn j)
    rw [div_le_iff₀ (by linarith [v j] : 0 < ‖1+a j‖)]
    linarith only [b j,mul_le_mul_of_nonneg_left (v j) ((norm_nonneg _).trans (b j))]
  · rw [← Finset.mul_sum,weight_sum hn npos,mul_one]

end Mollify

end OPAC038
