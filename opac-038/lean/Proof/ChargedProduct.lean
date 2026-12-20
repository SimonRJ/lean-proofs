import AngularSurplus
import Damping

/-!
Low-frequency trace product for actual torus nodes and all oriented charged pairs.
The energy of the complementary pairs is retained exactly in the bound.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Pairs
open Sweep Damping Torus Chord
abbrev Edge (r : ℕ) := Fin r × Fin r
variable {r : ℕ} (ρ : Radii) (x : T r)
def angle (e : Edge r) := phase (directions ρ x) e.1 e.2
def product (e : Edge r) := ‖node ρ x e.1‖ * ‖node ρ x e.2‖
def ratio (e : Edge r) := ‖node ρ x e.1‖ / ‖node ρ x e.2‖
def cost (e : Edge r) (k : ℕ) := product ρ x e ^ k * Kernel.dist2 (angle ρ x e) k
def power (k : ℕ) := S ρ k x

theorem symm (e : Edge r) (k : ℕ) : cost ρ x e.swap k = cost ρ x e k := by
  simp only [cost,product,Prod.fst_swap,Prod.snd_swap,Kernel.dist2,angle,dist]
  rw [norm_sub_rev,mul_comm ‖node ρ x e.2‖]

theorem identity (hr : 0 < r) (k : ℕ) :
    ∑ e : Edge r, cost ρ x e k =
    2*((Damping.radial ρ x k)^2 - ‖power ρ x k‖^2) := by
  have a := exact_deficit _ (normalized hr ρ x k) (directions ρ x) k
  rw [link hr] at a
  have p := positive hr ρ x k
  calc
    _ = (Damping.radial ρ x k)^2 * ∑ i, ∑ j, share ρ x k i * share ρ x k j *
        (D (phase (directions ρ x) i j).val k)^2 := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [cost,product,Kernel.dist2,angle,share,mul_pow]
      field_simp; ring
    _ = _ := by rw [a,power];field_simp

variable (f : ℕ → ℕ) (A : ℕ → ℂ)
def entry (k : ℕ) (e : Edge r) := term (angle ρ x e) (product ρ x e) f A k
def total (K : ℕ) (e : Edge r) := deficit (angle ρ x e) (product ρ x e) f A K
def radialCost (k : ℕ) :=
  (cycles f k:ℝ)*((Damping.radial ρ x k)^2-‖A k‖^2)/‖A k‖^2

theorem sum_entry (hr : 0 < r) (k : ℕ) :
    radialCost ρ x f A k - ∑ e, entry ρ x f A k e =
      (cycles f k:ℝ)*(‖power ρ x k‖^2-‖A k‖^2)/‖A k‖^2 := by
  have eq : ∑ e, entry ρ x f A k e = (cycles f k:ℝ)*(∑ e : Edge r, cost ρ x e k) /
      (2*‖A k‖^2) := by
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    rw [entry,term,cost,mul_assoc]
  rw [eq,identity ρ x hr,radialCost]
  ring

theorem frequency (hr : 0 < r) (k : ℕ) (pos : 0 < ‖A k‖) :
    ((‖power ρ x k‖/‖A k‖)^2)^(cycles f k) ≤
    exp (radialCost ρ x f A k - ∑ e, entry ρ x f A k e) := by
  rw [sum_entry ρ x f A hr, mul_div_assoc,
    show (‖power ρ x k‖^2-‖A k‖^2)/‖A k‖^2 = (‖power ρ x k‖/‖A k‖)^2 - 1 by
      rw [sub_div,div_self (by positivity),div_pow],exp_nat_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (by linarith only [add_one_le_exp ((‖power ρ x k‖/‖A k‖)^2 - 1)]) _

end Pairs

namespace Pairs
open Sweep Damping Torus Chord
variable {r : ℕ} (ρ : Radii) (x : T r) (f : ℕ → ℕ) (A : ℕ → ℂ) (K : ℕ)

def low :=
  ∏ i ∈ range K, ((‖power ρ x (i+1)‖/‖A (i+1)‖)^2)^(cycles f (i+1))

def base := ∑ i ∈ range K, radialCost ρ x f A (i+1)

theorem relative (hr : 0 < r) (ref : reference A K r) :
    low ρ x f A K ≤ exp (base ρ x f A K - ∑ e, total ρ x f A K e) := by
  calc
    _ ≤ ∏ i ∈ range K, exp (radialCost ρ x f A (i+1) - ∑ e, entry ρ x f A (i+1) e) := by
      apply Finset.prod_le_prod (by intros;positivity)
      intro i hi
      exact frequency ρ x f A hr _ (ref _ (by omega) (mem_range.mp hi)).1
    _ = _ := by
      rw [← exp_sum,Finset.sum_sub_distrib,Finset.sum_comm (s:=range K)]
      rfl

theorem total_swap (e : Edge r) : total ρ x f A K e.swap = total ρ x f A K e := by
  unfold total deficit
  apply Finset.sum_congr rfl
  intro i _
  simp only [term,mul_assoc]
  exact congrArg (fun q : ℝ => (cycles f (i+1):ℝ) * q / (2*‖A (i+1)‖^2))
    (symm ρ x e (i+1))

def both (P : Finset (Edge r)) := P ∪ P.image Prod.swap

theorem split (P : Finset (Edge r)) (orient : Disjoint P (P.image Prod.swap)) :
    ∑ e, total ρ x f A K e = 2*(∑ e ∈ P, total ρ x f A K e) +
      ∑ e ∈ (both P)ᶜ, total ρ x f A K e := by
  have h : ∑ e ∈ both P, total ρ x f A K e = 2*(∑ e ∈ P, total ρ x f A K e) := by
    rw [both,sum_union orient,sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    simp_rw [total_swap]
    ring
  rw [← h,Finset.sum_add_sum_compl]

def factor (e : Edge r) :=
  ‖1-node ρ x e.1 / node ρ x e.2‖ / (1-ratio ρ x e)

theorem factor_eq (e : Edge r) (lt : ratio ρ x e < 1) :
    factor ρ x e = exp (Comparison.weylLog (angle ρ x e) (ratio ρ x e)) := by
  have a : (ratio ρ x e : ℂ)*(angle ρ x e).val = node ρ x e.1 / node ρ x e.2 := by
    have h (i : Fin r) : (‖node ρ x i‖:ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (nz ρ x i)
    simp only [ratio,angle,phase,directions,Complex.ofReal_div]
    rw [div_mul_div_comm,mul_div_cancel₀ _ (h _),mul_div_cancel₀ _ (h _)]
  have b : 0 < ‖1-node ρ x e.1 / node ρ x e.2‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro eq
    have h := congrArg norm eq
    rw [norm_one,norm_div] at h
    exact lt.ne h.symm
  rw [Comparison.weylLog,a,exp_log (div_pos b (sub_pos.mpr lt))]
  rfl

end Pairs

namespace Pairs
open Sweep Damping Torus Chord
variable {r M : ℕ} {ρ : Radii} {x : T r} {f : ℕ → ℕ} {A : ℕ → ℂ}

def depth (ρ : Radii) (x : T r) (i : Fin r) := -log ‖node ρ x i‖
def attenuation (ρ : Radii) (x : T r) (e : Edge r) := depth ρ x e.1 + depth ρ x e.2
def distance (ρ : Radii) (x : T r) (e : Edge r) := depth ρ x e.1 - depth ρ x e.2

theorem at_product (e : Edge r) : exp (-attenuation ρ x e) = product ρ x e := by
  unfold attenuation depth product
  rw [neg_add,neg_neg,neg_neg,exp_add,exp_log (norm_pos_iff.mpr (nz _ _ _)),
    exp_log (norm_pos_iff.mpr (nz _ _ _))]

theorem at_ratio (e : Edge r) : exp (-distance ρ x e) = ratio ρ x e := by
  unfold distance depth ratio
  rw [neg_sub,neg_sub_neg,exp_sub,exp_log (norm_pos_iff.mpr (nz _ _ _)),
    exp_log (norm_pos_iff.mpr (nz _ _ _))]

structure Charged (M : ℕ) (ρ : Radii) (x : T r) (A : ℕ → ℂ) (e : Edge r) (a R : ℝ) : Prop where
  lower : -(2:ℝ)/3 ≤ a
  upper : a ≤ -(1:ℝ)/3
  wide : (M:ℝ)^a ≤ 2*attenuation ρ x e
  narrow : attenuation ρ x e ≤ 2*(M:ℝ)^a
  close : 999*attenuation ρ x e ≤ 1000*distance ρ x e
  limit : distance ρ x e ≤ 2*(M:ℝ)^a
  positive : 0 < R
  trace : bandTrace A (bandIndex (attenuation ρ x e)) R

theorem charged_edge (hp : Paid M f) (hr : 0 < r) (rank : 200*r^2 ≤ 129*M)
    (ref : reference A (standard M) r) {e : Edge r} {a R : ℝ}
    (ch : Charged M ρ x A e a R) :
    ratio ρ x e < 1 ∧ Comparison.weylLog (angle ρ x e) (ratio ρ x e) +
      surplus (angle ρ x e) ((M:ℝ)^a) M R ≤ total ρ x f A (standard M) e := by
  have p : 0 < M := by nlinarith
  have w : 0 < (M:ℝ)^a := by positivity
  have h := hp r hr rank _ _ _ _ (angle ρ x e) _ ch.lower ch.upper
    ch.wide ch.narrow ch.close ch.limit ch.positive ref ch.trace
  rw [at_product,at_ratio] at h
  refine ⟨?_,h⟩
  rw [← at_ratio,exp_lt_one_iff]
  linarith only [w,ch.wide,ch.close]

end Pairs

namespace Pairs
open Sweep Damping Torus Chord
variable {r M : ℕ} {ρ : Radii} {x : T r} {f : ℕ → ℕ} {A : ℕ → ℂ}

/-- The entire squared low product, including normalized Weyl factors of
    the charged pairs. The complement remains in the exponent with its sign.
    The actual power sums are allowed to vanish. -/
theorem charged_product (hp : Paid M f) (hr : 0 < r) (rank : 200*r^2 ≤ 129*M)
    (ref : reference A (standard M) r)
    (P : Finset (Edge r)) (orient : Disjoint P (P.image Prod.swap)) (a R : Edge r → ℝ)
    (ch : ∀ e ∈ P, Charged M ρ x A e (a e) (R e)) :
    low ρ x f A (standard M) * (∏ e ∈ P, factor ρ x e)^2 ≤
    exp (base ρ x f A (standard M) -
      (∑ e ∈ (both P)ᶜ, total ρ x f A (standard M) e) -
      2 * ∑ e ∈ P, surplus (angle ρ x e) ((M:ℝ)^(a e)) M (R e)) := by
  have point := fun e he => charged_edge hp hr rank ref (ch e he)
  let w := fun e => Comparison.weylLog (angle ρ x e) (ratio ρ x e)
  have weyl : ∏ e ∈ P, factor ρ x e = exp (∑ e ∈ P, w e) := by
    rw [exp_sum]
    exact Finset.prod_congr rfl fun e he => factor_eq ρ x e (point e he).1
  have trade : (∑ e ∈ P, w e) +
      (∑ e ∈ P, surplus (angle ρ x e) ((M:ℝ)^(a e)) M (R e)) ≤
      ∑ e ∈ P, total ρ x f A (standard M) e := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun e he => (point e he).2
  refine le_trans (mul_le_mul_of_nonneg_right (relative ρ x f A _ hr ref) (sq_nonneg _)) ?_
  rw [weyl,← exp_nat_mul,← exp_add,exp_le_exp,split ρ x f A _ P orient]
  push_cast
  linarith only [trade]

end Pairs

end OPAC038.Tilt
