import CofinalProducts
import Sector

/-!
Simultaneous angular loss at low frequencies and separated damping on the high
band. The last theorem applies at unbounded degrees, for one row per degree.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

open Torus Torus.Chart WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace Combined
open Damping Pairs Sweep

variable {r n K d s M : ℕ} {f : ℕ → ℕ} (ρ : Radii) (x : T r)
def flat (k : ℕ) : ℂ := (Damping.radial ρ x k:ℂ)

theorem flat_norm (hr : 0 < r) (k : ℕ) : ‖flat ρ x k‖ = Damping.radial ρ x k := by
  rw [flat,Complex.norm_real,Real.norm_of_nonneg (positive hr _ _ _).le]

def pressure (f : ℕ → ℕ) (K : ℕ) := (∑ e, Pairs.total ρ x f (flat ρ x) K e)/2

theorem pressure_bound (hr : 0 < r) (f : ℕ → ℕ) (K : ℕ) :
    low ρ x f (flat ρ x) K ≤ exp (-2 * pressure ρ x f K) := by
  have z : base ρ x f (flat ρ x) K = 0 := by
    simp [base,radialCost,flat_norm ρ x hr]
  unfold low
  calc
    _ ≤ ∏ i ∈ range K, exp (radialCost ρ x f (flat ρ x) (i+1) -
        ∑ e, entry ρ x f (flat ρ x) (i+1) e) := by
      apply Finset.prod_le_prod (by intros;positivity)
      intro i _
      exact frequency ρ x f _ hr _ (by rw [flat_norm ρ x hr];exact positive hr _ _ _)
    _ = _ := by
      rw [← exp_sum,Finset.sum_sub_distrib,Finset.sum_comm (s:=range K)]
      change exp (base ρ x f (flat ρ x) K - ∑ e, Pairs.total ρ x f (flat ρ x) K e) = _
      rw [z,pressure]
      congr 1
      ring
end Combined

namespace Combined
open Damping Pairs Sweep

variable {r n K d s M : ℕ} {f : ℕ → ℕ} (ρ : Radii) (x : T r)
def unitPower (f : ℕ → ℕ) (k : ℕ) :=
  ((‖S ρ k x‖ / radial ρ x k)^2)^(cycles f k)

theorem prefix_bound (hr : 0 < r) (f : ℕ → ℕ) (K : ℕ) :
    (∏ k ∈ Ico 1 (K+1), unitPower ρ x f k) ≤ exp (-2 * pressure ρ x f K) := by
  rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel]
  have a := pressure_bound ρ x hr f K
  simp only [low,flat_norm ρ x hr,power] at a
  simpa only [unitPower,add_comm 1] using a

theorem high (hr : 0 < r) (g : Estimates d f)
    (lo : 2^d ≤ s) (hi : s ≤ scale d) (t : 4*s ≤ n) (gap : K < 2*s) :
    ∏ k ∈ Ico (K+1) (n+1), unitPower ρ x f k ≤ Damping.gain d ρ x s := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) lo
  have sub : Ico (2*s) (4*s) ⊆ Ico (K+1) (n+1) := by
    intro k h; simp only [mem_Ico] at *;omega
  rw [← prod_sdiff sub]
  apply le_trans _ (nodes hr g ρ x s lo hi)
  apply le_trans (mul_le_of_le_one_left
    (Finset.prod_nonneg (fun _ _ => by unfold unitPower;positivity)) ?_)
  · apply le_of_eq
    apply Finset.prod_congr rfl
    intro i h
    have v := (mem_Ico.mp h).1
    simp [unitPower,cycles,show i ≠ 1 by omega]
  · apply Finset.prod_le_one (by intros; unfold unitPower;positivity)
    intro k _
    exact pow_le_one₀ (by positivity)
      (pow_le_one₀ (div_nonneg (norm_nonneg _) (positive hr ρ x k).le)
        ((div_le_one (positive hr ρ x k)).mpr (Damping.norm_le ρ x k)))

def mass (f : ℕ → ℕ) (n : ℕ) :=
  ((radial ρ x 1)^2)^(f 1-1) * raw ρ x n f

theorem whole (f : ℕ → ℕ) (hn : 1 ≤ n) :
    (‖S ρ 1 x‖^2)^(f 1-1)*‖highProduct ρ f (n-1) x‖^2 / mass ρ x f n =
    ∏ k ∈ Ico 1 (n+1), unitPower ρ x f k := by
  rw [← prod_Ico_consecutive _ (by decide : 1 ≤ 2) (by omega : 2 ≤ n+1),
    show Ico 1 2 = ({1} : Finset ℕ) by decide,prod_singleton,mass,
    high_eq,show n-1+2=n+1 by omega,raw,mul_div_mul_comm,← prod_div_distrib]
  congr 1
  · simp only [unitPower,cycles,if_true,div_pow,Nat.cast_one]
  · apply prod_congr rfl
    intro k hk
    have := (mem_Ico.mp hk).1
    simp [unitPower,cycles,show k ≠ 1 by omega,div_pow]

theorem both_ranges (hr : 0 < r) (g : Estimates d f)
    (lo : 2^d ≤ s) (hi : s ≤ scale d) (t : 4*s ≤ n) (gap : K < 2*s) :
    (‖S ρ 1 x‖^2)^(f 1-1)*‖highProduct ρ f (n-1) x‖^2 ≤
      exp (-2 * (pressure ρ x f K + Sector.cost d ρ x s)) * mass ρ x f n := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) lo
  have m : 0 < mass ρ x f n := mul_pos
    (pow_pos (pow_pos (positive hr _ _ _) _) _)
    (Finset.prod_pos fun i _ => pow_pos (pow_pos (positive hr _ _ _) _) _)
  rw [← div_le_iff₀ m, whole ρ x f (by omega),
    ← prod_Ico_consecutive _ (by omega : 1 ≤ K+1) (by omega : K+1 ≤ n+1),
    mul_add,exp_add]
  have e : exp (-2*Sector.cost d ρ x s) = Damping.gain d ρ x s := by
    unfold Sector.cost Damping.gain
    congr 1
    ring
  rw [e]
  exact mul_le_mul (prefix_bound ρ x hr _ _) (high ρ x hr g lo hi t gap)
    (Finset.prod_nonneg fun _ _ => by unfold unitPower;positivity) (exp_pos _).le

end Combined

namespace Combined
open Damping Pairs Sweep

variable {r n K d s M u : ℕ} {f : ℕ → ℕ} {ρ : Radii} {x : T r}

theorem pressure_floor (hr : 0 < r) (rank : 200*r^2 ≤ 129*M) (hp : Paid M f)
    (bound : cap ρ x (standard M)) (P : Finset (Edge r))
    (orient : Disjoint P (P.image Prod.swap)) (a R : Edge r → ℝ)
    (ch : ∀ e ∈ P, Charged M ρ x (flat ρ x) e (a e) (R e)) :
    (∑ e ∈ P, (Comparison.weylLog (angle ρ x e) (Pairs.ratio ρ x e) +
      surplus (angle ρ x e) ((M:ℝ)^(a e)) M (R e))) ≤ pressure ρ x f (standard M) := by
  have ref : reference (flat ρ x) (standard M) r := by
    intro k _ hk
    rw [flat_norm ρ x hr]
    exact ⟨positive hr _ _ _,by simpa only [card_univ,Fintype.card_fin,ceiling] using sum_bound bound univ hk⟩
  have v : 0 ≤ ∑ e ∈ (both P)ᶜ, Pairs.total ρ x f (flat ρ x) (standard M) e := by
    apply sum_nonneg
    intro i _
    unfold Pairs.total deficit
    apply sum_nonneg
    intro j _
    apply term_nonneg
    unfold Pairs.product;positivity
  refine le_trans (sum_le_sum (fun e he => (charged_edge hp hr rank ref (ch e he)).2)) ?_
  rw [pressure,Pairs.split _ _ _ _ _ P orient]
  linarith only [v]

theorem cutoff_disjoint (sam : Sampling d n M) :
    standard M < 2 * scale d ∧ 4 * scale d ≤ n := by
  have a := (cutoffs sam (standard_range (big_M sam))).2
  have b := sam.banded.1
  have j : 64 ≤ scale d := by have := (scale_big sam.big).2;have := sam.big;omega
  constructor
  · omega
  · nlinarith only [b,Nat.mul_le_mul_right (scale d) j]

variable {row ks : List ℕ}

def envelope (n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ)
    (P : Param (rank row)) (x : T (rank row)) :=
  let ρ := P.radius x
  ‖mon ρ (Character.target row) x‖^2 *
    (‖discriminant ρ (EqualBlock.reverseAll 0 ks) x‖^2 *
      (mass ρ x f n * ‖discriminant ρ (Reflection.roots (rank row)) x‖^2)) * ‖P.jac x‖^2

theorem density_bound (sam : Sampling d n M) (g : Estimates d f)
    (hr : 0 < rank row) (P : Param (rank row)) (x : T (rank row)) :
    ‖density n f row ks P x‖^2 ≤
    exp (-2 * (pressure (P.radius x) x f (standard M) + Sector.cost d (P.radius x) x (scale d))) *
      envelope n f row ks P x := by
  obtain ⟨k,b⟩ := cutoff_disjoint sam
  have v : 2^d ≤ scale d := Nat.pow_le_pow_right (by decide) (by omega : d ≤ 8*d)
  have h := both_ranges (P.radius x) x hr g v le_rfl b k
  simp only [Chart.density,Torus.weight,polynomial,norm_mul,norm_pow,mul_pow,envelope]
  rw [← pow_mul ‖S _ _ _‖, Nat.mul_comm (f 1-1),pow_mul]
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤
    ‖mon (P.radius x) (Character.target row) x‖^2 *
    ‖discriminant (P.radius x) (EqualBlock.reverseAll 0 ks) x‖^2 *
    ‖discriminant (P.radius x) (Reflection.roots (rank row)) x‖^2 * ‖P.jac x‖^2
    by positivity)
  linarith only [p]

end Combined

namespace Combined
open Damping Sweep Sector
variable {r n K d s M u : ℕ} {f : ℕ → ℕ} {row ks : List ℕ}
theorem envelope_int (n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) (P : Param (rank row)) :
    Integrable (fun x => √(envelope n f row ks P x)) := by
  let base := fun x =>
    ‖kern P (Character.target row) x‖^2 *
    (‖discriminant (P.radius x) (EqualBlock.reverseAll 0 ks) x‖^2 *
      ((radial (P.radius x) x 1 ^ 2)^(f 1-1) * raw (P.radius x) x n f *
        ‖discriminant (P.radius x) (Reflection.roots (rank row)) x‖^2))
  have cb : Continuous base :=
    ((kc P _).norm.pow 2).mul (((disc_cont P _).norm.pow 2).mul
      (((((radial_cont P _).pow 2).pow _).mul (raw_cont P _ _)).mul
        ((disc_cont P _).norm.pow 2)))
  have eq (x) : √(envelope n f row ks P x) = √(base x) * ‖P.jac x‖ := by
    change √(base x * ‖P.jac x‖^2) = _
    rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  simp_rw [eq]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cb.sqrt.continuousOn
  exact P.intJac.norm.bdd_mul cb.sqrt.aestronglyMeasurable
    ⟨C,fun x => hC x (Set.mem_univ _)⟩


def score (d M : ℕ) (f : ℕ → ℕ) (P : Param r) (x : T r) :=
  pressure (P.radius x) x f (standard M) + Sector.cost d (P.radius x) x (scale d)

theorem pointwise (sam : Sampling d n M) (g : Estimates d f)
    (hr : 0 < rank row) (P : Param (rank row)) (x : T (rank row)) :
    ‖density n f row ks P x‖ ≤ exp (-score d M f P x) * √(envelope n f row ks P x) := by
  have b := Real.sqrt_le_sqrt (Combined.density_bound (ks:=ks) sam g hr P x)
  have a : exp (-2 * (pressure (P.radius x) x f (standard M) +
      Sector.cost d (P.radius x) x (scale d))) = exp (-score d M f P x)^2 := by
    rw [pow_two,← exp_add,score]
    congr 1
    ring
  rwa [Real.sqrt_sq (norm_nonneg _),a,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (exp_pos _).le] at b

theorem integral_bound (sam : Sampling d n M) (g : Estimates d f)
    (hr : 0 < rank row) (P : Param (rank row))
    (lim : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (A : Set (T (rank row))) (ha : MeasurableSet A) (h : ℝ)
    (sep : ∀ x ∈ A, h ≤ score d M f P x) :
    (∫ x in A, ‖density n f row ks P x‖) ≤ exp (-h) *
      (∫ x in A, √(envelope n f row ks P x)) := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on (moments_AB n f row ks P lim same).1.norm.integrableOn
    ((envelope_int n f row ks P).const_mul _).integrableOn ha
  intro x hx
  exact (Combined.pointwise sam g hr P x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg (sep x hx))) (Real.sqrt_nonneg _))

end Combined

namespace Combined
open Damping Sweep Sector Torus.Spread Torus.Dominance
variable {n d M : ℕ} {f : ℕ → ℕ} {row ks : List ℕ}

theorem controlled (S : Sampling d n M) (g : Estimates d f)
    (hr : 0 < rank row) (P : Param (rank row))
    (lim : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (C A B : Set (T (rank row))) (hc : MeasurableSet C)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (parts : Cᶜ = A ∪ B) (dis : Disjoint A B) (h : ℝ)
    (sep : ∀ x ∈ A, h ≤ score d M f P x)
    (glob : ∀ x, Near P x 9) (clust : ∀ x ∈ C, Near P x (1/400))
    (arg : ∀ x ∈ C, 100001*|(density n f row ks P x).arg| ≤ 1)
    (pos : 0 < ∫ x in C, ‖density n f row ks P x‖)
    (tail : 10000 * (exp (-h)*(∫ x in A, √(envelope n f row ks P x)) +
        (∫ x in B, ‖density n f row ks P x‖)) ≤ ∫ x in C, ‖density n f row ks P x‖) :
    Controlled n row ks f := by
  have hi := (moments_AB n f row ks P lim same).1
  have v := Combined.integral_bound S g hr P lim same A ha h sep
  have small : 10000*(∫ x in Cᶜ, ‖density n f row ks P x‖) ≤
      ∫ x in C, ‖density n f row ks P x‖ := by
    rw [parts,setIntegral_union dis hb hi.norm.integrableOn hi.norm.integrableOn]
    linarith only [v,tail]
  exact ⟨P,_,_,1,_,_,core_model hi hc pos small glob clust arg⟩


open Growth Singletons Layout Reduction

theorem cofinal_integrals (B : ℕ) :
    ∃ u n M t, B ≤ n ∧ Joint (index u) n M ∧ ∃ g : Recipe M t,
      Nonempty (Heights M t) ∧ ∀ Y : Heights M t, ∃ (x y : ℕ),
        Built n (plan g Y) x y ∧
        534*p n ≤ 1000*((columns n).filter (eligible (index u) M)).length ∧
        ∀ f ∈ columns n, eligible (index u) M f = true →
          Regular (index u) M f ∧
          ∀ (P : Param (rank ((plan g Y).row x y))) (A : Set (T (rank ((plan g Y).row x y)))),
            MeasurableSet A → ∀ h : ℝ, (∀ z ∈ A, h ≤ score (index u) M f P z) →
            (∫ z in A, ‖density n f ((plan g Y).row x y) (plan g Y).ks P z‖) ≤
              exp (-h) * (∫ z in A, √(envelope n f ((plan g Y).row x y) (plan g Y).ks P z)) := by
  obtain ⟨u,n,M,t,b,_,S,g,v,w⟩ := cofinal_products B
  refine ⟨u,n,M,t,b,S,g,v,?_⟩
  intro Y
  obtain ⟨x,y,a,_,hr,_,mass',pr⟩ := w Y
  refine ⟨x,y,a,mass',?_⟩
  intro f hf he
  have reg := pr f hf he
  exact ⟨reg,fun P A ha h hp => Combined.integral_bound S.toSampling reg.estimates hr P
    a.len a.same A ha h hp⟩

end Combined

end OPAC038.Tilt
