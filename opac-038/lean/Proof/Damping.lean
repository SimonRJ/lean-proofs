import SelectedMoments

/-!
# Exponential loss in the actual torus density

A phase-dependent estimate for arbitrary nonzero complex nodes. Lower
weights are computed from the end points of a frequency band. No upper
bound on a character coefficient is assumed.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons
open Chord PartitionTail
variable {d n M : ℕ} {f : ℕ → ℕ}

namespace Damping
open scoped ComplexConjugate

variable {r : ℕ}

def phase (z : Fin r → Chord.Circle) (i j : Fin r) : Chord.Circle :=
  ⟨(z i).val / (z j).val, by rw [norm_div,(z i).property,(z j).property,div_one]⟩

def mean (q : Fin r → ℝ) (z : Fin r → Chord.Circle) (k : ℕ) :=
  ∑ i : Fin r, (q i:ℂ)*(z i).val^k

theorem dist (z : Fin r → Chord.Circle) (i j : Fin r) (k : ℕ) :
    D (phase z i j).val k = ‖(z i).val^k-(z j).val^k‖ := by
  have h : (z j).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(z j).property];norm_num)
  unfold D phase
  simp only [div_pow,div_sub_one (pow_ne_zero k h),norm_div,norm_pow,(z j).property,
    one_pow,div_one]

theorem exact_deficit (q : Fin r → ℝ) (unit : ∑ i, q i = 1)
    (z : Fin r → Chord.Circle) (k : ℕ) :
    ∑ i, ∑ j, q i * q j * (D (phase z i j).val k)^2 =
      2*(1-‖mean q z k‖^2) := by
  let v := fun i => (q i:ℂ)*(z i).val^k
  have p (i j : Fin r) : q i*q j*(D (phase z i j).val k)^2 =
      2*(q i*q j) - 2*(v i * conj (v j)).re := by
    rw [dist,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_pow,norm_pow,
      (z i).property,(z j).property,one_pow]
    simp only [v,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have u : (∑ i, ∑ j, (v i * conj (v j)).re) = ‖mean q z k‖^2 := by
    simp_rw [← Complex.re_sum, ← Finset.mul_sum, ← map_sum,← Finset.sum_mul,
      Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rfl
  simp_rw [p,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [u]
  simp [unit,← Finset.mul_sum]
  ring

def loss (c : Fin r → ℝ) (z : Fin r → Chord.Circle) (k : ℕ) :=
  ∑ i, ∑ j, c i*c j*(D (phase z i j).val k)^2

theorem one_power (q c : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hq : ∀ i, c i ≤ q i) (unit : ∑ i, q i = 1)
    (z : Fin r → Chord.Circle) (k : ℕ) :
    ‖mean q z k‖^2 ≤ exp (-(loss c z k)/2) := by
  have a : loss c z k ≤ 2*(1-‖mean q z k‖^2) := by
    rw [← exact_deficit q unit z k]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hq i) (hq j) (hc j) ((hc i).trans (hq i))) (sq_nonneg _)
  linarith only [a,add_one_le_exp (-(loss c z k)/2)]

def separation (c : Fin r → ℝ) (z : Fin r → Chord.Circle) (s : ℕ) :=
  ∑ i, ∑ j, c i*c j*(level s (phase z i j).val)^2

theorem total_loss (g : Estimates d f) (c : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i)
    (z : Fin r → Chord.Circle) (s : ℕ) (lo : 2^d ≤ s) (hi : s ≤ scale d) :
    amp*scale d*separation c z s ≤
      131072 * ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*loss c z k := by
  have e : (∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*loss c z k) =
      ∑ i, ∑ j, c i*c j *
        ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D (phase z i j).val k)^2 := by
    unfold loss
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e,separation, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm,mul_left_comm (131072:ℝ)]
  exact mul_le_mul_of_nonneg_left (g.angular _ _ lo hi) (mul_nonneg (hc i) (hc j))

/-- A bound on the full product over a frequency band. This makes no
    small-angle assumption, and no logarithm of a vanishing sum is taken. -/
theorem band_product (g : Estimates d f) (c : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i)
    (z : Fin r → Chord.Circle) (s : ℕ) (lo : 2^d ≤ s) (hi : s ≤ scale d)
    (q : ℕ → Fin r → ℝ)
    (lower : ∀ k ∈ Finset.Ico (2*s) (4*s), ∀ i, c i ≤ q k i)
    (unit : ∀ k ∈ Finset.Ico (2*s) (4*s), ∑ i, q k i = 1) :
    ∏ k ∈ Finset.Ico (2*s) (4*s), (‖mean (q k) z k‖^2)^(f k) ≤
      exp (-(amp*scale d*separation c z s)/262144) := by
  let b := Finset.Ico (2*s) (4*s)
  calc
    _ ≤ ∏ k ∈ b, exp ((f k:ℝ)*(-(loss c z k)/2)) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro k hk
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (sq_nonneg _)
        (one_power _ c hc (lower k hk) (unit k hk) z k) _
    _ = exp (-((∑ k ∈ b, (f k:ℝ)*loss c z k))/2) := by
      rw [← exp_sum,← Finset.sum_neg_distrib,Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      unfold b
      linarith only [total_loss g c hc z s lo hi]

open Torus
def node (ρ : Radii) (x : T r) (i : Fin r) := wave ρ i 1 x

theorem nz (ρ : Radii) (x : T r) (i : Fin r) : node ρ x i ≠ 0 := by
  have h : wave ρ i (-1) x * node ρ x i = 1 := by
    rw [node,← wave_add,neg_add_cancel]
    simp [wave,i.isLt]
  exact right_ne_zero_of_mul_eq_one h

theorem natural_wave (ρ : Radii) (x : T r) (i : Fin r) (k : ℕ) :
    wave ρ i k x = node ρ x i ^ k := by
  induction k with
  | zero => simp [wave,i.isLt]
  | succ k ih => rw [Nat.cast_succ,wave_add,ih,pow_succ]; rfl

def directions (ρ : Radii) (x : T r) (i : Fin r) : Chord.Circle :=
  ⟨node ρ x i / (‖node ρ x i‖:ℂ), by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (nz ρ x i))]⟩

def radial (ρ : Radii) (x : T r) (k : ℕ) := ∑ i, ‖node ρ x i‖^k
def share (ρ : Radii) (x : T r) (k : ℕ) (i : Fin r) :=
  ‖node ρ x i‖^k / radial ρ x k

theorem positive (hr : 0<r) (ρ : Radii) (x : T r) (k : ℕ) :
    0 < radial ρ x k :=
  Finset.sum_pos (fun i _ => pow_pos (norm_pos_iff.mpr (nz ρ x i)) _)
    ⟨⟨0,hr⟩,mem_univ _⟩

theorem normalized (hr : 0<r) (ρ : Radii) (x : T r) (k : ℕ) :
    ∑ i, share ρ x k i = 1 := by
  simp only [share,← Finset.sum_div]
  exact div_self (positive hr ρ x k).ne'

theorem link (hr : 0<r) (ρ : Radii) (x : T r) (k : ℕ) :
    ‖mean (share ρ x k) (directions ρ x) k‖ = ‖S ρ k x‖ / radial ρ x k := by
  have e : mean (share ρ x k) (directions ρ x) k = S ρ k x / (radial ρ x k:ℂ) := by
    rw [mean,Spread.sum_form,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have z : (‖node ρ x i‖:ℂ)^k ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr (nz ρ x i))
    simp only [natural_wave,share,directions,Complex.ofReal_div,Complex.ofReal_pow,div_pow]
    rw [div_mul_div_comm, mul_comm ((radial ρ x k):ℂ),mul_div_mul_left _ _ z]
  rw [e,norm_div,Complex.norm_real,Real.norm_of_nonneg (positive hr ρ x k).le]

def floorShare (ρ : Radii) (x : T r) (s : ℕ) (i : Fin r) :=
  1 / ∑ j, max ((‖node ρ x j‖/‖node ρ x i‖)^(2*s))
    ((‖node ρ x j‖/‖node ρ x i‖)^(4*s))

theorem floor_pos (ρ : Radii) (x : T r) (s : ℕ) (i : Fin r) :
    0 < floorShare ρ x s i := by
  apply one_div_pos.mpr
  apply Finset.sum_pos _ ⟨i,mem_univ _⟩
  intro j _
  exact lt_of_lt_of_le (pow_pos (div_pos (norm_pos_iff.mpr (nz ρ x j))
    (norm_pos_iff.mpr (nz ρ x i))) _) (le_max_left _ _)

theorem actual_share (hr : 0 < r) (ρ : Radii) (x : T r) (s k : ℕ)
    (hk : k ∈ Finset.Ico (2*s) (4*s)) (i : Fin r) :
    floorShare ρ x s i ≤ share ρ x k i := by
  have h := (positive hr ρ x k)
  have z := pow_pos (norm_pos_iff.mpr (nz ρ x i)) k
  rw [share,← one_div_div]
  apply one_div_le_one_div_of_le (div_pos h z)
  rw [radial,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  rw [← div_pow]
  rcases le_total (‖node ρ x j‖/‖node ρ x i‖) 1 with a|a
  · exact le_max_of_le_left (pow_le_pow_of_le_one (by positivity) a (mem_Ico.mp hk).1)
  · exact le_max_of_le_right (pow_le_pow_right₀ a (mem_Ico.mp hk).2.le)

def gain (d : ℕ) (ρ : Radii) (x : T r) (s : ℕ) :=
  exp (-(amp*scale d*separation (floorShare ρ x s) (directions ρ x) s)/262144)

theorem nodes (hr : 0 < r) (g : Estimates d f) (ρ : Radii) (x : T r) (s : ℕ)
    (lo : 2^d ≤ s) (hi : s ≤ scale d) :
    ∏ k ∈ Finset.Ico (2*s) (4*s), ((‖S ρ k x‖/radial ρ x k)^2)^(f k) ≤ gain d ρ x s := by
  have a := band_product g (floorShare ρ x s) (fun i => (floor_pos ρ x s i).le)
    (directions ρ x) s lo hi (share ρ x) (actual_share hr ρ x s)
    (fun k _ => normalized hr ρ x k)
  simpa only [link hr] using a

theorem high_eq (ρ : Radii) (x : T r) (l : ℕ) :
    ‖highProduct ρ f l x‖^2 =
      ∏ k ∈ Finset.Ico 2 (l+2), (‖S ρ k x‖^2)^(f k) := by
  induction l with
  | zero => simp [highProduct]
  | succ l ih =>
    rw [highProduct,norm_mul,norm_pow,mul_pow,ih,
      show l+1+2=l+2+1 by omega,Finset.prod_Ico_succ_top (by omega : 2 ≤ l+2),
      ← pow_mul, Nat.mul_comm (f (l+2)),pow_mul,mul_comm]

theorem norm_le (ρ : Radii) (x : T r) (k : ℕ) :
    ‖S ρ k x‖ ≤ radial ρ x k := by
  rw [Spread.sum_form]
  refine (norm_sum_le _ _).trans ?_
  simp only [natural_wave,norm_pow,radial,le_refl]

def raw (ρ : Radii) (x : T r) (n : ℕ) (f : ℕ → ℕ) :=
  ∏ k ∈ Finset.Ico 2 (n+1), ((radial ρ x k)^2)^(f k)

theorem product (hr : 0 < r) (g : Estimates d f) (ρ : Radii) (x : T r) (s : ℕ)
    (lo : 2^d ≤ s) (hi : s ≤ scale d) (t : 4*s ≤ n) :
    ‖highProduct ρ f (n-1) x‖^2 ≤ gain d ρ x s * raw ρ x n f := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) lo
  have sub : Finset.Ico (2*s) (4*s) ⊆ Finset.Ico 2 (n+1) := by
    intro k h; simp only [mem_Ico] at *; omega
  have pr : 0 < raw ρ x n f :=
    Finset.prod_pos fun i _ => pow_pos (pow_pos (positive hr _ _ _) _) _
  rw [← div_le_iff₀ pr,high_eq,show n-1+2=n+1 by omega,raw,← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  rw [← Finset.prod_sdiff sub]
  apply le_trans _ (nodes hr g ρ x s lo hi)
  apply mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => by positivity)
  refine Finset.prod_le_one (fun _ _ => by positivity) ?_
  intro k _
  exact pow_le_one₀ (by positivity)
    (pow_le_one₀ (div_nonneg (norm_nonneg _) (positive hr ρ x k).le) ((div_le_one (positive hr ρ x k)).mpr (norm_le ρ x k)))

open WindowLaw
def major (n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ)
    (P : Chart.Param (rank row)) (x : T (rank row)) :=
  let ρ := P.radius x
  ‖mon ρ (Character.target row) x‖^2 *
    (‖discriminant ρ (EqualBlock.reverseAll 0 ks) x‖^2 *
      ((‖S ρ 1 x‖^2)^(f 1-1) * raw ρ x n f *
        ‖discriminant ρ (Reflection.roots (rank row)) x‖^2)) * ‖P.jac x‖^2

theorem density_bound (hd : Sampling d n M) (g : Estimates d f) (row ks : List ℕ)
    (hr : 0 < rank row) (P : Chart.Param (rank row)) (x : T (rank row))
    (s : ℕ) (lo : 2^d ≤ s) (hi : s ≤ scale d) :
    ‖Chart.density n f row ks P x‖^2 ≤ gain d (P.radius x) x s * major n f row ks P x := by
  have big : 64 ≤ scale d := by
    have := (scale_big hd.big).1
    unfold threshold PartitionTail.slack at this; omega
  have t : 4*s ≤ n := by
    have u := hd.banded.1
    nlinarith only [u,Nat.mul_le_mul_right (scale d) big,hi]
  have h := product hr g (P.radius x) x s lo hi t
  simp only [Chart.density,Torus.weight,polynomial,norm_mul,norm_pow,mul_pow,major]
  rw [← pow_mul ‖S _ _ _‖, Nat.mul_comm (f 1-1),pow_mul]
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤
    ‖mon (P.radius x) (Character.target row) x‖^2 *
    ‖discriminant (P.radius x) (EqualBlock.reverseAll 0 ks) x‖^2 *
    (‖S (P.radius x) 1 x‖^2)^(f 1-1) *
    ‖discriminant (P.radius x) (Reflection.roots (rank row)) x‖^2 * ‖P.jac x‖^2
    by positivity)
  linarith only [p]

end Damping

end OPAC038.Tilt
