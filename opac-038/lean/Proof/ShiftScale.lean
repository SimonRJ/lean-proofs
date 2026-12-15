import ShiftBand

/-!
# Uncentred high-frequency products

The mean logarithmic top radius contributes its full homogeneous degree.
The same change of scale acts on every later node. We retain the exact
scalar factor even when one of the power sums vanishes.
-/

noncomputable section
open Real Finset
namespace OPAC038.Shift
open Outlier Tilt Tilt.Sweep Tilt.Moments

variable {N r d J n M u : ℕ} {s t a b : Fin N → ℝ} {I : Finset (Fin N)}
    {R H : ℝ}

/-- X is measured in turns. The phase correction a is in radians. -/
def node (X s a : Fin N → ℝ) (i : Fin N) : ℂ :=
  Complex.exp ((s i:ℂ) + Complex.ofReal (2*π*X i + a i) * Complex.I)

def liftShift (s : Fin N → ℝ) (k : ℕ) (i : Fin N) := (k:ℝ)*s i

def rescale (s : Fin N → ℝ) (Z : Fin r → ℂ) (i : Fin r) : ℂ :=
  (exp (-avg s):ℂ)*Z i

def rawProduct (d J : ℕ) (f : ℕ → ℕ) (X s a : Fin N → ℝ) (Z : Fin r → ℂ) :=
  ∏ k ∈ Outlier.band d J, ‖(∑ i, node X s a i ^ k) + ∑ i, Z i ^ k‖ ^ (f k)

def bandDegree (d J : ℕ) (f : ℕ → ℕ) :=
  ∑ k ∈ Outlier.band d J, (f k:ℝ)*k

theorem avg_liftShift (s : Fin N → ℝ) (k : ℕ) :
    avg (liftShift s k) = (k:ℝ)*avg s := by
  unfold avg liftShift
  rw [← Finset.mul_sum,mul_div_assoc]

theorem node_power (X s a : Fin N → ℝ) (k : ℕ) (i : Fin N) :
    node X s a i ^ k =
    (exp (k*avg s):ℂ) * ((wt (liftShift s k) i:ℂ) *
      Complex.exp (Complex.ofReal (omegaK k*X i + liftShift a k i) * Complex.I)) := by
  rw [node,← Complex.exp_nat_mul,wt,avg_liftShift,Complex.ofReal_exp,
    Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold liftShift omegaK
  push_cast
  ring

theorem later_power (s : Fin N → ℝ) (Z : Fin r → ℂ) (k : ℕ) (i : Fin r) :
    Z i ^ k = (exp (k*avg s):ℂ) * (rescale s Z i ^ k) := by
  rw [rescale,mul_pow,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Real.exp_nat_mul,← Real.exp_add,mul_neg,add_neg_cancel,exp_zero,Complex.ofReal_one,one_mul]

theorem raw_frequency (X s a : Fin N → ℝ) (Z : Fin r → ℂ) (k : ℕ) :
    (∑ i, node X s a i ^ k) + (∑ i, Z i ^ k) =
      (exp (k*avg s):ℂ) * (wave X (wt (liftShift s k)) (liftShift a k) (omegaK k)
        + ∑ i, (rescale s Z i)^k) := by
  rw [mul_add,wave,Finset.mul_sum,Finset.mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i _ => node_power X s a k i))
    (sum_congr rfl (fun i _ => later_power s Z k i))

theorem raw_eq (d J : ℕ) (f : ℕ → ℕ) (X s a : Fin N → ℝ) (Z : Fin r → ℂ) :
    rawProduct d J f X s a Z = exp (bandDegree d J f * avg s) *
      bandProduct d J f X (liftShift s) (liftShift a) (rescale s Z) := by
  rw [bandDegree,Finset.sum_mul,Real.exp_sum,bandProduct,rawProduct,← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  rw [raw_frequency,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    mul_pow,mul_assoc (f k:ℝ) (k:ℝ) (avg s),← Real.exp_nat_mul]

theorem raw_bound {f : ℕ → ℕ} {X Y : Fin N → ℝ} {A B : Fin r → ℂ} {E : ℝ}
    (e : bandProduct d J f X (liftShift s) (liftShift a) (rescale s A) ≤
      exp E * bandProduct d J f Y (liftShift t) (liftShift b) (rescale t B)) :
    rawProduct d J f X s a A ≤ exp (E + bandDegree d J f * (avg s - avg t)) *
      rawProduct d J f Y t b B := by
  rw [raw_eq,raw_eq]
  apply (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add,← mul_assoc,← exp_add,
    show bandDegree d J f * avg s + E =
      E + bandDegree d J f * (avg s - avg t) + bandDegree d J f * avg t by ring]

theorem lift_small (hs : ∀ i, |s i| ≤ 2*π*R/1000000) (k : ℕ) (i : Fin N) :
    |liftShift s k i| ≤ omegaK k*R/1000000 := by
  rw [liftShift,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),omegaK]
  linarith only [mul_le_mul_of_nonneg_left (hs i) (Nat.cast_nonneg (α:=ℝ) k)]

theorem Moves.liftShift (h : Moves I (2*π*R) s t a b) (k : ℕ) :
    Moves I (omegaK k*R) (liftShift s k) (liftShift t k) (liftShift a k) (liftShift b k) := by
  refine ⟨lift_small h.actualRad k,lift_small h.refRad k,
    lift_small h.actualArg k,lift_small h.refArg k,?_,?_,?_⟩
  · intro i hi
    rw [Shift.liftShift,Shift.liftShift,h.keepRad i hi]
  · intro i hi
    rw [Shift.liftShift,Shift.liftShift,h.keepArg i hi]
  · intro i hi j hj
    rw [Shift.liftShift,Shift.liftShift,h.pivotArg i hi j hj]

theorem rescale_depth {Z : Fin r → ℂ} (pn : 0 < N)
    (hs : ∀ i, |s i| ≤ (M:ℝ)^(-(2:ℝ)/3)/4)
    (hz : ∀ i, ‖Z i‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4))) :
    ∀ i, ‖rescale s Z i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)) := by
  have z : |avg s| ≤ (M:ℝ)^(-(2:ℝ)/3)/4 := by
    have b := avg_bound (y:=1000000*((M:ℝ)^(-(2:ℝ)/3)/4)) pn
      (fun i => by linarith only [hs i] : ∀ i, |s i| ≤ _)
    linarith only [b]
  intro i
  rw [rescale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (hz i) (exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp z).1])

/-- The nominal smallness of a top shift already implies the extra
    quarter-depth margin needed for recentering all later nodes. -/
theorem small_depth (S : Sampling d n M) (p : 0 ≤ R) (sm : Outlier.Small d R)
    (hs : ∀ i, |s i| ≤ 2*π*R/1000000) (i : Fin N) :
    |s i| ≤ (M:ℝ)^(-(2:ℝ)/3)/4 := by
  have m : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by have := big_M S;omega)
  have mp : 0 < (M:ℝ) := by linarith
  have h : (M:ℝ) ≤ cutoff d := by exact_mod_cast S.scaleUpper.trans (room S.big)
  have z : R ≤ 1/(M:ℝ) := by
    rw [le_div_iff₀ mp]
    unfold Outlier.Small at sm
    linarith only [sm,Chord.amp_small,mul_le_mul_of_nonneg_right h p]
  have c : 1/(M:ℝ) ≤ (M:ℝ)^(-(2:ℝ)/3) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le m (by norm_num)
  linarith only [hs i,mul_le_mul_of_nonneg_right Real.pi_le_four p,p,z,c]

theorem top_depth (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000) (i : Fin N) :
    |s i| ≤ (M:ℝ)^(-(2:ℝ)/3)/4 :=
  small_depth S (by unfold radius; positivity) (top_small h S pos size) hs i

theorem top_rescale {Z : Fin r → ℂ} (pn : 0 < N)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (hz : ∀ i, ‖Z i‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4))) :
    ∀ i, ‖rescale s Z i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)) :=
  rescale_depth pn (top_depth h S pos size hs) hz

end OPAC038.Shift
