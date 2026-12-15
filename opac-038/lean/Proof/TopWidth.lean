import FittedQuantifiers

/-! Top block angular scale for the fitted profiles. The moment is the
difference of the empirical second moments up to the support cutoff and
the low-frequency endpoint. There is no contribution of the removed
singleton in the high band. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments

variable {a : Sample} {f : ℕ → ℕ}

/-- Sum of k² f(k) over the actual high band. -/
def topMoment (a : Sample) (f : ℕ → ℕ) : ℝ :=
  empirical 1 (cutoff (index a.u)) f - empirical 1 (standard a.M) f

def topTau (a : Sample) (f : ℕ → ℕ) := (N a : ℝ) / √(topMoment a f)
def topTurns (a : Sample) (f : ℕ → ℕ) := topTau a f / (2*π)

theorem band_in_support (a : Sample) : standard a.M ≤ cutoff (index a.u) := by
  have S := a.S.toSampling
  have z := (cutoffs S (standard_range (big_M S))).2
  have := Outlier.room S.big
  omega

theorem topMoment_sum (a : Sample) (f : ℕ → ℕ) :
    topMoment a f = ∑ k ∈ Outlier.band (index a.u) (standard a.M), (k:ℝ)^2 * f k := by
  unfold topMoment empirical Outlier.band
  rw [← Finset.sum_Ico_add',← Finset.sum_Ico_eq_sub _ (band_in_support a)]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

theorem topMoment_bounds (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    (a.M:ℝ)^3 / 262144 ≤ topMoment a f ∧ topMoment a f ≤ 12500 * (a.M:ℝ)^3 := by
  have S := a.S.toSampling
  have z := (cutoffs S (standard_range (big_M S))).2
  have b := high_floor S hf reg.estimates (j:=standard a.M) (by omega)
  have e := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) a.M)
    (show (a.M:ℝ) ≤ 4*scale (index a.u) by exact_mod_cast S.scaleUpper) 3
  have p := moment_bound S.big reg.estimates (m:=1) (by decide)
  norm_num at p
  have c := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (scale (index a.u)))
      (show (scale (index a.u):ℝ) ≤ 5*a.M by exact_mod_cast S.scaleLower) 3
  have nn : 0 ≤ empirical 1 (standard a.M) f := by
    unfold empirical
    exact sum_nonneg fun _ _ => by positivity
  unfold topMoment
  constructor
  · linarith only [b,e]
  · linarith only [p,c,nn,show 0 ≤ (a.M:ℝ)^3 by positivity]

theorem topMoment_pos (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    0 < topMoment a f := by
  have mp : 0 < a.M := by have := big_M a.S.toSampling; omega
  exact lt_of_lt_of_le (by positivity) (topMoment_bounds hf reg).1

theorem top_high_energy (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) (R : ℝ) :
    Outlier.energy (index a.u) (standard a.M) f (topTurns a f * R) =
      (N a : ℝ)^2 * R^2 := by
  have hp := topMoment_pos hf reg
  rw [Outlier.energy_eq (band_in_support a)]
  change (2*π*(topTurns a f * R))^2 * topMoment a f = _
  rw [topTurns,topTau,← mul_assoc, mul_div_cancel₀ _ (by positivity : 2*π ≠ (0:ℝ)),
    mul_pow,div_pow,sq_sqrt hp.le]
  field_simp

def topFactor (a : Sample) (f : ℕ → ℕ) : ℝ :=
  ((a.M:ℝ)*√(a.M:ℝ)) / (√(topMoment a f)*(2*π))

theorem topFactor_bounds (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    1/1024 ≤ topFactor a f ∧ topFactor a f ≤ 512 := by
  have hm := topMoment_pos hf reg
  have mp : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling;omega)
  obtain ⟨hl,hu⟩ := topMoment_bounds hf reg
  have q : ((a.M:ℝ)*√(a.M:ℝ))^2 = (a.M:ℝ)^3 := by
    rw [mul_pow,sq_sqrt mp.le]
    ring
  have l : (a.M:ℝ)*√(a.M:ℝ) ≤ 512 * √(topMoment a f) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [q,mul_pow,sq_sqrt hm.le]
    linarith only [hl]
  have u : √(topMoment a f) ≤ 128 * ((a.M:ℝ)*√(a.M:ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hm.le,mul_pow 128,q]
    linarith only [hu,show 0 ≤ (a.M:ℝ)^3 by positivity]
  have one : 1 ≤ π := by
    have a0 := Saddle.alpha_bounds.1
    rw [Saddle.alpha,le_div_iff₀ (by positivity)] at a0
    have b : 1 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [a0,b]
  unfold topFactor
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [u,mul_le_mul_of_nonneg_left pi_le_four (sqrt_nonneg (topMoment a f))]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [l,mul_le_mul_of_nonneg_left (show 1 ≤ 2*π by linarith only [one])
      (sqrt_nonneg (topMoment a f))]

theorem topTurns_radius (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) (R : ℝ) :
    topTurns a f * R = Outlier.radius a.M (topFactor a f * R) := by
  have mp : 0 < a.M := by have := big_M a.S.toSampling;omega
  have hm := topMoment_pos hf reg
  unfold topTurns topTau topFactor Outlier.radius N
  field_simp
  ring

theorem topTurns_bounds (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    0 < topTurns a f ∧ 1/(a.M:ℝ)^3 ≤ topTurns a f ∧ topTurns a f ≤ 512/(a.M:ℝ) := by
  have mp : 1024 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1024 ≤ a.M by have := big_M a.S.toSampling; omega)
  have m1 : 1 ≤ (a.M:ℝ) := by linarith only [mp]
  have m0 : 0 < (a.M:ℝ) := by linarith only [mp]
  have np : 1 ≤ (N a:ℝ) := by
    exact_mod_cast (show 0 < N a by unfold N Saddle.startBlock; positivity)
  have m2 : √(a.M:ℝ) ≤ (a.M:ℝ) := by
    apply le_of_sq_le_sq _ m0.le
    rw [sq_sqrt m0.le]
    exact le_self_pow₀ m1 (by decide)
  have sn : (N a:ℝ) ≤ √(a.M:ℝ) := by
    apply (Real.le_sqrt (by positivity) m0.le).mpr
    rw [sq]
    exact_mod_cast (Nat.mul_le_mul a.front a.front).trans a.fit.upper
  obtain ⟨hl,hu⟩ := topFactor_bounds hf reg
  have l : 1/1024 ≤ topFactor a f * N a := hl.trans
    (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 1/1024).trans hl) np)
  have u : topFactor a f * N a ≤ 512 * √(a.M:ℝ) :=
    mul_le_mul hu sn (Nat.cast_nonneg _) (by norm_num)
  have e := topTurns_radius hf reg 1
  rw [mul_one,mul_one,Outlier.radius] at e
  change topTurns a f = topFactor a f * (N a:ℝ) / ((a.M:ℝ)*√(a.M:ℝ)) at e
  rw [e]
  have low : 1/(a.M:ℝ)^3 ≤ topFactor a f * N a / ((a.M:ℝ)*√(a.M:ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left m2 m0.le,
      mul_le_mul_of_nonneg_right mp (sq_nonneg (a.M:ℝ)),
      mul_le_mul_of_nonneg_right l (pow_nonneg m0.le 3)]
  refine ⟨lt_of_lt_of_le (by positivity) low,low,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right u m0.le]

theorem topTurns_small {R : ℝ} (hR : 0 < R) :
    ∃ m : ℕ, ∀ (a : Sample) (f : ℕ → ℕ), m ≤ a.M → Profile a.n f →
      Sweep.Regular (index a.u) a.M f → topTurns a f * R ≤ 1/2000 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2000*512*R)
  refine ⟨m,?_⟩
  intro a f h hf reg
  have tr := (topTurns_bounds hf reg).2.2
  have mp : 0 < a.M := by have := big_M a.S.toSampling;omega
  have x : 2000*512*R ≤ (a.M:ℝ) := hm.le.trans (by exact_mod_cast h)
  refine (mul_le_mul_of_nonneg_right tr hR.le).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [x]

theorem topTurns_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ m : ℕ, ∀ (a : Sample) (f : ℕ → ℕ), m ≤ a.M → Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      Outlier.Small (index a.u) (topTurns a f * R) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (512*R))
  refine ⟨m,?_⟩
  intro a f h hf reg
  have mp : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling;omega)
  have x : 512*R ≤ Saddle.T a.M := (Real.le_log_iff_exp_le mp).mpr
    (hm.le.trans (by exact_mod_cast h))
  obtain ⟨hl,hu⟩ := topFactor_bounds hf reg
  have hp : 0 < topFactor a f := lt_of_lt_of_le (by norm_num) hl
  rw [topTurns_radius hf reg]
  exact Outlier.top_small a.h a.S.toSampling (mul_pos hp hR)
    ((mul_le_mul_of_nonneg_right hu hR.le).trans x)

#print axioms topMoment_bounds
#print axioms topMoment_sum
#print axioms top_high_energy
#print axioms topTurns_bounds
#print axioms topTurns_small
#print axioms topTurns_cutoff

end OPAC038.Torus.Iterated.Fitted.Outside

