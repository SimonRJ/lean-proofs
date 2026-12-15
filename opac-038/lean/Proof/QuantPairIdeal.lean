import QuantPairTaylor
import QuantScalarMoment

/-! From two real scalar moments to the quadratic power polynomial
normalised by the square of the actual block size. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

def jetMoment (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (r : ℕ) : ℝ :=
  let s := fittedSource a f
  ∑ k, (s.multiplicity k:ℝ) * (s.realWeight k i.succ / s.aligned k) *
    ((s.frequency k:ℝ)*laterDepth a i)^r

def jetAt (n : ℕ) (t : ℂ) (x y : ℝ) : ℂ :=
  (Complex.I*t*(x:ℂ) - t^2/2*(y:ℂ)) / (n:ℂ)^2

def powerJet (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) (z : ℂ) : ℂ :=
  jetAt (laterDim a i) ((laterSigma a widthJ i:ℂ)*z) (jetMoment a f i 1) (jetMoment a f i 2)

def powerIdeal (a : Sample) (i : Fin a.tail.length) (z : ℂ) : ℂ :=
  jetAt (laterDim a i) ((laterSigma a widthJ i:ℂ)*z)
    ((a.M:ℝ)/Saddle.alpha * Real.log (1+laterRatio a i))
    ((a.M:ℝ)/Saddle.alpha * widthJ (laterRatio a i))

theorem jetAt_bound {n : ℕ} {t : ℂ} {x y X Y : ℝ} (hn : 1 ≤ n) (ht : ‖t‖ ≤ 1)
    (hx : |x-X| ≤ (n:ℝ)^2/64) (hy : |y-Y| ≤ (n:ℝ)^2/64) :
    ‖jetAt n t x y - jetAt n t X Y‖ ≤ 1/32 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : ‖Complex.I*t*((x-X:ℝ):ℂ)‖ ≤ (n:ℝ)^2/64 := by
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hx
  have h2 : ‖t^2/2*((y-Y:ℝ):ℂ)‖ ≤ (n:ℝ)^2/64 := by
    have q : ‖t‖^2 / 2 ≤ 1 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2]
    rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) q).trans hy
  have e : jetAt n t x y - jetAt n t X Y = jetAt n t (x-X) (y-Y) := by
    unfold jetAt
    push_cast
    ring
  rw [e,jetAt,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  linarith only [h1,h2]

theorem jet_later_size (a : Sample) (f : ℕ → ℕ) (i : Fin a.tail.length) :
    (fittedSource a f).size i.succ = laterDim a i := by
  change a.fittedPlan.ks.get i.succ =
    a.fittedPlan.ks.get i.succ - if i.succ = first a then 1 else 0
  rw [if_neg (show i.succ ≠ first a from Fin.succ_ne_zero i),Nat.sub_zero]

theorem scalar_to_jet (H : ScalarMoments) (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (i : Fin a.tail.length) (z : ℂ), ‖z‖ ≤ 40*R →
      ‖powerJet a f i z - powerIdeal a i z‖ ≤ 1/32 := by
  have rp : 0 < 40*R := by linarith
  obtain ⟨m₁,h₁⟩ := H (by norm_num : (0:ℝ) < 64) 12
  obtain ⟨m₂,h₂⟩ := laterSigma_small (show 0 < 1/(40*R) by positivity)
  refine ⟨m₁+m₂,?_⟩
  intro a am f hf reg i z hz
  have t : ‖(laterSigma a widthJ i:ℂ)*z‖ ≤ 1 := by
    have pos := (laterSigma_step a i).1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left hz pos.le).trans
      ((lt_div_iff₀ rp).mp (h₂ a (by omega) i)).le
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have low := pow_le_pow_left₀ (Real.sqrt_nonneg _) (gap_size a f i.succ) 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _),jet_later_size,mul_pow,←pow_mul] at low
  change (a.M:ℝ) ≤ (laterDim a i:ℝ)^2 * Saddle.T a.M ^ 12 at low
  have v : (a.M:ℝ)/(64*Saddle.T a.M^12) ≤ (laterDim a i:ℝ)^2/64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact (mul_le_mul_of_nonneg_right low (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring)
  have hh := h₁ a (by omega) f hf reg i
  apply jetAt_bound (laterRank a i).2.1 t
  · exact (hh 1 (Or.inl rfl)).trans v
  · exact (hh 2 (Or.inr rfl)).trans v

#print axioms jetAt_bound
#print axioms scalar_to_jet
end OPAC038.Torus.Iterated.Fitted.Outside

