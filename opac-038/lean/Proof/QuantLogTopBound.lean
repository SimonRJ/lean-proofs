import QuantLogTop
import QuantLogPhase

/-! Only the size of the top displacement on the 4R disk enters the
power-log diagonal. The unscaled trace coordinate has been removed from
the two independent variables, even for arbitrary complex arguments. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Outside (Fields fittedSource fitted_size_pos PreparedColumn topMass)
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
open Outside.TopKernel

variable {a : Sample} {f : ℕ → ℕ} {R t C : ℝ} {D : Angles a} {z : Product a}

theorem clean_bound (hR : 1 ≤ R) (U : Fields a R) (p : Labels a f)
    (hp : 0 < phase p) (hs : phase p * (40*R) ≤ step a.M ^ 2)
    {x : ℂ} (hx : x ∈ closedBall (0:ℂ) (4*R))
    (hu : ‖Coupled.ext (U.u (first a)) x‖ ≤ C * step a.M) :
    ‖clean f U p x‖ ≤ phase p * ((40*R+C)*step a.M) / (N a:ℝ) := by
  let y := FiniteSource.node U.u (first a) x
  let Z := Complex.I * (phase p:ℂ) * y
  have h := node_small hR U (first a) hx
  have b : ‖Z‖ ≤ phase p * (40*R) := (norm_phase hp y).trans_le (mul_le_mul_of_nonneg_left h hp.le)
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have s1 : step a.M ≤ 1 := by linarith only [sm]
  have s2 : step a.M^2 ≤ step a.M := by
    rw [sq]; exact mul_le_of_le_one_right sp.le s1
  have q := Complex.norm_exp_sub_one_sub_id_le (b.trans (hs.trans (s2.trans s1)))
  rw [sq] at q
  have q₁ := q.trans (mul_le_mul b ((b.trans hs).trans s2) (norm_nonneg _) ((norm_nonneg _).trans b))
  have q₂ := (norm_phase hp _).trans_le (mul_le_mul_of_nonneg_left hu hp.le)
  have id : clean f U p x = (ratio p:ℂ) * (Complex.exp Z - 1 - Z +
      Complex.I * (phase p:ℂ) * Coupled.ext (U.u (first a)) x) / (N a:ℂ) := by
    rw [clean,amp,slope,top_A,show a.fittedPlan.ks.get (first a) = N a from rfl]
    unfold Z y FiniteSource.node
    ring
  rw [id,norm_div,Complex.norm_natCast,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ratio_bounds p).1]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (mul_le_of_le_one_left (norm_nonneg _) (ratio_bounds p).2).trans ?_
  exact (norm_add_le _ _).trans ((add_le_add q₁ q₂).trans_eq (by ring))

theorem clean_term (hR : 1 ≤ R) (U : Fields a R) (prep : PreparedColumn a f R)
    (p : Labels a f) (hp : 0 < phase p) (hs : phase p * (40*R) ≤ step a.M ^ 2)
    (hu : ∀ x ∈ closedBall (0:ℂ) (4*R), ‖Coupled.ext (U.u (first a)) x‖ ≤ C * step a.M)
    (x : Coord a (first a)) {y : ℂ × ℂ} (hy : y ∈ disk (4*R)) :
    ‖count a f p * cleanCoeff f U x p * clean f U p y.1 * clean f U p y.2‖ ≤
      topMass a f p * (4*(40*R+C)^2 * step a.M^2) := by
  have safe := fitted_safe hR U prep
  have hc : ‖cleanCoeff f U x p‖ ≤ 4 :=
    (diagCoeff_bound (by norm_num : (0:ℝ) < 99/100)
      (safe.base p) (safe.one (first a) x p)).trans (by norm_num)
  have b₁ := clean_bound hR U p hp hs hy.1 (hu _ hy.1)
  have b₂ := clean_bound hR U p hp hs hy.2 (hu _ hy.2)
  have cc : ‖count a f p‖ = (Sweep.cycles f p.val : ℝ) :=
    Complex.norm_natCast _
  rw [norm_mul,norm_mul,norm_mul,cc,mul_assoc ((Sweep.cycles f p.val:ℝ)*‖cleanCoeff f U x p‖)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    (mul_le_mul b₁ b₂ (norm_nonneg _) ((norm_nonneg _).trans b₁))
    (by positivity) (by positivity)).trans_eq ?_
  unfold topMass phase
  ring

theorem top_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (U : Fields a R) (C : ℝ),
      (∀ x ∈ closedBall (0:ℂ) (4*R), ‖Coupled.ext (U.u (first a)) x‖ ≤ C * step a.M) →
      ∀ (D : Angles a) (t : ℝ), 0 < t → D.b = t*R → ∀ z, active D R t z →
        Paired R (2*(40*R+C)^2 * step a.M^2) (first a) (first a) (z (first a)) (z (first a))
          (fittedH f U {first a} (single (first a) (z (first a))) - fittedH f U ∅ 0) := by
  obtain ⟨l,hl⟩ := Outside.prepared_uniform R hR
  obtain ⟨m,hm⟩ := phase_step_sq (40*R) (by linarith)
  obtain ⟨n,hn⟩ := total_mass_two
  have hr : 1 ≤ R := by linarith
  refine ⟨l+m+n,?_⟩
  intro a h bd f hf reg U C hu D t ht hb z hz
  have prep := hl a (by omega) bd f hf reg
  refine ⟨cleanKernel f U (z (first a)),
    ⟨clean_kernel_analytic hr U _,?_⟩,clean_pairing hr ht hb hz U prep⟩
  intro y hy
  refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ =>
    clean_term hr U prep p (phase_pos hf reg p) (hm a (by omega) f hf reg p)
      hu (z (first a)) hy).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hn a (by omega) f hf reg) (by positivity)).trans_eq
    (by ring)

#print axioms top_uniform
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
