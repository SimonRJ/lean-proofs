import WidthIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Uniform right-endpoint sums for both ideal moments. -/
noncomputable section
open MeasureTheory Set Real Filter Finset
open scoped Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside

def LFrac (p x : ℝ) := p * Real.exp (-x) / (1 + p * Real.exp (-x))

def ideal (p : ℝ) (r : ℕ) : ℝ := if r = 1 then Real.log (1+p) else widthJ p

namespace Riemann
variable {p d : ℝ}

theorem pos (hp : 0 < p) (x : ℝ) : 0 < LFrac p x := by unfold LFrac; positivity

theorem frac_le (hp : 0 < p) (x : ℝ) : LFrac p x ≤ 1 := by
  rw [LFrac,div_le_iff₀ (by positivity)]
  linarith

theorem anti (hp : 0 < p) : Antitone (LFrac p) := by
  intro x y hxy
  rw [LFrac,LFrac,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) hp.le]

theorem continuous (hp : 0 < p) : Continuous (LFrac p) := by
  unfold LFrac
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem integral (hp : 0 < p) :
    IntegrableOn (LFrac p) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), LFrac p x) = Real.log (1+p) := by
  let g := fun x : ℝ => -Real.log (1 + p*Real.exp (-x))
  have h (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt g (LFrac p x) x := by
    have a := ((((hasDerivAt_id' x).neg.exp.const_mul p).const_add 1).log
      (by dsimp; positivity)).neg
    convert a using 1
    simp [LFrac]
    ring
  have hg : Tendsto g atTop (𝓝 0) := by
    have b : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have z := ((b.const_mul p).const_add 1).log (by simp)
    simpa [g] using z.neg
  have hn := fun (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) => (pos hp x).le
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' h hn hg, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h hn hg]; simp [g]⟩

def X (d : ℝ) (k : ℕ) := d * (k : ℝ)
def A (p d : ℝ) (k : ℕ) := d * LFrac p (X d (k+1))
def B (p d : ℝ) (k : ℕ) := d * X d (k+1) * LFrac p (X d (k+1))
def F (p : ℝ) (x : ℝ) := x * LFrac p x
def total (u : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, u i

theorem xnn (hd : 0 < d) (k : ℕ) : 0 ≤ X d k := by unfold X; positivity

theorem add (d : ℝ) (k : ℕ) : X d (k+1) = X d k + d := by
  unfold X; push_cast; ring

theorem cell {g : ℝ → ℝ} (hg : Continuous g) (hd : 0 < d)
    {u v : ℕ → ℝ} (lo : ∀ k, ∀ x ∈ Icc (X d k) (X d (k+1)), u k ≤ g x)
    (hi : ∀ k, ∀ x ∈ Icc (X d k) (X d (k+1)), g x ≤ v k) (n : ℕ) :
    (∑ k ∈ Finset.range n, d * u k) ≤ (∫ x in (0:ℝ)..X d n, g x) ∧
    (∫ x in (0:ℝ)..X d n, g x) ≤ ∑ k ∈ Finset.range n, d * v k := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=X d) (n:=n)
    (μ:=volume) (fun k _ => hg.intervalIntegrable _ _)
  rw [show X d 0 = 0 by simp [X]] at h
  rw [← h]
  have le (k : ℕ) : X d k ≤ X d (k+1) := by rw [add]; linarith
  constructor
  · apply Finset.sum_le_sum
    intro k _
    have e := intervalIntegral.integral_mono_on (μ:=volume) (le k)
      (intervalIntegrable_const (c:=u k)) (hg.intervalIntegrable _ _) (lo k)
    rwa [intervalIntegral.integral_const,smul_eq_mul,show X d (k+1)-X d k=d by rw [add];ring] at e
  · apply Finset.sum_le_sum
    intro k _
    have e := intervalIntegral.integral_mono_on (μ:=volume) (le k)
      (hg.intervalIntegrable _ _) (intervalIntegrable_const (c:=v k)) (hi k)
    rwa [intervalIntegral.integral_const,smul_eq_mul,show X d (k+1)-X d k=d by rw [add];ring] at e

theorem shift (g : ℝ → ℝ) (d : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, d * g (X d k)) =
    (∑ k ∈ Finset.range n, d * g (X d (k+1))) + d*g 0 - d*g (X d n) := by
  have h := Finset.sum_range_sub' (fun k => d * g (X d k)) n
  rw [Finset.sum_sub_distrib,show X d 0 = 0 by simp [X]] at h
  linarith only [h]

theorem first (hp : 0 < p) (hd : 0 < d) (n : ℕ) :
    total (A p d) n ≤ (∫ x in (0:ℝ)..X d n, LFrac p x) ∧
    (∫ x in (0:ℝ)..X d n, LFrac p x) ≤ total (A p d) n + d := by
  obtain ⟨a,b⟩ := cell (continuous hp) hd
    (u:=fun k => LFrac p (X d (k+1))) (v:=fun k => LFrac p (X d k))
    (fun _ _ hx => anti hp hx.2) (fun _ _ hx => anti hp hx.1) n
  rw [shift] at b
  refine ⟨a,b.trans ?_⟩
  unfold total A
  linarith only [mul_le_mul_of_nonneg_left (frac_le hp 0) hd.le, mul_pos hd (pos hp (X d n))]

theorem first_le (hp : 0 < p) (hp1 : p ≤ 1) (hd : 0 < d) (n : ℕ) :
    total (A p d) n ≤ 1 := by
  refine (first hp hd n).1.trans ?_
  rw [intervalIntegral.integral_of_le (xnn hd n)]
  refine (setIntegral_mono_set (integral hp).1 (ae_of_all _ (fun x => (pos hp x).le))
      (ae_of_all _ fun x hx => hx.1)).trans ?_
  rw [(integral hp).2]
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+p),hp1]

theorem second (hp : 0 < p) (hp1 : p ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1) (n : ℕ) :
    total (B p d) n - d ≤ (∫ x in (0:ℝ)..X d n, F p x) ∧
    (∫ x in (0:ℝ)..X d n, F p x) ≤ total (B p d) n + 2*d := by
  have h : Continuous (F p) := continuous_id'.mul (continuous hp)
  obtain ⟨a,b⟩ := cell h hd
    (u:=fun k => X d k * LFrac p (X d (k+1)))
    (v:=fun k => X d (k+1) * LFrac p (X d k))
    (fun k x hx => mul_le_mul hx.1 (anti hp hx.2) (pos hp _).le ((xnn hd k).trans hx.1))
    (fun k x hx => mul_le_mul hx.2 (anti hp hx.1) (pos hp _).le (xnn hd _)) n
  have u (k : ℕ) : d * (X d k * LFrac p (X d (k+1))) =
      B p d k - d * A p d k := by unfold B A; rw [add]; ring
  have v (k : ℕ) : d * (X d (k+1) * LFrac p (X d k)) =
      d * F p (X d k) + d * (d * LFrac p (X d k)) := by unfold F; rw [add]; ring
  simp_rw [u] at a
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at a
  simp_rw [v] at b
  rw [Finset.sum_add_distrib,shift (F p),show
      (∑ k ∈ Finset.range n, d * (d * LFrac p (X d k))) =
      d * ∑ k ∈ Finset.range n, d * LFrac p (X d k) from (Finset.mul_sum _ _ _).symm,
        shift (LFrac p)] at b
  have ha := mul_le_mul_of_nonneg_left (first_le hp hp1 hd n) hd.le
  unfold total at ha ⊢
  have f (k : ℕ) : d * F p (X d (k+1)) = B p d k := by unfold F B; ring
  simp_rw [f] at b
  rw [show F p 0 = 0 by simp [F]] at b
  have w : 0 ≤ d * F p (X d n) := mul_nonneg hd.le (mul_nonneg (xnn hd n) (pos hp _).le)
  have z := mul_le_mul_of_nonneg_left (frac_le hp 0) (sq_nonneg d)
  have r := mul_nonneg (sq_nonneg d) (pos hp (X d n)).le
  unfold A at ha
  constructor
  · unfold A at a
    linarith only [a,ha]
  · linarith only [b,ha,w,z,r,mul_le_mul_of_nonneg_left hd1 hd.le]
theorem tend {g : ℝ → ℝ} (hd : 0 < d) (hg : IntegrableOn g (Ioi 0))
    (hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ g x)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (b : ∀ n, |total u n - ∫ x in (0:ℝ)..X d n, g x| ≤ 3*d) :
    ∃ val : ℝ, HasSum u val ∧ |val - ∫ x in Ioi (0:ℝ), g x| ≤ 3*d := by
  have hg' : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))] g :=
    (ae_restrict_mem measurableSet_Ioi).mono hn
  have h : Summable u := by
    apply summable_of_sum_range_le hu (c:=(∫ x in Ioi (0:ℝ), g x) + 3*d)
    intro n
    have b' := (abs_le.mp (b n)).2
    have a : (∫ x in (0:ℝ)..X d n, g x) ≤ (∫ x in Ioi (0:ℝ), g x) := by
      rw [intervalIntegral.integral_of_le (xnn hd n)]
      exact setIntegral_mono_set hg hg' (ae_of_all _ fun x hx => hx.1)
    unfold total at b'
    linarith only [a,b']
  have ht : Tendsto (X d) atTop atTop := Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop
  have hi := intervalIntegral_tendsto_integral_Ioi 0 hg ht
  exact ⟨_,h.hasSum,le_of_tendsto (h.hasSum.tendsto_sum_nat.sub hi).abs (Eventually.of_forall b)⟩

end Riemann
open Riemann

theorem ideal_sum {p d : ℝ} {r : ℕ} (hp : 0 < p) (hp1 : p ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : r = 1 ∨ r = 2) :
    ∃ val : ℝ, HasSum (fun j : ℕ => d * (d*((j:ℝ)+1))^(r-1) * LFrac p (d*((j:ℝ)+1))) val ∧
       |val - ideal p r| ≤ 3 * d := by
  rcases hr with rfl | rfl
  · have ht := tend hd (Riemann.integral hp).1 (fun x _ => (pos hp x).le) (A p d)
      (fun n => mul_nonneg hd.le (pos hp _).le) (fun n => by
        obtain ⟨a,b⟩ := first hp hd n
        rw [abs_le]
        constructor <;> linarith only [a,b,hd])
    rw [(Riemann.integral hp).2] at ht
    unfold A at ht
    simpa [X,ideal] using ht
  · have hi : IntegrableOn (F p) (Ioi 0) := widthJ_integrable hp
    have ht := tend hd hi (fun x hx => mul_nonneg (le_of_lt hx) (pos hp x).le) (B p d)
      (fun n => mul_nonneg (mul_nonneg hd.le (xnn hd _)) (pos hp _).le) (fun n => by
        obtain ⟨a,b⟩ := second hp hp1 hd hd1 n
        rw [abs_le]
        constructor <;> linarith only [a,b,hd])
    change ∃ val : ℝ, HasSum (B p d) val ∧ |val - widthJ p| ≤ 3*d at ht
    unfold B at ht
    simpa [X,ideal] using ht

#print axioms Riemann.integral
#print axioms Riemann.second
#print axioms ideal_sum
end OPAC038.Torus.Iterated.Fitted.Outside

