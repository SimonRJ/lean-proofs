import QuantSeriesDisk

/-!
# Exact rectangular integral on clipped empirical laws

The reference measures have total mass one. Differences are scaled by
the full list lengths on both sides. At a top label restore the omitted
trace coordinate before computing the paired integral.
-/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries
open Shift Compact.Powers Compact.Slice Outside.FittedReference

variable {L D : ℝ} {F : ℂ × ℂ → ℂ} {N M : ℕ}

def diffMoment (N : ℕ) (L x : ℝ) :=
  KernelPair.moments (reference N L) (fun _ => clip L x) Complex.re

theorem diff_sum (hL : 1 ≤ L) (hN : 1 ≤ N) (x : Fin N → ℝ) (m : ℕ) :
    ∑ i, diffMoment N L (x i) m = KernelPair.fluct (Compact.Powers.gaussian N (3*L)) L x m := by
  haveI := probability hN hL
  cases m with
  | zero => simp [diffMoment,KernelPair.moments_zero,KernelPair.fluct]
  | succ n =>
    have h (i : Fin N) : diffMoment N L (x i) (n+1) =
        coord L i x ^ (n+1) - ∫ z, z^(n+1) ∂reference N L := by
      have b : Integrable (fun z : ℂ => z^(n+1)) (reference N L) := by
        refine (integrable_const (L^(n+1))).mono'
          ((continuous_id'.pow _).aestronglyMeasurable) ?_
        filter_upwards [support_real N hL] with z hz
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hz.1 _
      rw [diffMoment,KernelPair.moments]
      have a := integral_sub (μ:=reference N L) (integrable_const (coord L i x ^ (n+1))) b
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at a
      rw [← a]
      apply integral_congr_ae
      filter_upwards [support_real N hL] with z hz
      have zre : (z.re : ℂ) = z := by
        apply Complex.ext <;> simp [hz.2]
      simp only [KernelPair.deltaPow,coord,zre]
    simp_rw [h]
    rw [fluct_identity hN hL x n,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]

/-- The unnormalised two signed measures are the sums of the clipped
point masses minus N and M copies of the corresponding reference law. -/
def bilinear (L : ℝ) (F : ℂ × ℂ → ℂ) (x : Fin N → ℝ) (y : Fin M → ℝ) : ℂ :=
  ∑ i, ∑ j, ∫ z, KernelPair.sample (fun s t => F (s,t))
    (fun _ => clip L (x i)) Complex.re (fun _ => clip L (y j)) Complex.re z
    ∂(reference N L).prod (reference M L)

theorem bilinear_sum {c : ℕ → ℕ → ℂ}
    (hL : 1 ≤ L) (hD : 0 ≤ D) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hf : KernelPair.Represents L (fun s t => F (s,t)) c)
    (hc : ∀ p q, ‖c p q‖ ≤ D/(4*L)^(p+q))
    (x : Fin N → ℝ) (y : Fin M → ℝ) :
    HasSum (KernelPair.term c (KernelPair.fluct (Compact.Powers.gaussian N (3*L)) L x)
      (KernelPair.fluct (Compact.Powers.gaussian M (3*L)) L y)) (bilinear L F x y) := by
  haveI := probability hN hL
  haveI := probability hM hL
  have hp : 0 < L := by linarith
  have hx (n : ℕ) (r : ℝ) : ∀ᵐ z ∂reference n L, |clip L r| ≤ L ∧ |z.re| ≤ L :=
    (support_real n hL).mono fun z hz => ⟨clip_limit hp r,(Complex.abs_re_le_norm z).trans hz.1⟩
  have e (i : Fin N) (j : Fin M) :=
    (KernelPair.direct_integral hp hD (hx N (x i)) (hx M (y j))
      measurable_const Complex.measurable_re measurable_const Complex.measurable_re
      (fun p q _ _ => hc p q) hf).2
  have b := hasSum_sum (s:=univ) (fun i _ => hasSum_sum (s:=univ) (fun j _ => e i j))
  apply b.congr_fun
  intro pq
  simp only [KernelPair.term,← diff_sum hL hN x,← diff_sum hL hM y,diffMoment]
  simp only [mul_sum,sum_mul]
  exact sum_comm

structure FullList where
  n : ℕ
  positive : 1 ≤ n
  points : Fin n → ℝ

variable {a : Sample}

def full (i : Empirical.Block a) (x : Coord a i) : FullList :=
  if h : i = first a then ⟨dim a i+1,Nat.succ_pos _,restorePair (0,x)⟩
  else ⟨dim a i,dim_pos a i h,x⟩

theorem full_fluct (L : ℝ) (i : Empirical.Block a) (x : Coord a i) :
    KernelPair.fluct (Compact.Powers.gaussian (full i x).n (3*L)) L (full i x).points =
      Empirical.fluctAt a L i x := by
  by_cases h : i = first a
  · rw [full, dif_pos h, Empirical.fluctAt, if_pos h]
  · rw [full, dif_neg h, Empirical.fluctAt, if_neg h]

theorem full_size (i : Empirical.Block a) (x : Coord a i) : (full i x).n = Outside.width a i := by
  rw [Outside.width_eq]
  by_cases h : i = first a
  · subst i
    simpa [full] using dim_top a
  · simp [full,dim,h]

def pairing (L : ℝ) (F : ℂ × ℂ → ℂ) (i j : Empirical.Block a)
    (x : Coord a i) (y : Coord a j) : ℂ :=
  bilinear L F (full i x).points (full j y).points

theorem Disk.represented {K : ℝ} (h : Disk L (4*K) F) (hL : 1 ≤ L)
    (i j : Empirical.Block a) (x : Coord a i) (y : Coord a j) :
    Empirical.Represented L K i j x y (pairing L F i j x y) := by
  have hz : (0:ℂ) ∈ Metric.closedBall 0 (4*L) := Metric.mem_closedBall_self (by linarith)
  have hd : 0 ≤ 4*K := (norm_nonneg _).trans (h.bound (0,0) ⟨hz,hz⟩)
  obtain ⟨c,hc,hf⟩ := h.series (by linarith)
  have b := bilinear_sum hL hd (full i x).positive (full j y).positive hf hc
    (full i x).points (full j y).points
  rw [full_fluct,full_fluct] at b
  exact ⟨c,fun p q _ _ => hc p q,b.tsum_eq.symm⟩

#print axioms diff_sum
#print axioms bilinear_sum
#print axioms full_size
#print axioms Disk.represented
end OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries

