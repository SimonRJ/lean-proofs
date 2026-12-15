import TopWidth
import LaterWidth
import WidthIntegral

/-!
# Separation of the top width from all later widths

Here N is the first block size, A includes the entire first block and
B is the size of a later block. The estimates on the actual frequency
moment and the denominator of the width integral give
  τ₀² ≤ 2^18 N²/M³,    τᵢ² ≥ M^(-4/3) AB/M.
The same factor N occurs in A. This gives separation without a
lower bound for the ratio B/A.
-/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep WindowLaw

private theorem sep_constant (a : Sample) :
    (262144 : ℝ) ≤ (a.M:ℝ)^((1:ℝ)/12) := by
  have mp : 0 < (a.M:ℝ) := by
    exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  have big := Saddle.large a.h a.S.toSampling
  have u := (pow_le_pow_left₀ (by norm_num) big 6).trans (Saddle.scale_power big mp)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast mp.le,show (1:ℝ)/12 * ↑(4:ℕ) = 1/3 by norm_num]
  exact le_trans (by norm_num) u

private theorem sep_arith {M n : ℝ} (mp : 0 < M) (np : 0 ≤ n)
    (ns : n ≤ √M) (c : (262144:ℝ) ≤ M^((1:ℝ)/12)) :
    (M^((1:ℝ)/24))^2 * (n^2/(M^3/262144)) ≤ (M^(-(2:ℝ)/3))^2 * (n/M) := by
  rw [Real.sqrt_eq_rpow] at ns
  have hr : (M^((1:ℝ)/24))^2 * (262144 * n) ≤ (M^(-(2:ℝ)/3))^2 * M^2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul c ns np (by positivity))
      (sq_nonneg (M^((1:ℝ)/24)))).trans_eq ?_
    rw [← Real.rpow_mul_natCast mp.le,← Real.rpow_mul_natCast mp.le,
        ← Real.rpow_natCast M 2,← Real.rpow_add mp,← Real.rpow_add mp,← Real.rpow_add mp]
    congr 1
    norm_num
  calc
    _ = ((M^((1:ℝ)/24))^2 * (262144 * n)) * (n/M^3) := by field_simp; ring
    _ ≤ ((M^(-(2:ℝ)/3))^2 * M^2) * (n/M^3) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by field_simp; ring

variable {a : Sample} {f : ℕ → ℕ}

theorem topTurns_separation (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M) (i : Fin a.tail.length) :
    (a.M:ℝ)^((1:ℝ)/24) * topTurns a f ≤ laterTurns a widthJ i := by
  have mo : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  have mp : 0 < (a.M:ℝ) := by linarith only [mo]
  have ns : (N a:ℝ) ≤ √(a.M:ℝ) := by
    apply (Real.le_sqrt (by positivity) mp.le).mpr
    rw [sq]
    exact_mod_cast (Nat.mul_le_mul a.front a.front).trans a.fit.upper
  have ne : (N a:ℝ) ≤ (laterBefore a i:ℝ) := by
    exact_mod_cast (Nat.le_add_right (N a) (a.tail.take i.val).sum)
  have bo : 1 ≤ (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have ab : (N a:ℝ) ≤ (laterBefore a i:ℝ) * laterDim a i :=
    ne.trans (le_mul_of_one_le_right (by positivity) bo)
  have sd := (laterSigma_bounds a i widthJ widthJ_bounds bd).2.1
  have ss : (N a:ℝ) / a.M ≤ (laterSigma a widthJ i)^2 :=
    (div_le_div_of_nonneg_right ab mp.le).trans sd
  have dz : (a.M:ℝ)^(-(2:ℝ)/3) ≤ laterDepth a i :=
    (Saddle.radii (L:=a.tail.length) (l:=i.val+1) mo (by omega) i.isLt).1
  have dp : 0 ≤ laterDepth a i := (laterDepth_bounds a i).1
  have sp : 0 ≤ laterSigma a widthJ i := Real.sqrt_nonneg _
  have mh := topMoment_pos hf reg
  rw [topTurns,laterTurns,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply le_of_sq_le_sq _ (mul_nonneg dp sp)
  rw [mul_pow,mul_pow,topTau,div_pow,Real.sq_sqrt mh.le]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (sq_nonneg (N a:ℝ)) (by positivity) (topMoment_bounds hf reg).1)
    (sq_nonneg _)).trans ?_
  exact (sep_arith mp (by positivity) ns (sep_constant a)).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) dz 2) ss (by positivity) (sq_nonneg _))

theorem topTurns_le_later (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M) (i : Fin a.tail.length) :
    topTurns a f ≤ laterTurns a widthJ i := by
  have mo : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  exact (le_mul_of_one_le_left (topTurns_bounds hf reg).1.le
    (Real.one_le_rpow mo (by norm_num : 0 ≤ (1:ℝ)/24))).trans
      (topTurns_separation hf reg bd i)

#print axioms topTurns_separation
#print axioms topTurns_le_later
end OPAC038.Torus.Iterated.Fitted.Outside

