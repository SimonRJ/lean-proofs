import QuantRateDeficitQuad
import QuantLogPhase

/-! A retained later endpoint costs O_R(step). A deleted later
endpoint sees only the earlier width, giving logarithmic decay
that dominates the whole rank-to-block-size ratio. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Coupled Chord
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem gone_scalar {M A d T B : ℝ} (ha : 0 < A) (hd : 0 < d) (ht : 0 < T)
    (hb : 0 ≤ B) (low : M ≤ A^2*T^12) (gap : 20*T^9*B ≤ d) :
    2*B^2/A^2 * (200*M/d^2) ≤ 1/T^6 := by
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have g := pow_le_pow_left₀ (by positivity) gap 2
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg A),
    mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 400*B^2*T^6)]

theorem later_quad_scalar (a : Sample) (i : Fin a.tail.length) (R : ℝ) :
    2*(2*(R+1)*(laterDepth a i*laterSigma a widthJ i))^2/(laterBefore a i:ℝ)^2 *
      (200*a.M/(laterDepth a i)^2) ≤ 160000*(R+1)^2 * step a.M := by
  have ha : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have hd := later_pos a i
  have u := laterSigma_ratio a i
  have q := (div_le_iff₀ ha).mp (laterRatio_bounds a i).2
  have h : laterSigma a widthJ i ^ 2 * (a.M:ℝ) ≤
      100 * step a.M * (laterBefore a i:ℝ)^2 := by
    linarith only [u,mul_le_mul_of_nonneg_left q ha.le]
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 1600*(R+1)^2*(laterDepth a i)^2)]

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem saved_later (reg : Sweep.Regular (index a.u) a.M f)
    (fit : Severe.Fit a 1 0) (i : Fin a.tail.length) (e : Formula.Edge a)
    (h₁ : (physicalLabel a e.1).1 = i.succ) (h₂ : (physicalLabel a e.2).1 ≤ i.succ) :
    p.savedTotal U x e ≤ 160000*(R+1)^2 * step a.M := by
  have hr := p.safe.widths.one
  have s := p.saved_span U x e
  rw [h₁] at s
  have h : (fittedSource a f).width (physicalLabel a e.2).1 ≤ (fittedSource a f).width i.succ := by
    rcases h₂.eq_or_lt with eq|lt
    · exact le_of_eq (congrArg (fittedSource a f).width eq)
    exact (p.edge_quiet_width fit i _ lt).1
  refine le_trans (p.saved_quad U x reg i e h₁ h₂ ?_) (later_quad_scalar a i R)
  rw [← width_later a f i]
  linarith only [s,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ R+1)]

theorem saved_gone (s : Solution a f R) (reg : Sweep.Regular (index a.u) a.M f)
    (gap : ∀ j l : Index a, j < l → 20*(R+1)*(Saddle.T a.M)^9 *
      |(fittedSource a f).width j| ≤ (fittedSource a f).depth l)
    (i : Fin a.tail.length) (e : Formula.Edge a)
    (h₁ : (physicalLabel a e.1).1 = i.succ) (h₂ : (physicalLabel a e.2).1 < i.succ)
    (del : e.1 ∈ p.deletedPositions s.U x) :
    p.savedTotal s.U x e ≤ 1 / Saddle.T a.M^6 := by
  let j := (physicalLabel a e.2).1
  have ha : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have hr := p.safe.widths.one
  have ht : 0 < Saddle.T a.M := by linarith only [a.large]
  have wp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le j)
  have b : p.savedDist s.U x e ≤ (R+1)*(fittedSource a f).width j := by
    rw [savedDist,savedDir,p.saved_dir_zero x s _ del,norm_sub_rev]
    exact p.saved_dir_bound s.U x e.2
  have lowN : (N a:ℝ) ≤ laterBefore a i := by
    exact_mod_cast Nat.le_add_right (Saddle.startBlock a.M) (a.tail.take i.val).sum
  have size : √(a.M:ℝ) ≤ (laterBefore a i:ℝ) * Saddle.T a.M ^ 6 :=
    (gap_size a f (first a)).trans (mul_le_mul_of_nonneg_right lowN (by positivity))
  have low := pow_le_pow_left₀ (Real.sqrt_nonneg _) size 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,← pow_mul] at low
  have g := gap j i.succ h₂
  rw [abs_of_pos wp,depth_later] at g
  refine (p.saved_quad s.U x reg i e h₁ h₂.le b).trans
    (gone_scalar ha (later_pos a i) ht (mul_nonneg (by linarith) wp.le) low ?_)
  exact le_trans (le_of_eq (by ring)) g

theorem saved_top (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (small : 1000*(R+1)*step a.M ≤ 1)
    (hs : ∀ k : ↥(powers a f), TopKernel.phase k * (40*R) ≤ step a.M^2)
    (e : Formula.Edge a) (h₁ : (physicalLabel a e.1).1 = first a)
    (h₂ : (physicalLabel a e.2).1 = first a) : p.savedTotal U x e ≤ 1 := by
  have hn : 0 < (N a:ℝ) := by exact_mod_cast fitted_size_pos a (first a)
  have hr := p.safe.widths.one
  have rp : 0 < R+1 := by linarith only [hr]
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have sm2 : step a.M^2 ≤ step a.M := by rw [sq]; exact mul_le_of_le_one_right sp.le (by linarith)
  have cost : (16*(R+1)) * step a.M^2 ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_left sm2 rp.le,mul_pos rp sp]
  have a1 := (abs_le.mp (p.saved_depth_close U x (physicalLabel a e.1))).1
  have a2 := (abs_le.mp (p.saved_depth_close U x (physicalLabel a e.2))).1
  have d : (fittedSource a f).depth (first a) = 0 := rfl
  rw [h₁,d,width_first] at a1
  rw [h₂,d,width_first] at a2
  have w := p.saved_span U x e
  rw [h₁,h₂,width_first] at w
  rw [p.saved_total_eq U x reg]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (TopKernel.first_low_rate hf reg)
    (by positivity : 0 ≤ 16*(R+1))).trans cost)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k _
  split
  · rw [mul_zero]
  have pp := TopKernel.phase_pos hf reg k
  have cap := (le_mul_of_one_le_right pp.le (show 1 ≤ 40*R by linarith only [hr])).trans
    ((hs k).trans (sm2.trans sm))
  unfold TopKernel.phase at cap
  have q : (p.savedProd U x e)^k.val ≤ 2 := by
    rw [saved_prod_exp,← Real.exp_nat_mul]
    have v := Shift.exp_two (a:=1/2) (by rw [abs_of_pos (by norm_num)])
    rw [sub_zero,abs_of_pos (exp_pos _)] at v
    refine (Real.exp_le_exp.mpr ?_).trans v
    linarith only [cap,mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α:=ℝ) k.val),
      mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg (α:=ℝ) k.val)]
  have le : Kernel.dist2 (p.savedDirPair U x e) k.val ≤
      2 * ((k.val:ℝ)*((R+1)*topTau a f + (R+1)*topTau a f)) := by
    have l := (deficit_dir_dist (p.savedRadius U x) (0:T (rank a.row)) e k.val).trans
      (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _))
    have b : D (p.savedDirPair U x e).val k.val ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow,(p.savedDirPair U x e).property,one_pow,norm_one]; norm_num
    rw [Kernel.dist2,sq]
    exact mul_le_mul b l (norm_nonneg _) (by norm_num)
  have low := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (p.saved_low U x k.val k.property) 2)
    (by norm_num : (0:ℝ) ≤ 2)
  rw [Sweep.term]
  have pos : 0 ≤ p.savedProd U x e := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have tp : 0 ≤ topTau a f := by unfold topTau; positivity
  refine (div_le_div₀ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) (Sweep.cycles f k.val))) le
      (Kernel.nonneg _ _) (by positivity)) (by positivity) low).trans_eq ?_
  unfold TopKernel.firstMass TopKernel.phase
  ring

#print axioms saved_top

#print axioms saved_later
#print axioms saved_gone
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

