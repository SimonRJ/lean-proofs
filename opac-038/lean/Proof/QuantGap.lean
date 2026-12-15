import FittedPowers

/-! Geometric spacing of the actual fitted depths is faster than every
fixed power of the logarithm of M. All indices below include the top.
The angular widths in these estimates are in radians. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw

theorem gap_cutoff (a : Sample) :
    (Moments.cutoff (index a.u):ℝ) ≤ 650*(a.M:ℝ)*Saddle.T a.M := by
  have b : (scale (index a.u):ℝ) ≤ 5*(a.M:ℝ) := by exact_mod_cast a.S.toSampling.scaleLower
  have c : 82+48*(index a.u:ℝ) ≤ 130*Saddle.T a.M := by
    have e : (index a.u:ℝ) ≤ Saddle.T a.M := TailTest.index_le a.S.toSampling
    linarith only [e,a.large]
  unfold Moments.cutoff
  push_cast
  have v := mul_le_mul b c (by positivity) (by positivity)
  linarith only [v]

theorem gap_blocks (a : Sample) : (blocks a:ℝ) ≤ Saddle.T a.M := by
  have t : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  change ((a.ks.length:ℕ):ℝ) ≤ _
  rw [Sample.ks,t,List.length_cons,List.length_cons]
  push_cast
  linarith only [Saddle.separation a.h a.S.toSampling a.g,Nat.cast_nonneg (α:=ℝ) a.L.length]

theorem gap_size (a : Sample) (f : ℕ → ℕ) (i : Index a) :
    √(a.M:ℝ) ≤ (fittedSource a f).size i * Saddle.T a.M ^ 6 := by
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have cp : 0 < Saddle.cube a.M := by linarith only [hc]
  have ct : 4*Saddle.cube a.M ≤ Saddle.T a.M := by
    have h : 4 ≤ (Saddle.cube a.M)^2 := by nlinarith only [hc]
    linarith only [he,mul_le_mul_of_nonneg_right h cp.le]
  have first := (Saddle.first_room a.h a.S.toSampling).2.2
  refine first.trans ?_
  rw [show Saddle.T a.M^6 = Saddle.T a.M * Saddle.T a.M^5 by ring,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    change (Saddle.startBlock a.M:ℝ)*2 ≤ (Saddle.startBlock a.M:ℝ) * Saddle.T a.M
    exact mul_le_mul_of_nonneg_left (by linarith only [a.large]) (by positivity)
  | succ i =>
    have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
    have lo := (le_div_iff₀ ap).mp (laterRatio_bounds a i).1
    have en : (Saddle.startBlock a.M:ℝ) ≤ laterBefore a i := by
      exact_mod_cast Nat.le_add_right (Saddle.startBlock a.M) (a.tail.take i.val).sum
    have tag : (fittedSource a f).size i.succ = laterDim a i := (suffix_size a i).symm
    rw [tag]
    linarith only [en,mul_le_mul_of_nonneg_right lo cp.le,
      mul_le_mul_of_nonneg_left ct (Nat.cast_nonneg (α:=ℝ) (laterDim a i)),
      congrArg (fun z => z*(laterBefore a i:ℝ)) hw]

theorem gap_rank (a : Sample) (f : ℕ → ℕ) (i : Index a) :
    (rank a.row:ℝ) ≤ (fittedSource a f).size i * Saddle.T a.M ^ 6 := by
  refine le_trans ?_ (gap_size a f i)
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [sq]
  exact_mod_cast a.fit.upper

theorem gap_size_ratio (a : Sample) (f : ℕ → ℕ) (i j : Index a) :
    ((fittedSource a f).size i:ℝ) ≤ (fittedSource a f).size j * Saddle.T a.M ^ 6 := by
  refine le_trans ?_ (gap_rank a f j)
  rw [← fitted_rank a]
  exact Finset.single_le_sum (f:=fun i : Index a => (a.fittedPlan.ks.get i:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)

/-- L+1 ≤ 34 (log M)^(2/3), where L is the number of later blocks. -/
theorem gap_count (a : Sample) :
    (a.tail.length:ℝ) + 1 ≤ 34*(Saddle.cube a.M)^2 := by
  have t : a.tail = second a.M :: a.L := by
    simp [Sample.tail,Sample.fittedPlan,plan,Heights.shape]
  rw [t,List.length_cons]
  push_cast
  obtain ⟨x,_,y⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have v := mul_le_mul_of_nonneg_right (Saddle.length_log a.h a.S.toSampling a.g)
    (by linarith only [x] : 0 ≤ Saddle.cube a.M)
  have k := mul_le_mul_of_nonneg_left y.ge (Nat.cast_nonneg (α:=ℝ) a.L.length)
  linarith only [v,k,pow_le_pow_left₀ (by norm_num) x 2]

theorem gap_exp (a : Sample) :
    exp (Saddle.cube a.M / 102) ≤ (a.M:ℝ)^(1/(3*((a.tail.length:ℝ)+1))) := by
  have mp : 0 < (a.M:ℝ) := by
    exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  rw [Real.rpow_def_of_pos mp,← mul_div_assoc,mul_one,Real.exp_le_exp,
    le_div_iff₀ (by positivity)]
  obtain ⟨x,y,_⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  change _ ≤ Saddle.T a.M
  linarith only [y,mul_le_mul_of_nonneg_right (gap_count a)
    (by linarith only [x] : 0 ≤ Saddle.cube a.M)]

theorem gap_poly {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      B * Saddle.T a.M ^ d ≤ (a.M:ℝ)^(1/(3*((a.tail.length:ℝ)+1))) := by
  let k := 3*d+1
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by unfold k; omega)
  obtain ⟨m,hm⟩ := exists_nat_gt (exp ((B*(102*k)^k)^3))
  refine ⟨m,?_⟩
  intro a am
  have hm' := Real.log_lt_log (Real.exp_pos _) (hm.trans_le (by exact_mod_cast am : (m:ℝ) ≤ a.M))
  rw [Real.log_exp] at hm'
  obtain ⟨hc,heq,_⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have cp : 0 < Saddle.cube a.M := by linarith only [hc]
  have low : B*(102*k)^k ≤ Saddle.cube a.M := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) cp.le
    rw [heq]; exact hm'.le
  have e : Saddle.cube a.M/(102*k) ≤ exp (Saddle.cube a.M/(102*k)) := by
    linarith only [Real.add_one_le_exp (Saddle.cube a.M/(102*k))]
  have g := pow_le_pow_left₀ (by positivity) e k
  rw [← Real.exp_nat_mul,show (k:ℝ)*(Saddle.cube a.M/(102*k)) = Saddle.cube a.M/102 by
    field_simp; ring] at g
  refine le_trans ?_ (g.trans (gap_exp a))
  rw [div_pow,le_div_iff₀ (by positivity),← heq,← pow_mul]
  have w := mul_le_mul_of_nonneg_left low (pow_nonneg cp.le (3*d))
  rw [show Saddle.cube a.M ^ k = (Saddle.cube a.M)^(3*d)*Saddle.cube a.M by
    unfold k; rw [pow_succ]]
  exact le_trans (le_of_eq (by ring)) w

theorem gap_third (a : Sample) :
    (a.M:ℝ)^(1/(3*((a.tail.length:ℝ)+1))) ≤ (a.M:ℝ)^((1:ℝ)/3) := by
  have mo : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  apply Real.rpow_le_rpow_of_exponent_le mo
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [Nat.cast_nonneg (α:=ℝ) a.tail.length]

theorem gap_depth {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ (f : ℕ → ℕ) (j : Index a),
      B*(Saddle.T a.M)^d * (fittedSource a f).depth j ≤ 1 := by
  obtain ⟨m,hm⟩ := gap_poly hB d
  refine ⟨m,?_⟩
  intro a am f j
  have mp : 0 < (a.M:ℝ) := by
    exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  change Fin (a.tail.length+1) at j
  induction j using Fin.cases with
  | zero => change B*(Saddle.T a.M)^d * 0 ≤ 1; simp
  | succ i =>
    rw [depth_later]
    exact (mul_le_mul ((hm a am).trans (gap_third a)) (laterDepth_scale a i).2
      (later_pos a i).le (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))

theorem gap_later (a : Sample) (i j : Fin a.tail.length) (h : i < j) :
    (a.M:ℝ)^(1/(3*((a.tail.length:ℝ)+1))) * laterDepth a i ≤ laterDepth a j := by
  have mo : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  have pm : 0 < (a.M:ℝ) := by linarith only [mo]
  simp only [laterDepth,Saddle.delta,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  rw [mul_comm,← Real.rpow_add pm,add_assoc,← add_div]
  apply Real.rpow_le_rpow_of_exponent_le mo
  apply add_le_add (le_refl _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show i.val+1+1 ≤ j.val+1 by omega)

theorem fitted_gap {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ i j : Index a, i < j →
      B*(Saddle.T a.M)^d * |(fittedSource a f).width i| ≤ (fittedSource a f).depth j ∧
      B*(Saddle.T a.M)^d * (fittedSource a f).depth i ≤ (fittedSource a f).depth j := by
  obtain ⟨m,hm⟩ := gap_poly (by positivity : 0 < 4096*B) d
  refine ⟨m,?_⟩
  intro a am f hf reg i j ij
  have mo : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  have pm : 0 < (a.M:ℝ) := by linarith only [mo]
  have hp : 0 < Saddle.T a.M := by linarith only [a.large]
  have tp : 0 < B*(Saddle.T a.M)^d := by positivity
  change Fin (a.tail.length+1) at j
  induction j using Fin.cases with
  | zero => exact False.elim ((not_lt.mpr (first_le a i)) ij)
  | succ j =>
    rw [depth_later]
    change Fin (a.tail.length+1) at i
    induction i using Fin.cases with
    | zero =>
      change B*(Saddle.T a.M)^d * |(fittedSource a f).width (first a)| ≤ _ ∧ B*(Saddle.T a.M)^d * 0 ≤ _
      rw [width_first,abs_of_nonneg (by unfold topTau; positivity : 0 ≤ topTau a f)]
      refine ⟨?_,by simpa using (later_pos a j).le⟩
      have tk : topTau a f ≤ 4096/(a.M:ℝ) := by
        have y := (topTurns_bounds hf reg).2.2
        rw [topTurns,div_le_div_iff₀ (by positivity) pm] at y
        rw [le_div_iff₀ pm]
        linarith only [y,Real.pi_le_four]
      refine (mul_le_mul_of_nonneg_left tk tp.le).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ pm]
      have w := mul_le_mul_of_nonneg_right
        (Saddle.radii (L:=a.tail.length) (l:=j.val+1) mo (by omega) j.isLt).1 pm.le
      rw [← Real.rpow_add_one pm.ne',show -(2:ℝ)/3 + 1 = 1/3 by norm_num] at w
      refine le_trans ?_ (((hm a am).trans (gap_third a)).trans w)
      exact le_of_eq (by ring)
    | succ i =>
      rw [depth_later,width_later,abs_of_nonneg (mul_nonneg (later_pos a i).le
        (laterSigma_step a i).1.le)]
      have hk := (mul_le_mul_of_nonneg_right (hm a am) (later_pos a i).le).trans
        (gap_later a i j (Fin.succ_lt_succ_iff.mp ij))
      have p := mul_pos tp (later_pos a i)
      have ls := (laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)).2.2.2.2
      constructor
      · linarith only [hk,p,mul_le_mul_of_nonneg_left ls p.le]
      · linarith only [hk,p]

#print axioms gap_size
#print axioms gap_rank
#print axioms gap_size_ratio
#print axioms gap_blocks
#print axioms gap_cutoff
#print axioms gap_depth
#print axioms gap_poly
#print axioms fitted_gap
end OPAC038.Torus.Iterated.Fitted.Outside

