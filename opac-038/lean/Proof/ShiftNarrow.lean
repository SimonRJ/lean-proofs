import ShiftBand
import ShiftPair
import ShiftSum

/-!
Centred high modes with simultaneous angular and radial deformation.
The reference replaces the outliers by a common angle and keeps every
inlier displacement. There is no division by the actual power sum.
-/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d M n t : ℕ} {R H u : ℝ} {f : ℕ → ℕ}
variable {X s z a b : Fin N → ℝ} {I : Finset (Fin N)}

theorem keep_pair (pn : 0 < N) (h : Narrow R X I) (hu : 0 ≤ u) (v : u*R ≤ 1/100)
    (m : Moves I (u*R) s z a b) (i : Fin N) (hi : i ∈ I) (j : Fin N) (hj : j ∈ I) :
    -((Iᶜ.card:ℝ)*(u*R)^2/10000) ≤ (N:ℝ)*(deficit X (wt s) a u i j -
      deficit (Outlier.replace X I) (wt z) b u i j) := by
  have p := mul_nonneg hu h.pos.le
  have step := stability pn p v m.actualRad m.refRad m.keepRad hi hj
  have bd : |u*(X i-X j)| ≤ 2*(u*R) := by
    rw [abs_mul,abs_of_nonneg hu]
    apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (h.size i hi) (h.size j hj))) hu).trans
    exact le_of_eq (by ring)
  have small := short_loss p v bd (m.actualArg i) (m.actualArg j)
  have step' : (N:ℝ)*|wt s i*wt s j-wt z i*wt z j| ≤ Iᶜ.card/100000 := by
    linarith only [step,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) Iᶜ.card),
      Nat.cast_nonneg (α:=ℝ) Iᶜ.card]
  have e := mul_le_mul step' small (Outlier.nonneg _) (by positivity)
  simp only [deficit,Outlier.replace,if_pos hi,if_pos hj,← m.keepArg i hi,← m.keepArg j hj,
    ← sub_mul]
  apply neg_le_of_abs_le
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_nonneg (Outlier.nonneg _)]
  linarith only [e]

theorem cross_pair (pn : 0 < N) (h : Narrow R X I) (hu : 0 ≤ u) (v : u*R ≤ 1/100)
    (m : Moves I (u*R) s z a b) (i : Fin N) (hi : i ∈ Iᶜ) (j : Fin N) (hj : j ∈ I) :
    loss (u*X i-u*X j)-loss (u*X j) - (loss (u*X i)/1000 + (u*R)^2/1000) ≤
      deficit X (wt s) a u i j - deficit (Outlier.replace X I) (wt z) b u i j := by
  have p := mul_nonneg hu h.pos.le
  have w : |u*X j| ≤ u*R := by
    rw [abs_mul,abs_of_nonneg hu];exact mul_le_mul_of_nonneg_left (h.size j hj) hu
  simp only [deficit,Outlier.replace,if_neg (mem_compl.mp hi),if_pos hj,← m.keepArg j hj,
    mul_sub,mul_zero]
  exact mixed p v w (weight_near pn p v m.actualRad i j)
    (weight_near pn p v m.refRad i j) (m.actualArg i) (m.actualArg j) (m.refArg i)

theorem far_pair (X : Fin N → ℝ) (u : ℝ) {y : ℝ} (m : Moves I y s z a b)
    (i : Fin N) (hi : i ∈ Iᶜ) (j : Fin N) (hj : j ∈ Iᶜ) :
    0 ≤ deficit X (wt s) a u i j - deficit (Outlier.replace X I) (wt z) b u i j := by
  have zero : deficit (Outlier.replace X I) (wt z) b u i j = 0 := by
    simp [deficit,Outlier.replace,mem_compl.mp hi,mem_compl.mp hj,m.pivotArg i hi j hj,loss]
  rw [zero,sub_zero,deficit]
  exact mul_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le (Outlier.nonneg _)

theorem square_gap (pn : 0 < N) (h : Narrow R X I) (hu : 0 ≤ u) (v : u*R ≤ 1/100)
    (m : Moves I (u*R) s z a b) :
    13/10*(N:ℝ)*(∑ i ∈ Iᶜ, loss (u*X i)) - 3/50*(N:ℝ)*Iᶜ.card*(u*R)^2 ≤
      ‖wave (Outlier.replace X I) (wt z) b u‖^2 - ‖wave X (wt s) a u‖^2 := by
  have p := mul_nonneg hu h.pos.le
  have r := (abs_le.mp (radial pn p v m.actualRad m.refRad m.keepRad)).2
  have e := pair_charge pn h hu v
    (fun i j => deficit X (wt s) a u i j - deficit (Outlier.replace X I) (wt z) b u i j)
    (fun i j => congrArg₂ (· - ·) (deficit_symm X _ _ _ i j)
      (deficit_symm (Outlier.replace X I) _ _ _ i j))
    (keep_pair pn h hu v m) (cross_pair pn h hu v m) (far_pair X u m)
  simp only [sum_sub_distrib] at e
  have t : 0 ≤ ∑ i ∈ Iᶜ, loss (u*X i) := sum_nonneg fun _ _ => Outlier.nonneg _
  rw [wave_square,wave_square]
  linarith only [r,e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) t,
    show 0 ≤ (N:ℝ)*Iᶜ.card*(u*R)^2 by positivity]

theorem narrow_wave (pn : 0 < N) (h : Narrow R X I) (hu : 0 ≤ u) (v : u*R ≤ 1/100)
    (m : Moves I (u*R) s z a b) {A B : ℂ} {ε : ℝ}
    (nn : 0 ≤ ε) (small : ε ≤ 1/4) (ex : ‖A‖ ≤ ε) (ey : ‖B‖ ≤ ε) :
    ‖wave X (wt s) a u + A‖ ≤ exp (drift R X I u/2+12*ε)*
      ‖wave (Outlier.replace X I) (wt z) b u + B‖ := by
  have ref := ref_square h hu v (wt_near pn (mul_nonneg hu h.pos.le) v m.refRad) m.refArg
  have rate := relative_exp pn ref (square_gap pn h hu v m)
  have big := le_mul_of_one_le_left nn (show (1:ℝ) ≤ N by exact_mod_cast pn)
  apply Perturbed.transfer (N:=N) (Perturbed.drift_floor pn h u) _ nn small _ _ rate
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    linarith only [ref.1,sq_nonneg (N:ℝ)]
  · rw [add_sub_cancel_left];exact ex.trans big
  · rw [add_sub_cancel_left];exact ey.trans big

variable {s₁ s₂ a₁ a₂ : ℕ → Fin N → ℝ}

/-- Each frequency may have different displacements. -/
theorem band_compare (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (g : Estimates (index t) f) (pn : 0 < N) (w : Narrow R X I) (sm : Small (index t) R)
    (mv : ∀ k ∈ Outlier.band (index t) (standard M),
      Moves I (omegaK k*R) (s₁ k) (s₂ k) (a₁ k) (a₂ k))
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (ha : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hb : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    bandProduct (index t) (standard M) f X s₁ a₁ A ≤
      exp (exponent (index t) (standard M) f R X I + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (Outlier.replace X I) s₂ a₂ B := by
  have e := Perturbed.cycle_error S g (standard M)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (add_le_add_left e (exponent (index t) (standard M) f R X I)))
    (band_nonneg _ _ _ _ _ _ _))
  rw [exponent,← sum_add_distrib,Real.exp_sum,bandProduct,bandProduct,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro k hk
  have v : standard M < k := (mem_Ico.mp hk).1
  rw [← mul_add,exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact narrow_wave pn w (freq_nn _) (small_frequency w.pos sm hk) (mv k hk)
    (by unfold Perturbed.tol;positivity) (Perturbed.tol_small S)
    (Perturbed.summed_later h S v hr A ha) (Perturbed.summed_later h S v hr B hb)

theorem narrow_product (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Sweep.Regular (index t) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M))
    (w : rad U ≤ radius M H/16)
    {s₁ s₂ a₁ a₂ : ℕ → Fin (Saddle.startBlock M) → ℝ}
    (mv : ∀ k ∈ Outlier.band (index t) (standard M),
      Moves (inside (radius M H) U) (omegaK k*radius M H) (s₁ k) (s₂ k) (a₁ k) (a₂ k))
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (ha : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hb : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    bandProduct (index t) (standard M) f X s₁ a₁ A ≤
      exp (-((Iᶜ.card:ℝ) * Saddle.startBlock M * H^2)/4194304 + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (Outlier.replace X I) s₂ a₂ B := by
  intro R I X
  have c : Cut R := top_cut h S pos size
  have sm : Small (index t) R := top_small h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have pr : 0 < (Saddle.startBlock M:ℝ) := by exact_mod_cast pn
  have a : Active R U := active_of_lt pn (w.trans_lt (by change R/16 < R/8;linarith [c.pos]))
  have z := (cutoffs S (standard_range (big_M S))).2
  have j : standard M ≤ scale (index t) := by omega
  apply (band_compare h S g.estimates pn (of_active c a) sm mv hr A B ha hb).trans
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  apply (exponent_bound S.big g.estimates j c sm U).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ)<16*Saddle.startBlock M)]
  have e : (Saddle.startBlock M:ℝ)^2 * H^2 / 262144 ≤ energy (index t) (standard M) f R :=
    scale_energy S hf g.estimates H
  unfold I
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (inside R U)ᶜ.card)]

end OPAC038.Shift
