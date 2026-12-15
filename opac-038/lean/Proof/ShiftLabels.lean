import TailClosure

/-!
## Counting choices of outliers in all the fitted blocks

Each label is a pair of a block index and an index in that block. A set
of labels receives the exponential of minus the sum of its block sizes,
counted once for each selected label. The closed product formula and the
bounds for the block sizes use no information about a contour.
-/

noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Labels
open Tilt Tilt.Growth Tilt.Sweep Tilt.Saddle

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def choices (α : Type) [Fintype α] [DecidableEq α] : Finset (Finset α) :=
  (Finset.univ : Finset α).powerset.erase ∅

def penalty (w : ι → ℕ) (J : Finset ι) := exp (-(∑ i ∈ J, (w i:ℝ)))

def total (w : ι → ℕ) := ∑ J ∈ choices ι, penalty w J

theorem total_eq (w : ι → ℕ) :
    total w = (∏ i, (1 + exp (-(w i:ℝ)))) - 1 := by
  have eq : ∀ J : Finset ι, penalty w J = ∏ i ∈ J, exp (-(w i:ℝ)) := by
    intro J
    rw [penalty,← Finset.sum_neg_distrib,Real.exp_sum]
  unfold total choices
  rw [sum_erase_eq_sub (by simp),prod_one_add]
  simp_rw [eq,prod_empty]

theorem linear_exp {x : ℝ} (p : 0 ≤ x) (b : x ≤ 1/2) : exp x - 1 ≤ 2*x := by
  have v := exp_bound_div_one_sub_of_interval p (by linarith : x < 1)
  rw [sub_le_iff_le_add]
  apply v.trans
  rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
  linarith only [mul_le_mul_of_nonneg_left b p]

theorem total_bound (w : ι → ℕ) {x : ℝ}
    (cost : (∑ i, exp (-(w i:ℝ))) ≤ x) (small : x ≤ 1/2) :
    total w ≤ 2*x := by
  have nn : 0 ≤ x := (sum_nonneg fun i _ => (exp_pos _).le).trans cost
  rw [total_eq]
  apply le_trans _ (linear_exp nn small)
  apply sub_le_sub_right
  apply le_trans _ (exp_le_exp.mpr cost)
  rw [Real.exp_sum]
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- One full block, with explicit decay for every nonempty label set. -/
theorem top {N : ℕ} (h : 400 ≤ N) :
    (∑ J ∈ choices (Fin N), exp (-((N:ℝ)*J.card))) ≤ 2*exp (-((N:ℝ)/2)) ∧
    2*exp (-((N:ℝ)/2)) ≤ 1/100000 := by
  have m : (400:ℝ) ≤ N := by exact_mod_cast h
  have s : (N:ℝ) ≤ exp ((N:ℝ)/2) := by
    have a := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (N:ℝ)/4+1)
      (Real.add_one_le_exp ((N:ℝ)/4)) 2
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*((N:ℝ)/4) = N/2 by push_cast;ring] at a
    linarith only [a,sq_nonneg ((N:ℝ)/4-1)]
  have d : exp (-((N:ℝ)/2)) ≤ 1/200000 := by
    have a : 67 ≤ exp ((N:ℝ)/6) := by linarith only [m,Real.add_one_le_exp ((N:ℝ)/6)]
    have b := pow_le_pow_left₀ (by norm_num) a 3
    rw [← Real.exp_nat_mul,show (↑(3:ℕ):ℝ)*((N:ℝ)/6) = N/2 by push_cast;ring] at b
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [b])
  constructor
  · have e : (∑ J ∈ choices (Fin N), exp (-((N:ℝ)*J.card))) =
        total (fun _ : Fin N => N) := by
      unfold total
      refine sum_congr rfl fun J _ => ?_
      rw [penalty,sum_const,nsmul_eq_mul,mul_comm]
    rw [e]
    refine total_bound _ ?_ (by linarith only [d])
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right s (exp_pos _).le).trans
    rw [← exp_add,show (N:ℝ)/2 + -(N:ℝ) = -((N:ℝ)/2) by ring]
  · linarith only [d]

abbrev Label (ks : List ℕ) := Σ i : Fin ks.length, Fin (ks.get i)

def size (ks : List ℕ) (j : Label ks) := ks.get j.1

theorem card (ks : List ℕ) : Fintype.card (Label ks) = ks.sum := by
  simp only [Label,Fintype.card_sigma,Fintype.card_fin]
  rw [← List.sum_ofFn,List.ofFn_get]

/-- This product includes all nonempty choices of labels over all blocks,
    even those impossible for a particular angular clipping rule. -/
theorem blocks (ks : List ℕ) :
    total (size ks) =
      (∏ i : Fin ks.length, (1 + exp (-(ks.get i:ℝ)))^(ks.get i)) - 1 := by
  rw [total_eq,Fintype.prod_sigma]
  simp only [size,prod_const,card_univ,Fintype.card_fin]

variable {M n u : ℕ} {t : List ℕ}

theorem block_bound {ks : List ℕ} (big : 2 ≤ M) (rank : ks.sum ≤ M)
    (lower : ∀ k ∈ ks, 3 * log (M:ℝ) ≤ k) :
    total (size ks) ≤ 2/(M:ℝ)^2 := by
  have m : (2:ℝ) ≤ M := by exact_mod_cast big
  have p : 0 < (M:ℝ) := by linarith
  have a (i : Label ks) (_ : i ∈ Finset.univ) :
      exp (-(size ks i:ℝ)) ≤ 1/(M:ℝ)^3 := by
    apply le_trans (exp_le_exp.mpr (neg_le_neg (lower _ (List.get_mem ks i.1))))
    rw [exp_neg,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log p,← one_div]
  have scale : (∑ i, exp (-(size ks i:ℝ))) ≤ 1/(M:ℝ)^2 := by
    apply (sum_le_card_nsmul _ _ _ a).trans
    rw [card_univ,card,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (show (ks.sum:ℝ) ≤ M by exact_mod_cast rank)
      (by positivity)).trans
    exact le_of_eq (by field_simp;ring)
  have v : 1/(M:ℝ)^2 ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [div_eq_mul_one_div (2:ℝ)]
  exact total_bound (size ks) scale v

/-- Room in the first block pays for the subsequent step size, even
    accounting for the rounding by one in the odd second block. -/
theorem start_lower (h : threshold ≤ u) (S : Sampling (index u) n M) :
    4 * T M^2 ≤ (startBlock M:ℝ) ∧ 4 * T M ≤ step M * (startBlock M:ℝ) := by
  have b := large h S
  have p : 0 < T M := by linarith only [b]
  have m : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  have z := pow_le_pow_left₀ (by positivity) (scale_power b m) 3
  rw [← pow_mul,← rpow_mul_natCast m.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one] at z
  have r : T M^9 ≤ √(M:ℝ) := by
    rw [Real.le_sqrt (by positivity) m.le,← pow_mul]
    exact z
  have e := r.trans (first_room h S).2.2
  have k : 8 ≤ T M^2 := by nlinarith only [b]
  have a : 4 * T M^2 ≤ (startBlock M:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < T M^5)
    linarith only [e,mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ T M^7)]
  refine ⟨a,?_⟩
  obtain ⟨lh,ch,eq⟩ := cube_facts b
  have c : cube M ≤ T M := by
    have t := le_self_pow₀ (by linarith only [lh] : 1 ≤ cube M) (by decide : 3 ≠ 0)
    rwa [ch] at t
  apply le_of_mul_le_mul_right _ (by linarith only [lh] : 0 < cube M)
  rw [mul_right_comm (step M),eq,one_mul]
  linarith only [a,mul_le_mul_of_nonneg_left c p.le]

theorem tail_lower {R : ℕ} (a : Tail M R t) (p : 0 < step M)
    (base : 4 * T M ≤ step M * (startBlock M:ℝ)) (r : startBlock M ≤ R) :
    ∀ k ∈ t, 4 * T M ≤ (k:ℝ) := by
  induction a with
  | stop m h => simp
  | more m l before rest ih =>
    intro k hk
    rcases List.mem_cons.mp hk with eq|hl
    · subst k
      exact (base.trans (mul_le_mul_of_nonneg_left
        (show (startBlock M:ℝ) ≤ m by exact_mod_cast r) p.le)).trans (Nat.le_ceil _)
    · exact ih (by omega) _ hl

theorem fitted_lower (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) (Y : Heights M t) :
    ∀ k ∈ (plan g Y).ks, 3 * log (M:ℝ) ≤ (k:ℝ) := by
  obtain ⟨a,z⟩ := start_lower h S
  have b := large h S
  have p := (step_small (initial h) S).1
  have r : 0 < (startBlock M:ℝ) := by unfold startBlock;positivity
  have s : step M * (startBlock M:ℝ) ≤ (second M:ℝ)+1 :=
    (odd_bounds (mul_pos p r)).2.2
  have ks : (plan g Y).ks = startBlock M :: second M :: t :=
    by simp [Layout.Plan.ks,plan,Y.shape,startBlock]
  rw [ks]
  intro k hk
  change 3 * T M ≤ _
  rcases List.mem_cons.mp hk with eq|hl
  · subst k
    nlinarith only [a,b]
  rcases List.mem_cons.mp hl with eq|ht
  · subst k
    linarith only [s,z,b]
  have e := tail_lower g.follows p z (Nat.le_add_right _ _) k ht
  linarith only [e,b]

theorem fitted_total (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) (Y : Heights M t) :
    total (size (plan g Y).ks) ≤ 2/(M:ℝ)^2 := by
  refine block_bound (by have := big_M S;omega) ?_ (fitted_lower h S g Y)
  have e : (plan g Y).ks.sum = Layout.lengthOf (plan g Y).k (plan g Y).b (plan g Y).rest := by
    simp only [Layout.Plan.ks,Layout.lengthOf,Layout.lengths,List.sum_cons,Nat.add_assoc]
  rw [e]
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by rw [sq];exact (plan g Y).upper)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

/-- The reference majorants may depend on the entire outlier set. What
    has to be uniform in the labels is an upper bound on their integrals. -/
theorem integrated (w : ι → ℕ) (F : Finset ι → Ω → ℂ) (V : Finset ι → Ω → ℝ)
    (hi : ∀ J ∈ choices ι, Integrable (V J) μ)
    (cap : ∀ J ∈ choices ι, (∫ y, V J y ∂μ) ≤ B)
    (point : ∀ J ∈ choices ι, ∀ᵐ y ∂μ, ‖F J y‖ ≤ penalty w J * V J y) :
    (∫ y, ∑ J ∈ choices ι, ‖F J y‖ ∂μ) ≤ total w * B := by
  have all : ∀ᵐ y ∂μ, ∀ J ∈ choices ι, ‖F J y‖ ≤ penalty w J * V J y :=
    (Filter.eventually_all_finset _).mpr point
  have hv (J : Finset ι) (hj : J ∈ choices ι) :
      Integrable (fun y => penalty w J * V J y) μ := (hi J hj).const_mul _
  apply (integral_mono_of_nonneg _ (integrable_finset_sum _ hv) _).trans
  · rw [integral_finset_sum _ hv,total,Finset.sum_mul]
    apply sum_le_sum
    intro J hj
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (cap J hj) (exp_pos _).le
  · filter_upwards with y using sum_nonneg (fun _ _ => norm_nonneg _)
  · filter_upwards [all] with y hy using sum_le_sum hy

/-- Application to the actual sizes of every fitted plan. The pointwise
    penalty and the common reference integral cap are explicit hypotheses. -/
theorem fitted_integral (h : threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M t) (Y : Heights M t)
    (F : Finset (Label (plan g Y).ks) → Ω → ℂ)
    (V : Finset (Label (plan g Y).ks) → Ω → ℝ)
    (nn : 0 ≤ B)
    (hi : ∀ J ∈ choices (Label (plan g Y).ks), Integrable (V J) μ)
    (cap : ∀ J ∈ choices (Label (plan g Y).ks), (∫ y, V J y ∂μ) ≤ B)
    (point : ∀ J ∈ choices (Label (plan g Y).ks), ∀ᵐ y ∂μ,
      ‖F J y‖ ≤ penalty (size (plan g Y).ks) J * V J y) :
    (∫ y, ∑ J ∈ choices (Label (plan g Y).ks), ‖F J y‖ ∂μ) ≤ 2/(M:ℝ)^2 * B :=
  (integrated _ F V hi cap point).trans (mul_le_mul_of_nonneg_right (fitted_total h S g Y) nn)

end OPAC038.Labels
