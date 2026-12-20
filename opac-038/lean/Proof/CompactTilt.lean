import CompactEnsemble

/-!
For exponential tilting, absorb the square root of the weight in each
column of the evaluation determinant. A triangular change of basis
restores orthonormality without changing the degree filtration.
-/
noncomputable section
open MeasureTheory Finset Matrix Real
namespace OPAC038.Compact.ExpTilt

abbrev Family := ℕ → ℝ → ℝ
def Span (F : Family) (k : ℕ) (g : ℝ → ℝ) :=
  ∃ c : ℕ → ℝ, ∀ x, g x = ∑ i ∈ range k, c i * F i x

namespace Span
variable {F G : Family} {k m : ℕ} {g h : ℝ → ℝ}

theorem basis (F : Family) {i k : ℕ} (hi : i < k) : Span F k (F i) := by
  refine ⟨fun j => if i = j then 1 else 0,fun x => ?_⟩
  simp [ite_mul, hi]
theorem weaken (a : Span F k g) (hk : k ≤ m) : Span F m g := by
  obtain ⟨c,e⟩ := a
  refine ⟨fun i => if i < k then c i else 0, fun x => ?_⟩
  rw [e]
  apply Eq.trans _ (sum_subset (range_mono hk) (f:=fun i =>
    (if i<k then c i else (0:ℝ)) * F i x)
    (by intro i _ h; simp [show ¬i<k by simpa using h]))
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]
theorem scaled (a : Span F k g) (b : ℝ) : Span F k (fun x => b * g x) := by
  obtain ⟨c,e⟩ := a
  exact ⟨fun i => b * c i, fun x => by simp only [e,Finset.mul_sum,mul_assoc]⟩
theorem sub (a : Span F k g) (b : Span F k h) : Span F k (fun x => g x - h x) := by
  obtain ⟨c,e⟩ := a
  obtain ⟨d,f⟩ := b
  exact ⟨fun i => c i - d i, fun x => by simp only [e,f,sub_mul,sum_sub_distrib]⟩
theorem add (a : Span F k g) (b : Span F k h) : Span F k (fun x => g x + h x) := by
  obtain ⟨c,e⟩ := a
  obtain ⟨d,f⟩ := b
  exact ⟨fun i => c i + d i, fun x => by simp only [e,f,add_mul,sum_add_distrib]⟩
theorem transport (a : Span F k g) (h : ∀ i, i < k → Span G m (F i)) :
    Span G m g := by
  obtain ⟨c,e⟩ := a
  have aux (s : Finset ℕ) (hs : s ⊆ range k) :
      Span G m (fun x => ∑ i ∈ s, c i * F i x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => by simp⟩
    | @insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact ((h i (mem_range.mp (hs (mem_insert_self i s)))).scaled _).add
        (ih (subset_trans (subset_insert _ _) hs))
  rw [funext e]
  exact aux _ (Subset.refl _)
theorem times (a : Span F k g) (w : ℝ → ℝ) :
    Span (fun i x => w x * F i x) k (fun x => w x * g x) := by
  obtain ⟨c,e⟩ := a
  refine ⟨c, fun x => ?_⟩
  simp only [e,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
end Span

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ}

structure Initial (μ : Measure ℝ) (F Q : Family) (k : ℕ) : Prop where
  cont : ∀ i, Continuous (Q i)
  orth : ∀ i j, i < k → j < k → (∫ x, Q i x * Q j x ∂μ) = if i = j then 1 else 0
  forward : ∀ i < k, Span F (i+1) (Q i)
  reverse : ∀ i < k, Span Q (i+1) (F i)

def rest (F Q : Family) (μ : Measure ℝ) (k : ℕ) (x : ℝ) :=
  F k x - ∑ j ∈ range k, (∫ y, F k y * Q j y ∂μ) * Q j x

variable {F Q : Family} {k : ℕ}

theorem rest_orth (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (hf : ∀ i, Continuous (F i)) (a : Initial μ F Q k) {i : ℕ} (hi : i < k) :
    (∫ x, rest F Q μ k x * Q i x ∂μ) = 0 := by
  let c (j : ℕ) := ∫ y, F k y * Q j y ∂μ
  have e (x : ℝ) : rest F Q μ k x * Q i x =
      F k x * Q i x - ∑ j ∈ range k, c j * (Q j x * Q i x) := by
    simp only [rest,c,sub_mul,Finset.sum_mul,mul_assoc]
  have h (j : ℕ) := (Frame.compact_integrable ((a.cont j).mul (a.cont i)) hs).const_mul (c j)
  simp_rw [e]
  rw [integral_sub (Frame.compact_integrable ((hf k).mul (a.cont i)) hs)
      (integrable_finset_sum _ (fun j _ => h j)),
    integral_finset_sum _ (fun j _ => h j)]
  have s : (∑ j ∈ range k, ∫ x, c j * (Q j x * Q i x) ∂μ) = c i := by
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [integral_const_mul,a.orth i i hi hi,if_pos rfl,mul_one]
    · intro j hj ne
      rw [integral_const_mul,a.orth j i (mem_range.mp hj) hi,if_neg ne,mul_zero]
  rw [s]
  exact sub_self _

theorem rest_positive (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (hf : ∀ i, Continuous (F i)) (a : Initial μ F Q k)
    (free : ∀ g, Span F k g → ¬(F k =ᵐ[μ] g)) :
    0 < ∫ x, rest F Q μ k x * rest F Q μ k x ∂μ := by
  have h : Continuous (rest F Q μ k) :=
    (hf k).sub (continuous_finset_sum _ fun j _ => continuous_const.mul (a.cont j))
  have b : 0 ≤ (fun x => rest F Q μ k x * rest F Q μ k x) := fun x => mul_self_nonneg _
  refine lt_of_le_of_ne (integral_nonneg b) (fun v => ?_)
  have z := (integral_eq_zero_iff_of_nonneg b
    (Frame.compact_integrable (h.mul h) hs)).mp v.symm
  let g (x : ℝ) := ∑ j ∈ range k, (∫ y, F k y * Q j y ∂μ) * Q j x
  have u : Span Q k g := ⟨_, fun _ => rfl⟩
  apply free g (u.transport (fun j hj => (a.forward j hj).weaken hj))
  filter_upwards [z] with x hx
  have w : rest F Q μ k x = 0 := mul_self_eq_zero.mp hx
  exact sub_eq_zero.mp w

end OPAC038.Compact.ExpTilt

namespace OPAC038.Compact.ExpTilt
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ}
variable {F Q : Family} {k : ℕ}

theorem advance (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (hf : ∀ i, Continuous (F i)) (a : Initial μ F Q k)
    (free : ∀ g, Span F k g → ¬(F k =ᵐ[μ] g)) :
    ∃ V, Initial μ F V (k+1) := by
  let R := rest F Q μ k
  let d := √(∫ x, R x * R x ∂μ)
  have v : 0 < ∫ x, R x * R x ∂μ := rest_positive hs hf a free
  have dp : 0 < d := sqrt_pos.mpr v
  let V (i : ℕ) := if i = k then (fun x => d⁻¹ * R x) else Q i
  have now : V k = (fun x => d⁻¹ * R x) := if_pos rfl
  have old (i : ℕ) (hi : i < k) : V i = Q i := if_neg hi.ne
  have h : Continuous R :=
    (hf k).sub (continuous_finset_sum _ fun j _ => continuous_const.mul (a.cont j))
  have orth (i : ℕ) (hi : i < k) :
      (∫ x, V k x * V i x ∂μ) = 0 := by
    rw [now,old i hi]
    simp only [mul_assoc]
    rw [integral_const_mul,show (∫ x, R x * Q i x ∂μ) = 0 from rest_orth hs hf a hi,mul_zero]
  have uv (i : ℕ) (hi : i < k) : Span V (i+1) (Q i) := by
    rw [← old i hi]
    exact Span.basis _ (by omega)
  refine ⟨V,?_,?_,?_,?_⟩
  · intro i
    by_cases b : i = k
    · rw [b,now];exact continuous_const.mul h
    rw [show V i = Q i from if_neg b];exact a.cont i
  · intro i j hi hj
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|u
    · rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|w
      · rw [now,if_pos rfl]
        simp only [show ∀ x : ℝ, (d⁻¹ * R x)*(d⁻¹ * R x)= (d^2)⁻¹*(R x * R x)
          by intro x; rw [← inv_pow];ring]
        rw [integral_const_mul, show d^2 = ∫ x, R x * R x ∂μ from sq_sqrt v.le,inv_mul_cancel₀ v.ne']
      · rw [orth j w,if_neg w.ne']
    · rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|w
      · simp_rw [mul_comm (V i _)]
        rw [orth i u,if_neg u.ne]
      · rw [old i u,old j w];exact a.orth i j u w
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|u
    · subst i
      rw [now]
      have b : Span Q k (fun x => ∑ j ∈ range k, (∫ y, F k y*Q j y ∂μ)*Q j x) :=
        ⟨_,fun _ => rfl⟩
      exact ((Span.basis F (by omega : k < k+1)).sub
        (b.transport (m:=k+1) (fun j hj => (a.forward j hj).weaken (by omega)))).scaled _
    · rw [old i u]; exact a.forward i u
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|u
    · subst i
      have b : Span Q k (fun x => ∑ j ∈ range k, (∫ y, F k y*Q j y ∂μ)*Q j x) :=
        ⟨_,fun _ => rfl⟩
      have z := ((Span.basis V (by omega : k < k+1)).scaled d).add
        (b.transport (m:=k+1) (fun j hj => (uv j hj).weaken (by omega)))
      rw [now] at z
      simpa only [← mul_assoc d, mul_inv_cancel₀ dp.ne',one_mul,R,rest,sub_add_cancel] using z
    · exact (a.reverse i u).transport (fun j hj => (uv j (by omega)).weaken hj)

theorem build_initial (hs : ∀ᵐ x ∂μ, |x| ≤ D)
    (hf : ∀ i, Continuous (F i))
    (free : ∀ i < k, ∀ g, Span F i g → ¬(F i =ᵐ[μ] g)) :
    ∃ V, Initial μ F V k := by
  induction k with
  | zero => exact ⟨F,hf,by intros;omega,by intros;omega,by intros;omega⟩
  | succ m ih =>
    obtain ⟨V,a⟩ := ih (fun i hi => free i (by omega))
    exact advance hs hf a (free m (by omega))

theorem independent (B : Frame μ D n) {w : ℝ → ℝ} (hw : ∀ x, 0 < w x)
    (i : ℕ) (hi : i < n+2) (g : ℝ → ℝ)
    (u : Span (fun j x => w x * B.P j x) i g) :
    ¬((fun x => w x * B.P i x) =ᵐ[μ] g) := by
  intro a
  obtain ⟨c,e⟩ := u
  have t : (fun x => B.P i x * B.P i x) =ᵐ[μ]
      (fun x => ∑ j ∈ range i, c j * (B.P j x * B.P i x)) := by
    filter_upwards [a] with x hx
    have u : B.P i x = ∑ j ∈ range i, c j * B.P j x := by
      apply mul_left_cancel₀ (hw x).ne'
      rw [hx,e,Finset.mul_sum]
      exact sum_congr rfl (fun j _ => mul_left_comm _ _ _)
    conv_lhs => lhs;rw [u]
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  have z := integral_congr_ae t
  rw [B.orth i i (by omega) (by omega),if_pos rfl,
    integral_finset_sum _ (fun j _ => (B.product j i).const_mul (c j)),
    sum_eq_zero (fun j hj => by
      have := mem_range.mp hj
      rw [integral_const_mul,B.orth j i (by omega) (by omega),if_neg this.ne,mul_zero])] at z
  exact one_ne_zero z

theorem orthogonalize (B : Frame μ D n) {w : ℝ → ℝ} (cw : Continuous w) (hw : ∀ x, 0 < w x) :
    ∃ C : Frame μ D n, ∀ i ≤ n+1, Span C.P (i+1) (fun x => w x * B.P i x) := by
  let F : Family := fun i x => w x * B.P i x
  obtain ⟨Q,a⟩ := build_initial B.support (F:=F) (fun i => cw.mul (B.cont i))
    (k:=n+2) (independent B hw)
  have step (i : ℕ) (hi : i ≤ n) :
      Span Q (i+2) (fun x => x * Q i x) := by
    have eq (j : ℕ) (hj : j < i+1) : Span F (i+2) (fun x => x * F j x) := by
      have b : Span B.P (j+2) (fun x => x * B.P j x) := B.step j (by omega)
      have h := (b.times w).weaken (m:=i+2) (by omega)
      simp only [F,mul_left_comm _ (w _)] at h ⊢
      exact h
    have u := (a.forward i (by omega)).times (fun x => x)
    have v : Span F (i+2) (fun x => x * Q i x) := u.transport eq
    exact v.transport (fun j hj => (a.reverse j (by omega)).weaken hj)
  exact ⟨⟨B.pos,B.support,Q,a.cont,fun i j hi hj => a.orth i j (by omega) (by omega),step⟩,
    fun i hi => a.reverse i (by omega)⟩

end OPAC038.Compact.ExpTilt

namespace OPAC038.Compact.ExpTilt
open Ensemble
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ}

/-- The tilted determinant law is a nonnegative constant times
the determinant law of a new orthonormal system for the same measure. -/
theorem determinant (B : Frame μ D n) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    ∃ (C : Frame μ D n) (d : ℝ), 0 ≤ d ∧ ∀ x,
    (alt B.table x)^2 * exp (t * ∑ i, f (x i)) = d * (alt C.table x)^2 := by
  let w (x : ℝ) := exp (t * f x / 2)
  have cw : Continuous w := ((continuous_const.mul hf).div_const _).rexp
  obtain ⟨C,hC⟩ := orthogonalize B cw (fun x => exp_pos _)
  have a (i : Fin (n+1)) : Span C.P (n+1) (fun z => w z * B.P i z) :=
    (hC i i.isLt.le).weaken i.isLt
  choose c hc using a
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (fun i j => c i j.val)
  refine ⟨C,A.det^2,sq_nonneg _,?_⟩
  intro x
  have m : eval B.table x * Matrix.diagonal (fun j => w (x j)) = A * eval C.table x := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    change B.P i (x j) * w (x j) = ∑ k : Fin (n+1), c i k.val * C.P k.val (x j)
    have u := hc i (x j)
    dsimp only at u
    rw [mul_comm,u,← Fin.sum_univ_eq_sum_range]
  have e : exp (t * ∑ i, f (x i)) = (∏ i, w (x i))^2 := by
    rw [Finset.mul_sum,Real.exp_sum,← Finset.prod_pow]
    apply prod_congr rfl
    intro i _
    unfold w
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have b := congrArg Matrix.det m
  rw [det_mul,det_diagonal,det_mul] at b
  rw [e,← mul_pow,← mul_pow]
  exact congrArg (fun z : ℝ => z^2) b

end OPAC038.Compact.ExpTilt

namespace OPAC038.Compact.ExpTilt
open Ensemble Filter Topology
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ}

/-- The scalar implication from a second logarithmic derivative bound. -/
theorem quadratic {Z Y W : ℝ → ℝ} {C : ℝ}
    (pos : ∀ t, 0 < Z t) (zero : Y 0 = 0)
    (dZ : ∀ t, HasDerivAt Z (Y t) t) (dY : ∀ t, HasDerivAt Y (W t) t)
    (cw : Continuous W) (curv : ∀ t, W t * Z t - Y t ^ 2 ≤ C * Z t ^ 2) (t : ℝ) :
    Z t ≤ Z 0 * exp (C*t^2/2) := by
  let g (t : ℝ) := Y t / Z t - C*t
  let h (t : ℝ) := log (Z t) - C*t^2/2
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun x => (dY x).continuousAt
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun x => (dZ x).continuousAt
  let u (t : ℝ) := (W t * Z t - Y t * Y t) / (Z t)^2 - C
  have cu : Continuous u := (((cw.mul cz).sub (cy.mul cy)).div (cz.pow 2)
    (fun x => pow_ne_zero _ (pos x).ne')).sub continuous_const
  have du (x : ℝ) : HasDerivAt g (u x) x := by
    simpa only [g,u,mul_one] using (((dY x).div (dZ x) (pos x).ne').sub
        ((hasDerivAt_id' x).const_mul C))
  have hg : Antitone g := by
    intro a b hab
    have s : 0 ≤ ∫ x in a..b, -u x := by
      apply intervalIntegral.integral_nonneg hab
      intro x _
      unfold u
      rw [neg_nonneg,sub_nonpos,div_le_iff₀ (by have := pos x; positivity),← sq]
      exact curv x
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => du x) (cu.intervalIntegrable a b)] at s
    linarith
  have gz : g 0 = 0 := by simp [g,zero]
  have dh (x : ℝ) : HasDerivAt h (g x) x := by
    have d := ((dZ x).log (pos x).ne').sub ((((hasDerivAt_id' x).pow 2).const_mul C).div_const 2)
    convert d using 1
    unfold g
    norm_num
    ring
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have z : h t ≤ h 0 := by
    rcases le_total t 0 with l|l
    · have s : 0 ≤ ∫ x in t..0, g x := intervalIntegral.integral_nonneg l
        (fun x hx => gz.ge.trans (hg hx.2))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => dh x) (cg.intervalIntegrable t 0)] at s
      exact sub_nonneg.mp s
    · have s : 0 ≤ ∫ x in (0:ℝ)..t, -g x := intervalIntegral.integral_nonneg l
        (fun x hx => neg_nonneg.mpr ((hg hx.1).trans gz.le))
      rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => dh x) (cg.intervalIntegrable 0 t)] at s
      exact sub_nonpos.mp (neg_nonneg.mp s)
  have a : log (Z t) ≤ log (Z 0) + C*t^2/2 := by
    simp only [h,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,sub_zero] at z
    exact sub_le_iff_le_add.mp z
  have e := exp_le_exp.mpr a
  rw [Real.exp_add,exp_log (pos t),exp_log (pos 0)] at e
  exact e

abbrev Point (n : ℕ) := Fin (n+1) → ℝ

theorem box (B : Frame μ D n) :
    ∃ K : Set (Point n), IsCompact K ∧ ∀ᵐ x ∂pm μ (n+1), x ∈ K := by
  refine ⟨Set.pi Set.univ (fun _ : Fin (n+1) => Set.Icc (-D) D),
    isCompact_univ_pi (fun _ => isCompact_Icc),?_⟩
  have h (i : Fin (n+1)) : ∀ᵐ x ∂pm μ (n+1), |x i| ≤ D :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin (n+1) => μ) (i:=i)).eventually B.support
  filter_upwards [eventually_all.mpr h] with x hx
  exact fun i _ => abs_le.mp (hx i)

theorem box_integrable (B : Frame μ D n) {f : Point n → ℝ}
    (hf : Continuous f) : Integrable f (pm μ (n+1)) := by
  obtain ⟨K,hK,a⟩ := box B
  unfold pm at *
  have c := hf.continuousOn.integrableOn_compact (μ:=Measure.pi fun _ : Fin (n+1) => μ) hK
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem a] at c
  exact c

theorem moving_integral (B : Frame μ D n) {X A : Point n → ℝ}
    (hx : Continuous X) (ha : Continuous A) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, A x * exp (s * X x) ∂pm μ (n+1))
      (∫ x, A x * X x * exp (t * X x) ∂pm μ (n+1)) t := by
  let F (s : ℝ) (x : Point n) := A x * exp (s * X x)
  let G (s : ℝ) (x : Point n) := A x * X x * exp (s * X x)
  have cf (s) : Continuous (F s) := ha.mul (continuous_const.mul hx).rexp
  have cg (s) : Continuous (G s) := (ha.mul hx).mul (continuous_const.mul hx).rexp
  have joint : Continuous (Function.uncurry G) :=
    ((ha.comp continuous_snd).mul (hx.comp continuous_snd)).mul
      (continuous_fst.mul (hx.comp continuous_snd)).rexp
  obtain ⟨K,hK,a⟩ := box B
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn
    joint.continuousOn
  have lim : ∀ᵐ x ∂pm μ (n+1), ∀ s ∈ Metric.ball t 1, ‖G s x‖ ≤ C := by
    filter_upwards [a] with x hx'
    intro s hs
    exact hC (s,x) ⟨Metric.ball_subset_closedBall hs,hx'⟩
  have di : ∀ᵐ x ∂pm μ (n+1), ∀ s ∈ Metric.ball t 1, HasDerivAt (F · x) (G s x) s := by
    filter_upwards with x s _
    convert ((((hasDerivAt_id' s).mul_const (X x)).exp).const_mul (A x)) using 1
    unfold G
    ring
  have int : Integrable (fun _ => C) (pm μ (n+1)) := by unfold pm; exact integrable_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (bound:=fun _ => C)
    zero_lt_one (Eventually.of_forall (fun s => (cf s).aestronglyMeasurable))
    (box_integrable B (cf t)) (cg t).aestronglyMeasurable lim int di).2

end OPAC038.Compact.ExpTilt

namespace OPAC038.Compact.Frame
open ExpTilt Ensemble
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ}
    (B : Frame μ D n) {f : ℝ → ℝ}

def baseDensity (x : Point n) := (alt B.table x)^2
def tilt (f : ℝ → ℝ) (t : ℝ) (x : Point n) :=
  B.baseDensity x * exp (t * B.centered f x)

omit [IsFiniteMeasure μ] in
theorem base_cont : Continuous B.baseDensity := by
  have h : Continuous (eval B.table) := continuous_matrix (fun i j =>
    (B.cont i.val).comp (continuous_apply j))
  exact h.matrix_det.pow 2

omit [IsFiniteMeasure μ] in
theorem centered_cont (hf : Continuous f) : Continuous (B.centered f) :=
  (continuous_finset_sum _ (fun i _ => hf.comp (continuous_apply i))).sub continuous_const

omit [IsFiniteMeasure μ] in
theorem tilt_cont (hf : Continuous f) (t : ℝ) : Continuous (B.tilt f t) :=
  B.base_cont.mul (continuous_const.mul (B.centered_cont hf)).rexp

theorem tilt_pos (hf : Continuous f) (t : ℝ) :
    0 < ∫ x, B.tilt f t x ∂pm μ (n+1) := by
  have h : 0 ≤ B.tilt f t :=
    fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  refine lt_of_le_of_ne (integral_nonneg h) (fun e => ?_)
  have a := (integral_eq_zero_iff_of_nonneg h (box_integrable B (B.tilt_cont hf t))).mp e.symm
  have b : B.baseDensity =ᵐ[pm μ (n+1)] fun _ => 0 := by
    filter_upwards [a] with x hx
    exact (mul_eq_zero.mp hx).resolve_right (exp_pos _).ne'
  have u := integral_congr_ae b
  rw [integral_zero] at u
  change (∫ x, (alt B.table x)^2 ∂pm μ (n+1)) = 0 at u
  rw [B.normalization] at u
  have v : 0 < normFactor (n+1) := by
    unfold normFactor
    exact_mod_cast Fintype.card_pos (α:=Equiv.Perm (Fin (n+1)))
  exact v.ne' u

theorem tilt_model (hf : Continuous f) (t : ℝ) :
    ∃ (C : Frame μ D n) (d : ℝ), 0 ≤ d ∧ ∀ x,
      B.tilt f t x = d * C.baseDensity x := by
  obtain ⟨C,d,p,e⟩ := determinant B hf t
  refine ⟨C,d * exp (-(t * B.mean f)),mul_nonneg p (exp_pos _).le,?_⟩
  intro x
  rw [tilt,centered,mul_sub,sub_eq_add_neg,Real.exp_add,← mul_assoc,baseDensity,e]
  unfold baseDensity
  ring

theorem tilt_curvature (hf : Continuous f) {L : ℝ}
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) (t : ℝ) :
    (∫ x, B.centered f x ^ 2 * B.tilt f t x ∂pm μ (n+1)) *
      (∫ x, B.tilt f t x ∂pm μ (n+1)) -
      (∫ x, B.centered f x * B.tilt f t x ∂pm μ (n+1)) ^ 2 ≤
    L^2 * D^2 * (∫ x, B.tilt f t x ∂pm μ (n+1)) ^ 2 := by
  obtain ⟨C,d,p,e⟩ := B.tilt_model hf t
  let a := C.mean f - B.mean f
  have central : (∫ x, (B.centered f x - a)^2 * B.tilt f t x ∂pm μ (n+1)) ≤
      (∫ x, B.tilt f t x ∂pm μ (n+1)) * (L^2 * D^2) := by
    have eq (x : Point n) : (B.centered f x - a)^2 * B.tilt f t x =
        d * ((C.centered f x)^2 * (alt C.table x)^2) := by
      rw [e,baseDensity]
      unfold centered a
      ring
    simp_rw [eq,e]
    rw [integral_const_mul,integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.ensemble_variance hf hl) p
  have expr (x : Point n) : (B.centered f x - a)^2 * B.tilt f t x =
      B.centered f x ^ 2 * B.tilt f t x - (2*a)*(B.centered f x * B.tilt f t x) +
        a^2 * B.tilt f t x := by ring
  have h := B.centered_cont hf
  have c := B.tilt_cont hf t
  have i := box_integrable B ((h.pow 2).mul c)
  have j := (box_integrable B (h.mul c)).const_mul (2*a)
  have k := (box_integrable B c).const_mul (a^2)
  simp_rw [expr] at central
  rw [integral_add (i.sub' j) k,integral_sub i j,integral_const_mul,integral_const_mul] at central
  linarith only [mul_le_mul_of_nonneg_right central (B.tilt_pos hf t).le,
    sq_nonneg ((∫ x, B.centered f x * B.tilt f t x ∂pm μ (n+1)) -
      a * (∫ x, B.tilt f t x ∂pm μ (n+1)))]

/-- Uniform centered exponential-moment bound for the compact determinant
ensemble, with arbitrary rank n+1 and any finite compactly supported weight admitting
the orthonormal degree filtration. -/
theorem subgaussian (hf : Continuous f) {L : ℝ}
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) (t : ℝ) :
    (∫ x, (alt B.table x)^2 * exp (t * B.centered f x) ∂pm μ (n+1)) ≤
      normFactor (n+1) * exp (L^2 * D^2 * t^2 / 2) := by
  let Z (s : ℝ) := ∫ x, B.tilt f s x ∂pm μ (n+1)
  let Y (s : ℝ) := ∫ x, B.centered f x * B.tilt f s x ∂pm μ (n+1)
  let W (s : ℝ) := ∫ x, B.centered f x ^ 2 * B.tilt f s x ∂pm μ (n+1)
  have y : Y 0 = 0 := by
    simpa only [Y,tilt,baseDensity,zero_mul,exp_zero,mul_one] using B.mean_zero hf
  have z : Z 0 = normFactor (n+1) := by
    simpa only [Z,tilt,baseDensity,zero_mul,exp_zero,mul_one] using B.normalization
  have h := B.centered_cont hf
  have dz (s) : HasDerivAt Z (Y s) s := by
    simpa only [Z,Y,tilt,mul_assoc,mul_comm,mul_left_comm] using moving_integral B h B.base_cont s
  have dy (s) : HasDerivAt Y (W s) s := by
    simpa only [W,Y,tilt,sq,mul_assoc,mul_comm,mul_left_comm] using moving_integral B h (h.mul B.base_cont) s
  have cw : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro s
    simpa only [W,tilt,mul_assoc] using
      (moving_integral B h ((h.pow 2).mul B.base_cont) s).continuousAt
  rw [← z]
  exact quadratic (Z:=Z) (Y:=Y) (W:=W) (B.tilt_pos hf) y dz dy cw (B.tilt_curvature hf hl) t

end OPAC038.Compact.Frame
