import LimitClasses

/-! Limit from a common positive scale and a shrinking error budget.
    These hypotheses quantify over every large degree and allow the
    scale to depend on the column. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction SignCharacter

/-- The positive factor m can absorb the equal-block factorials. -/
def Ratios (a b q t : ℝ) : Prop :=
  ∃ m X : ℝ, 0 < m ∧ 0 < X ∧ X ≤ 2*(m*a) ∧ |m*b - q*(m*a)| ≤ t*X

theorem Ratios.cancel {a b q t : ℝ} (h : Ratios a b q t) (ht : 0 ≤ t) :
    0 < a ∧ |b-q*a| ≤ 2*t*a := by
  obtain ⟨m,X,hm,hX,lo,hi⟩ := h
  have p : 0 < m*a := by linarith only [lo,hX]
  refine ⟨pos_of_mul_pos_right p hm.le,?_⟩
  apply le_of_mul_le_mul_left _ hm
  calc
    m * |b-q*a| = |m*b-q*(m*a)| := by rw [show m*b-q*(m*a) = m*(b-q*a) by ring,abs_mul,abs_of_pos hm]
    _ ≤ t * (2 * (m*a)) := hi.trans (mul_le_mul_of_nonneg_left lo ht)
    _ = m * (2*t*a) := by ring

structure Asymptotic (e : ℕ → List ℕ) (x : ℝ) : Prop where
  valid : ∀ᶠ n in atTop, Valid n (e n)
  last : ∀ᶠ n in atTop, (e n).getLast? = some 1
  rk : Tendsto (fun n => square e n / √(n:ℝ)) atTop (𝓝 x)
  comparison : ∃ (bad : ℕ → P → Bool) (ε : ℕ → ℝ),
    Tendsto (badShare bad) atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ f, Profile n f → bad n f = false →
      1 ≤ f 1 ∧ Ratios (A n (e n) f) (B n (e n) f) (square e n) (|ε n| * √n)

theorem Asymptotic.estimate {e : ℕ → List ℕ} {x : ℝ} (h : Asymptotic e x) :
    ∃ bad δ, Estimate e bad δ x := by
  obtain ⟨bad,ε,hb,hε,g⟩ := h.comparison
  refine ⟨bad,fun n => 2*(|ε n| * √n),h.valid,h.last,h.rk,hb,?_,?_⟩
  · have l := hε.abs.const_mul 2
    rw [abs_zero,mul_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pn : 0 < √(n:ℝ) := by positivity
    change 2*|ε n| = 2*(|ε n| * √(n:ℝ))/√(n:ℝ)
    rw [eq_div_iff pn.ne',mul_assoc]
  · filter_upwards [g] with n gn
    intro f hf clean
    obtain ⟨one,p⟩ := gn f hf clean
    obtain ⟨pos,b⟩ := p.cancel (by positivity)
    exact ⟨one,by exact_mod_cast pos,b⟩

theorem Asymptotic.limits (hcum : CumLaw) {e : ℕ → List ℕ} {x : ℝ} (hx : 0 < x)
    (h : Asymptotic e x) :
    Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 (predicted x)) ∧
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) := by
  obtain ⟨_,_,t⟩ := h.estimate
  exact class_limits hcum hx t

theorem Asymptotic.win (hcum : CumLaw) {e : ℕ → List ℕ} (h : Asymptotic e (16/25)) :
    ∀ᶠ n in atTop, Valid n (e n) ∧ oddClasses n < negatives n (e n) := by
  obtain ⟨_,_,t⟩ := h.estimate
  exact all_large hcum t

theorem Asymptotic.disproof (hcum : CumLaw) {e : ℕ → List ℕ} (h : Asymptotic e (16/25)) :
    ¬EventualMaximum := by
  obtain ⟨_,_,t⟩ := h.estimate
  exact consequence hcum t

/-- The lower-limit formulation, avoiding interchanging the limits in x
    and degree. The same row serves all classes of a given degree. -/
theorem supremum (hcum : CumLaw)
    (family : ∀ x : ℝ, 0 < x → alpha*x < 1 → ∃ e, Asymptotic e x)
    {y : ℝ} (hy : y < 1-exp (-1)) :
    ∃ e : ℕ → List ℕ, ∀ᶠ n in atTop, Valid n (e n) ∧
      y < (negatives n (e n):ℝ) / Nat.card (Classes n) := by
  have t : Tendsto (fun γ : ℝ => 1-exp (-γ)) (𝓝[<] 1) (𝓝 (1-exp (-1))) :=
    (tendsto_const_nhds.sub (tendsto_id.neg.rexp)).mono_left nhdsWithin_le_nhds
  have a : ∀ᶠ γ : ℝ in 𝓝[<] 1, y < 1-exp (-γ) := t.eventually (lt_mem_nhds hy)
  have b : ∀ᶠ γ : ℝ in 𝓝[<] 1, 0 < γ :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have c : ∀ᶠ γ : ℝ in 𝓝[<] 1, γ < 1 := self_mem_nhdsWithin
  obtain ⟨γ,p,q,r⟩ := (a.and (b.and c)).exists
  have αp : 0 < alpha := by unfold alpha; positivity
  have eq : alpha * (γ/alpha) = γ := mul_div_cancel₀ γ αp.ne'
  obtain ⟨e,h⟩ := family (γ/alpha) (div_pos q αp) (eq.trans_lt r)
  have w : y < predicted (γ/alpha) := by rw [predicted,eq]; exact p
  exact ⟨e,h.valid.and ((h.limits hcum (div_pos q αp)).1.eventually (lt_mem_nhds w))⟩

#print axioms Ratios.cancel
#print axioms Asymptotic.estimate
#print axioms Asymptotic.limits
#print axioms Asymptotic.win
#print axioms Asymptotic.disproof
#print axioms supremum
end OPAC038.Limit
