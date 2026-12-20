import AllScaleChain
import AllMax

/-! The comparison in Proposition 2, on the exact integer rows of Section 2.
The common mass can absorb the positive block factorial. All quantifiers
over the error rate and exceptional sets precede the column quantifier. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter


def CentralComparison (n : ℕ) (row : List ℕ) (f : ℕ → ℕ) (ε : ℝ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ |(A n row f:ℝ) - μ| ≤ |ε| * μ ∧
    |(B n row f:ℝ) - (rank row:ℝ)^2 * (A n row f:ℝ)| ≤ |ε| * √(n:ℝ) * μ

def UniformComparison (e : ℕ → List ℕ) : Prop :=
  ∃ (bad : ℕ → P → Bool) (ε : ℕ → ℝ),
    Tendsto (badShare bad) atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ f, Profile n f → bad n f = false →
      1 ≤ f 1 ∧ CentralComparison n (e n) f (ε n)

def SectionTwo (γ : ℝ) (e : ℕ → List ℕ) : Prop :=
  ∀ᶠ n in atTop, AllScale.Constructed γ n (e n) ∧ Valid n (e n) ∧ (e n).getLast? = some 1

def PropositionTwo : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ e, SectionTwo γ e ∧ UniformComparison e

variable {γ : ℝ} {e : ℕ → List ℕ}

theorem CentralComparison.ratios {n : ℕ} {row : List ℕ} {f : P} {ε : ℝ}
    (h : CentralComparison n row f ε) (he : |ε| ≤ 1/2) :
    Ratios (A n row f) (B n row f) ((rank row:ℝ)^2) (|ε| * √(n:ℝ)) := by
  obtain ⟨μ,hμ,u,v⟩ := h
  refine ⟨1,μ,one_pos,hμ,?_,by simpa only [one_mul] using v⟩
  linarith only [(abs_le.mp u).1,mul_le_mul_of_nonneg_right he hμ.le]

theorem CentralComparison.of_ratios {n : ℕ} {row : List ℕ} {f : P} {ε : ℝ}
    (he : 0 < ε)
    (h : Ratios (A n row f) (B n row f) ((rank row:ℝ)^2) (ε/2 * √(n:ℝ))) :
    CentralComparison n row f ε := by
  obtain ⟨pos,b⟩ := h.cancel (by positivity)
  refine ⟨(A n row f:ℝ),pos,by rw [sub_self,abs_zero]; positivity,?_⟩
  rw [abs_of_pos he]
  exact b.trans_eq (by ring)

theorem SectionTwo.length_limit (spec : SectionTwo γ e) (hg : 0 < γ) (hi : γ < 1) :
    Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4))
      atTop (𝓝 (√(γ / alpha))) := by
  have z : Tendsto (fun n => (rank (e n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ/alpha)) :=
    AllScale.rank_asymptotic hg hi (spec.mono fun _ h => h.1)
  have g : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop :=
    by
      apply tendsto_atTop.2
      intro b
      filter_upwards [grow_sqrt.eventually (eventually_ge_atTop (b^2))] with n hn
      exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hn)
  have b : Tendsto (fun n : ℕ => (1:ℝ) / √(√(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop g
  rw [← add_zero (√(γ/alpha))]
  apply (z.sqrt.add b).congr'
  filter_upwards [spec] with n hn
  have one : 1 ≤ (e n).length := by
    have a := hn.2.2
    cases v : e n with
    | nil => simp [v] at a
    | cons => simp
  have w : (n:ℝ)^((1:ℝ)/4) = √(√(n:ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : (0:ℝ) ≤ n)]
    norm_num
  have u : (rank (e n):ℝ)+1 = (e n).length := by
    exact_mod_cast Nat.sub_add_cancel one
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),← add_div,u,w]

theorem UniformComparison.asymptotic (h : UniformComparison e) (spec : SectionTwo γ e)
    (hg : 0 < γ) (hi : γ < 1) : Asymptotic e (γ/alpha) := by
  obtain ⟨bad,ε,hb,he,H⟩ := h
  refine ⟨spec.mono fun _ h => h.2.1,spec.mono fun _ h => h.2.2,
    AllScale.rank_asymptotic hg hi (spec.mono fun _ h => h.1),bad,ε,hb,he,?_⟩
  filter_upwards [H,he.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))] with n hn u
  intro f hf good
  obtain ⟨a,b⟩ := hn f hf good
  exact ⟨a,b.ratios u.le⟩

theorem boundary_limits (spec : SectionTwo γ e) (h : UniformComparison e)
    (hg : 0 < γ) (hi : γ < 1) :
    Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4)) atTop (𝓝 (√(γ / alpha))) ∧
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 (1-exp (-γ))) ∧
    Tendsto (fun n => nonzeroShare n (e n)) atTop (𝓝 (1-exp (-γ))) := by
  have v := (h.asymptotic spec hg hi).limits cumulative_law (div_pos hg alpha_pos)
  rw [predicted,mul_div_cancel₀ _ alpha_pos.ne'] at v
  exact ⟨spec.length_limit hg hi,v.2,v.1,nonzero_limit v.1 v.2⟩

theorem maxima_of_proposition_two (h : PropositionTwo) :
    1-exp (-1) ≤ liminf rawMax atTop ∧ 1-exp (-1) ≤ liminf nonzeroMax atTop := by
  apply both_liminf
  intro g hp hi
  obtain ⟨row,spec,u⟩ := h g hp hi
  exact ⟨row,spec.mono (fun _ x => x.2.1),(boundary_limits spec u hp hi).2.2.1⟩

#print axioms SectionTwo.length_limit
#print axioms boundary_limits
#print axioms maxima_of_proposition_two
end OPAC038.Limit
