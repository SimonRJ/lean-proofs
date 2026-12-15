import QuantSevereData
import WeightedChords

/-! First-failure cancellation at the fitted widths. Each severe
label is read from the actual chord of its own later block. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.Severe
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Later

variable {a : Sample} {D K R : ℝ}

/-- The physical block occupies a half-open interval of global labels. -/
def block (a : Sample) (l : ℕ) :=
  Ico (prior (N a) (n a) l) (prior (N a) (n a) (l+1))

theorem block_card (a : Sample) (l : ℕ) : (block a l).card = n a l := by
  rw [block,Nat.card_Ico,prior,prior,sum_range_succ]
  omega

def severe (a : Sample) (z : ℕ → ℂ) (P : ℂ) : Labels :=
  fun l => (block a l).filter fun i => d a l ≤ ‖z i - P‖

def far (a : Sample) (z : ℕ → ℂ) (P : ℂ) :=
  (range (N a)).filter fun i => (a.M:ℝ)^(-(9:ℝ)/10) < ‖z i - P‖

theorem far_le (a : Sample) (z : ℕ → ℂ) (P : ℂ) : (far a z P).card ≤ N a :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range _)

theorem canonical (hD : 1 ≤ D) (hK : 0 ≤ K) (q : Fit a D K)
    (z : ℕ → ℂ) (P : ℂ) (b : Labels)
    (localLabel : ∀ l < a.tail.length, b l ⊆ block a l)
    (out : ∀ l < a.tail.length, ∀ i ∈ b l,
       2*(D*(d a l*σ a l)) ≤ ‖z i - P‖)
    (inside : ∀ l < a.tail.length, ∀ i ∈ block a l, i ∉ b l →
       ‖z i - P‖ < d a l) :
    D^2/4 * budget (n a) b a.tail.length +
      (K*step a.M*√(a.M:ℝ))*(((far a z P).card:ℝ)+count (severe a z P) a.tail.length) ≤
      Later.total (N a) (n a) (angular (N a) (n a) a.M (d a) z) b a.tail.length +
        ((a.M:ℝ)/8)/(N a)*(far a z P).card := by
  have hN : 0 < N a := by
    have t := (Saddle.first_room a.h a.S.toSampling).1
    change 0 < Saddle.startBlock a.M
    omega
  have sp := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have ap := zero_lt_one.trans_le Saddle.alpha_bounds.1
  have hsub : ∀ l < a.tail.length, severe a z P l ⊆ b l := by
    intro l hl i hi
    have h := mem_filter.mp hi
    exact by_contra fun t => (not_lt_of_ge h.2) (inside l hl i h.1 t)
  refine Later.canonical (far:=far a z P) (s:=severe a z P) z P
    (d a) (σ a) (J a) hN (Nat.cast_nonneg a.M)
    (by positivity : 0 ≤ (a.M:ℝ)/Saddle.alpha)
    (div_le_self (Nat.cast_nonneg _) Saddle.alpha_bounds.1)
    (by positivity : 0 ≤ 2*step a.M) (zero_le_one.trans hD)
    (by positivity : 0 ≤ K*step a.M*√(a.M:ℝ))
    q.gap q.small q.error (sizes a) (params a) (far_le _ _ _)
    (fun l hl => (card_le_card (localLabel l hl)).trans_eq (block_card a l))
    hsub ?_ q.separation ?_ out ?_
  · intro l hl j hj no
    refine le_trans ?_ (q.cutoff l hl)
    exact le_of_not_gt fun bad => no (mem_filter.mpr ⟨mem_range.mpr hj,bad⟩)
  · intro l _ i hi hu he
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hu⟩,he⟩
  · intro l _ i hi
    exact (mem_filter.mp hi).2

theorem fitted_severe (hR : 10^6 ≤ R) (hK : 0 ≤ K) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ (z : ℕ → ℂ) (P : ℂ) (b : Labels),
    (∀ l < a.tail.length, b l ⊆ block a l) →
    (∀ l < a.tail.length, ∀ i ∈ b l, 2*(R/100*(d a l*σ a l)) ≤ ‖z i - P‖) →
    (∀ l < a.tail.length, ∀ i ∈ block a l, i ∉ b l → ‖z i - P‖ < d a l) →
    (R/100)^2/4 * budget (n a) b a.tail.length +
      (K*step a.M*√(a.M:ℝ))*(((far a z P).card:ℝ)+count (severe a z P) a.tail.length) ≤
      Later.total (N a) (n a) (angular (N a) (n a) a.M (d a) z) b a.tail.length +
        ((a.M:ℝ)/8)/(N a)*(far a z P).card := by
  have hd : 1 ≤ R/100 := by linarith only [hR]
  obtain ⟨m,h⟩ := fit_uniform hd hK
  exact ⟨m,fun a hm => canonical hd hK (h a hm)⟩

#print axioms fit_uniform
#print axioms params
#print axioms fitted_severe
end OPAC038.Torus.Iterated.Fitted.Outside.Severe

