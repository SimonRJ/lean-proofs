import LimitWindow
import LimitNumerics

/-! Each class is counted once. The identity with the sign character uses
    actual permutations. For other rows the values remain the project's
    Frobenius coefficient formula. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction SignCharacter

def classValue (n : ℕ) (e : List ℕ) (C : Classes n) :=
  value n e (profile (representative C))

def negatives (n : ℕ) (e : List ℕ) :=
  Nat.card {C : Classes n // classValue n e C < 0}
def vanishing (n : ℕ) (e : List ℕ) :=
  Nat.card {C : Classes n // classValue n e C = 0}
def oddClasses (n : ℕ) :=
  Nat.card {C : Classes n // (Equiv.Perm.sign (representative C) : ℤ) < 0}

theorem total_eq (n : ℕ) : Nat.card (Classes n) = p n := by
  let e : Classes n ≃ {C : Classes n // true = true} :=
    ⟨fun c => ⟨c,rfl⟩, Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e]
  simpa [p] using (count_classes n (fun _ => true))

theorem negative_eq (n : ℕ) (e : List ℕ) : negatives n e = negCount n e := by
  have q := count_classes n (negative n e)
  simp only [negative,decide_eq_true_eq] at q
  exact q

theorem vanish_eq (n : ℕ) (e : List ℕ) : vanishing n e = zeros n e := by
  have q := count_classes n (vanishes n e)
  simp only [vanishes,decide_eq_true_eq] at q
  exact q

theorem odd_eq (n : ℕ) : oddClasses n = signCount n := signCount_eq n

private theorem few_singletons (n : ℕ) (xs : List P)
    (sound : ∀ f ∈ xs, Profile n f) :
    (xs.filter (SignRow.distinctOdd n)).length + (xs.filter (atLeast 2)).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons f xs ih =>
    have t := ih (fun g h => sound g (List.mem_cons_of_mem _ h))
    have hf := sound f List.mem_cons_self
    have bad (a : SignRow.distinctOdd n f = true) (b : atLeast 2 f = true) : False := by
      have m := ((SignRow.distinctOdd_iff hf).mp a 1 (by decide)).1
      have h : 2 ≤ f 1 := of_decide_eq_true b
      omega
    simp only [List.filter_cons,List.length_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | exact (bad (by assumption) (by assumption)).elim

/-- No analytic partition asymptotic is needed for the sign-row limit. -/
theorem sign_window (n : ℕ) (hn : 2 ≤ n) :
    p (n-2) ≤ 2 * signCount n ∧ 2 * signCount n ≤ p n := by
  have t := few_singletons n (columns n) (fun f => (mem_columns n f).mp)
  rw [atLeast_count n 2 (by omega) hn] at t
  change _ + _ ≤ p n at t
  have h := SignRow.sign_count_columns n
  unfold signCount
  omega

theorem half_error (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n in atTop, |pct n (signCount n) - 1/2| ≤ 1/(k:ℝ) := by
  obtain ⟨b,h⟩ := NoOnes.eventual k hk
  filter_upwards [eventually_ge_atTop (b+3)] with n hn
  have u := h n (by omega)
  have v := h (n-1) (by omega)
  rw [Nat.sub_sub,show (1:ℕ)+1=2 by decide] at v
  obtain ⟨a,c⟩ := sign_window n (by omega)
  have m : p (n-1) ≤ p n := Moment.p_mono (by omega)
  have q := Nat.mul_le_mul_left k a
  have w : k*p n ≤ k*(2*signCount n)+2*p n := by omega
  have p0 : 0 < (p n:ℝ) := by
    have h0 := SignRow.sign_lt_half n (by omega)
    exact_mod_cast (show 0 < p n by omega)
  have kr : 0 < (k:ℝ) := by exact_mod_cast hk
  have wr : (k:ℝ)*p n ≤ k*(2*(signCount n:ℝ))+2*(p n:ℝ) := by exact_mod_cast w
  have cr : 2*(signCount n:ℝ) ≤ p n := by exact_mod_cast c
  unfold pct
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_div_iff₀ p0 (by norm_num : (0:ℝ)<2)).mpr (by linarith only [cr])))]
  field_simp
  rw [div_le_div_iff₀ (by positivity) kr]
  linarith only [wr]

theorem sign_limit :
    Tendsto (fun n => (oddClasses n:ℝ) / Nat.card (Classes n)) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [half_error (k+1) (by omega)] with n hn
  rw [Real.dist_eq,odd_eq,total_eq]
  exact hn.trans_lt (by simpa using hk)

theorem class_limits (hcum : CumLaw)
    {e : ℕ → List ℕ} {bad : ℕ → P → Bool} {δ : ℕ → ℝ} {x : ℝ}
    (hx : 0 < x) (h : Estimate e bad δ x) :
    Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 (predicted x)) ∧
    Tendsto (fun n => (vanishing n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 0) := by
  simp only [negative_eq,vanish_eq,total_eq]
  exact estimated_limit hcum hx h

theorem six_decimal : (55.99345843:ℝ) < 100 * predicted (16/25) ∧
    100 * predicted (16/25) < (55.99345845:ℝ) := Enclosure.percentage

theorem margin : (1:ℝ)/2 < predicted (16/25) := by linarith only [six_decimal.1]

theorem all_large (hcum : CumLaw) {e : ℕ → List ℕ} {bad : ℕ → P → Bool} {δ : ℕ → ℝ}
    (h : Estimate e bad δ (16/25)) :
    ∀ᶠ n in atTop, Valid n (e n) ∧ oddClasses n < negatives n (e n) := by
  have v := sign_limit.eventually_lt (class_limits hcum (by norm_num) h).1 margin
  filter_upwards [h.valid,v] with n hv hn
  refine ⟨hv,?_⟩
  by_contra neg
  exact not_le.mpr hn (div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_gt neg)) (by positivity))

theorem consequence (hcum : CumLaw) {e : ℕ → List ℕ} {bad : ℕ → P → Bool} {δ : ℕ → ℝ}
    (h : Estimate e bad δ (16/25)) : ¬EventualMaximum := by
  rintro ⟨k,hk⟩
  obtain ⟨n,⟨hv,hn⟩,ge⟩ := ((all_large hcum h).and (eventually_ge_atTop k)).exists
  rw [odd_eq,negative_eq] at hn
  exact Nat.not_lt_of_le (hk n ge _ hv) hn

#print axioms total_eq
#print axioms negative_eq
#print axioms vanish_eq
#print axioms sign_window
#print axioms half_error
#print axioms sign_limit
#print axioms class_limits
#print axioms six_decimal
#print axioms all_large
#print axioms consequence
end OPAC038.Limit
