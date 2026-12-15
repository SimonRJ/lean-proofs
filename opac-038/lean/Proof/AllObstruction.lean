import AllObstructionWindow

/-! An upper cutoff alone forces a positive exceptional proportion.
No hypothesis about the probability of each of the other tests is used. -/
noncomputable section
open Filter Topology Real
namespace OPAC038.Obstruction
open Limit Singletons Reduction Tilt Tilt.Sweep

variable {M : ℕ → ℕ} {bad : ℕ → (ℕ → ℕ) → Bool}

theorem first_present : Tendsto (fun n : ℕ => pct n (p (n-1))) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((1:ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have z := partition_ratio (j:=fun _ => 1) h
  rw [mul_zero,neg_zero,exp_zero] at z
  exact z

theorem forced_mass {n m : ℕ} (hn : 0 < n) (bad : (ℕ → ℕ) → Bool)
    (h : ∀ f, Profile n f → bad f = false → f 1 ≤ cut m) :
    pct n (p (n-1)) - pct n ((columns n).filter (window (cut m))).length ≤
      pct n ((columns n).filter bad).length := by
  have e := Typical.union (columns n) (atLeast 1) bad (window (cut m)) (by
    intro f hf hp hb
    exact decide_eq_true ⟨of_decide_eq_true hp,h f ((mem_columns n f).mp hf) hb⟩)
  rw [atLeast_count n 1 hn hn] at e
  unfold pct
  rw [sub_le_iff_le_add,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)

theorem lower_exceptional (hM : ∀ᶠ n in atTop, Nearest n (M n))
    (cover : ∀ᶠ n in atTop, ∀ f, Profile n f → bad n f = false → f 1 ≤ cut (M n)) :
    ∀ c : ℝ, c < exp (-(alpha*(3/5))) → ∀ᶠ n in atTop, c < badShare bad n := by
  intro c hc
  have e := first_present.sub (window_share hM)
  rw [sub_sub_cancel] at e
  filter_upwards [cover,eventually_gt_atTop (0:ℕ),e.eventually (lt_mem_nhds hc)] with n h hn z
  exact lt_of_lt_of_le z (forced_mass hn (bad n) h)

theorem upper_cut_obstruction (hM : ∀ᶠ n in atTop, Nearest n (M n))
    (cover : ∀ᶠ n in atTop, ∀ f, Profile n f → bad n f = false → f 1 ≤ cut (M n)) :
    ¬ Tendsto (badShare bad) atTop (𝓝 0) := by
  intro z
  have hp := Real.exp_pos (-(alpha*(3/5)))
  obtain ⟨n,hn,hm⟩ := ((lower_exceptional hM cover _ (half_lt_self hp)).and
    (z.eventually (gt_mem_nhds (half_pos hp)))).exists
  exact not_lt_of_ge hn.le hm

theorem regular_obstruction (hM : ∀ᶠ n in atTop, Nearest n (M n))
    (cover : ∀ᶠ n in atTop, ∀ f, Profile n f → bad n f = false →
      ∃ d, Sweep.Regular d (M n) f) :
    ¬ Tendsto (badShare bad) atTop (𝓝 0) := by
  apply upper_cut_obstruction hM
  filter_upwards [cover] with n h
  intro f hf ok
  obtain ⟨_,r⟩ := h f hf ok
  exact r.singleton.2

#print axioms forced_mass
#print axioms lower_exceptional
#print axioms upper_cut_obstruction
#print axioms regular_obstruction
end OPAC038.Obstruction
