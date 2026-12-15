import AllStrongPrefix
import AllShortPrefix
import AllFlexAngle
import AllDominate
import AllProfilePaid

/-! A single negligible set of columns at each exact degree, independent
of the requested comparison error and the choice of scale function. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

open Limit WindowLaw

theorem union_rare (a b : ℕ → P → Bool)
    (ha : Tendsto (badShare a) atTop (𝓝 0)) (hb : Tendsto (badShare b) atTop (𝓝 0)) :
    Tendsto (badShare (fun n f => a n f || b n f)) atTop (𝓝 0) := by
  have h := ha.add hb
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards with n
    unfold badShare pct
    positivity
  filter_upwards with n
  have t := Typical.union (columns n) (fun f => a n f || b n f) (a n) (b n)
    (by intro f _ g u; simpa [u] using g)
  change _ ≤ badShare a n + badShare b n
  unfold badShare pct
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast t) (Nat.cast_nonneg _)

def excluded (n : ℕ) (f : P) := rejected n f || exceptions amplified n f || spikeBad n f

theorem excluded_rare : Tendsto (badShare excluded) atTop (𝓝 0) :=
  union_rare _ _ (union_rare _ _ null_fraction (rare amplified amplified_legal)) spike_rare

theorem estimates :
    ∀ᶠ n in atTop, ∀ (σ : ScaleData) (d : ℕ), σ.scale d = lengthScale n →
      ∀ f, Profile n f → excluded n f = false → Flex.Estimates σ d f := by
  have g : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [flex_budget,flex_angular,long_prefix,eventually_gt_atTop (0:ℕ),
    g.eventually (eventually_ge_atTop (10^6))] with n budget angle long hn big
  intro σ d eq f hf ok
  simp only [excluded,Bool.or_eq_false_iff] at ok
  obtain ⟨⟨reg,pass⟩,sp⟩ := ok
  have room := (budget σ d eq).1
  obtain ⟨co,sh⟩ := spike_ok f hf sp
  have cap (k : ℕ) : (k:ℝ)*f k ≤ (σ.scale d:ℝ)*(1+factor d) := by
    rw [eq]
    refine (co k).trans ?_
    rw [show 3*(lengthScale n:ℝ)*log (n:ℝ) = lengthScale n*(3*log (n:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [room]) (by positivity)
  have bound (j : ℕ) : |(weight j f : ℝ) - σ.scale d*partialMean (σ.scale d) j| ≤
      (σ.scale d:ℝ)*√(j:ℝ)*factor d := by
    rw [eq]
    rcases le_total n j with h|h
    · exact (excess_prefix h hn f hf).trans
        (mul_le_mul_of_nonneg_left (by unfold factor; simp) (by positivity))
    refine le_trans (b:=(lengthScale n:ℝ)*√(j:ℝ)*(3*log (n:ℝ))) ?_
      (mul_le_mul_of_nonneg_left room (by positivity))
    rcases le_total j (4*10^10) with hj|hj
    · exact short_prefix hj big sh hn
    exact long f pass j hj h
  refine ⟨cap,?_,?_,fun j _ _ => bound j,angle σ d eq f reg⟩
  · intro k h
    by_contra hk
    have h1 : (1:ℝ) ≤ f k := by exact_mod_cast (show 1 ≤ f k by omega)
    exact (not_le_of_gt h) ((le_mul_of_one_le_right (Nat.cast_nonneg _) h1).trans (cap k))
  intro j _ _
  exact (abs_sub_le _ _ _).trans (add_le_add (bound j) (mean_rect (σ.pos d)))

theorem admissible :
    ∀ᶠ n in atTop, ∀ (σ : ScaleData) (d M : ℕ), σ.scale d = lengthScale n →
      Flex.Sampling σ d n M → ∀ f, Profile n f → excluded n f = false →
      Flex.Admissible σ d M f := by
  filter_upwards [estimates,rounded_paid] with n est cost
  intro σ d M eq h f hf ok
  have reg : rejected n f = false := by
    simp only [excluded,Bool.or_eq_false_iff] at ok
    exact ok.1.1
  obtain ⟨p,q⟩ := cost M ⟨h.lowerSquare,h.upperSquare⟩ f hf reg
  exact ⟨(clean f reg).1, est σ d eq f hf ok,p,q⟩

#print axioms excluded_rare
#print axioms admissible
end OPAC038.Tilt.ExactDegree
