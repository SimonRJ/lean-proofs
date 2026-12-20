import AllMaxRows
import QuantRateCount

/-! The unbounded margin gives a lower bound on both upper limits.
A family of all-degree row limits for fixed parameters below one suffices for
the stronger lower limits, with no uniformity in the parameter. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons WindowLaw Character Reduction SignCharacter


theorem nonzero_limit {e : ℕ → List ℕ} {L : ℝ}
    (neg : Tendsto (fun n => (negatives n (e n):ℝ)/Nat.card (Classes n)) atTop (𝓝 L))
    (zero : Tendsto (fun n => (vanishing n (e n):ℝ)/Nat.card (Classes n)) atTop (𝓝 0)) :
    Tendsto (fun n => nonzeroShare n (e n)) atTop (𝓝 L) := by
  have h := neg.div (zero.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
  rw [sub_zero,div_one] at h
  apply h.congr'
  filter_upwards with n
  have b : vanishing n (e n) ≤ Nat.card (Classes n) :=
    (Nat.le_add_left _ _).trans (counts_le _ _)
  have pos : 0 < (Nat.card (Classes n):ℝ) := by rw [total_eq]; exact positive_p n
  change (negatives n (e n):ℝ)/Nat.card (Classes n) /
    (1 - (vanishing n (e n):ℝ) / Nat.card (Classes n)) = _
  rw [← div_self pos.ne',← sub_div,div_div_div_cancel_right₀ pos.ne',nonzeroShare,Nat.cast_sub b]

theorem rawMax_below : IsBoundedUnder (· ≤ ·) atTop rawMax :=
  isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun n => (rawMax_le_nonzeroMax n).trans (nonzeroMax_le_one n))

theorem nonzeroMax_below : IsBoundedUnder (· ≤ ·) atTop nonzeroMax :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall nonzeroMax_le_one)

theorem rawMax_above : IsBoundedUnder (· ≥ ·) atTop rawMax :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall rawMax_nonneg)

theorem le_raw_liminf {e : ℕ → List ℕ} {x : ℝ} (v : ∀ᶠ n in atTop, Valid n (e n))
    (h : Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 x)) :
    x ≤ liminf rawMax atTop := by
  rw [← h.liminf_eq]
  exact liminf_le_liminf (v.mono fun _ hn => raw_le_max hn)
    (isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun _ => by positivity))
    rawMax_below.isCoboundedUnder_ge

theorem raw_liminf_le_nonzero_liminf : liminf rawMax atTop ≤ liminf nonzeroMax atTop :=
  liminf_le_liminf (Eventually.of_forall rawMax_le_nonzeroMax)
    rawMax_above nonzeroMax_below.isCoboundedUnder_ge

theorem both_liminf
    (family : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ e : ℕ → List ℕ,
      (∀ᶠ n in atTop, Valid n (e n)) ∧
      Tendsto (fun n => (negatives n (e n):ℝ) / Nat.card (Classes n)) atTop (𝓝 (1 - Real.exp (-γ)))) :
    1 - Real.exp (-1) ≤ liminf rawMax atTop ∧ 1 - Real.exp (-1) ≤ liminf nonzeroMax atTop := by
  have t : Tendsto (fun γ : ℝ => 1 - Real.exp (-γ)) (𝓝[<] 1) (𝓝 (1 - Real.exp (-1))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (show Continuous (fun γ : ℝ => 1 - Real.exp (-γ)) by fun_prop).continuousAt
  have b : 1 - Real.exp (-1) ≤ liminf rawMax atTop := by
    apply le_of_tendsto t
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with γ hγ
    obtain ⟨e,v,h⟩ := family γ hγ.1 hγ.2
    exact le_raw_liminf v h
  exact ⟨b,b.trans raw_liminf_le_nonzero_liminf⟩

open Torus.Iterated.Fitted Torus.Iterated.Fitted.Outside

theorem raw_frequently : ∃ᶠ n in atTop, 534/1000 ≤ rawMax n := by
  rw [frequently_atTop]
  intro b
  obtain ⟨C,hc,choose⟩ := reduce_padded padded_estimates
  obtain ⟨q,hq⟩ := eventually_small (Spin.chargeConstant C) (Spin.charge_pos hc)
  obtain ⟨a,n,u,F⟩ := choose b q
  have w := eligible_negative (a:=a) (coverage (hq a u) F)
  refine ⟨a.n,n,le_trans ?_ (raw_le_max a.fit.valid)⟩
  rw [rawShare,negative_eq,total_eq]
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 1000) (positive_p _)).mpr
  rw [mul_comm _ (1000:ℝ)]
  exact_mod_cast w

theorem both_limsup : 534/1000 ≤ limsup rawMax atTop ∧
    534/1000 ≤ limsup nonzeroMax atTop := by
  have h := le_limsup_of_frequently_le raw_frequently rawMax_below
  exact ⟨h,h.trans (limsup_le_limsup (Eventually.of_forall rawMax_le_nonzeroMax)
    rawMax_above.isCoboundedUnder_le nonzeroMax_below)⟩

#print axioms nonzero_limit
#print axioms both_liminf
#print axioms raw_frequently
#print axioms both_limsup
end OPAC038.Limit
