import QuantPairBase
import QuantLaterIdeal

/- The normalized errors due to rounding and profile moments on the later disks
are uniformly bounded by a constant times the step. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw Coupled FittedReference

theorem rate_invT (a : Sample) : 1 / Saddle.T a.M ≤ step a.M := by
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have sp := (step_small (Saddle.initial a.h) a.S.toSampling).1
  rw [div_le_iff₀ tp]
  refine le_trans hw.ge (mul_le_mul_of_nonneg_left ?_ sp.le)
  rw [← he]
  exact le_self_pow₀ (by linarith only [hc]) (by decide)

private theorem rate_angular_height_norm (h : ℕ) (H d : ℝ) (z : ℂ) (n : ℕ) :
    ‖-Complex.I*h * (d:ℂ) * z / n - (-Complex.I*(H:ℂ)*(d:ℂ)*z/n)‖ =
      |(h:ℝ)-H| * |d| * ‖z‖/(n:ℝ) := by
  rw [← sub_div,← sub_mul,← sub_mul,← mul_sub,← Complex.ofReal_natCast,← Complex.ofReal_sub]
  simp only [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_natCast]

theorem fitted_height_cost_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f : ℕ → ℕ, ∀ i : Fin a.tail.length,
      ∀ z : ℂ, ‖z‖ ≤ 40*R →
      let s := fittedSource a f
      ‖-Complex.I*s.height i.succ * (s.width i.succ:ℂ) * z / s.size i.succ -
        (-Complex.I*(Saddle.rawHeight a.M a.tail.length (i.val+1) (laterBefore a i)
          (laterDim a i) : ℂ) * (s.width i.succ:ℂ) * z / s.size i.succ)‖ ≤ step a.M := by
  have rp : 0 < R := by linarith only [hR]
  obtain ⟨m,hm⟩ := gap_depth (by positivity : 0 < 400*R) 7
  refine ⟨m,?_⟩
  intro a am f i z hz s
  have hd := hm a am f i.succ
  rw [depth_later] at hd
  have np : 1 ≤ (N a:ℝ) := by
    exact_mod_cast (show 0 < N a by unfold N Saddle.startBlock; positivity)
  have nr : (N a:ℝ) ≤ (s.size i.succ:ℝ)*Saddle.T a.M ^ 6 :=
    gap_size_ratio a f (first a) i.succ
  have ni : 0 < (s.size i.succ:ℝ) := by
    have l : 16 ≤ s.size i.succ := a.all_large (List.get_mem a.ks i.succ)
    exact_mod_cast (show 0 < s.size i.succ by omega)
  have wp : |s.width i.succ| ≤ laterDepth a i * 5 := by
    have p := (laterDepth_bounds a i).1
    obtain ⟨_,_,_,lo,hi⟩ := laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)
    have sn := (show 0 ≤ 1/(a.M:ℝ) by positivity).trans lo
    rw [width_later, abs_of_nonneg (mul_nonneg p sn)]
    exact mul_le_mul_of_nonneg_left hi p
  rw [rate_angular_height_norm, div_le_iff₀ ni]
  have hc := (fitted_height_later a f i).trans (by linarith only [np,nr] :
    1 + (N a:ℝ) ≤ 2 * ((s.size i.succ:ℝ)*Saddle.T a.M ^ 6))
  refine (mul_le_mul (mul_le_mul hc wp (abs_nonneg _) (by positivity)) hz
    (norm_nonneg _) (by have := (laterDepth_bounds a i).1; positivity)).trans ?_
  have hd' : 400*R*Saddle.T a.M^6*laterDepth a i ≤ step a.M := by
    refine le_trans ?_ (rate_invT a)
    rw [le_div_iff₀ (by linarith only [a.large] : 0 < Saddle.T a.M)]
    linarith only [hd]
  linarith only [mul_le_mul_of_nonneg_right hd' ni.le]

theorem rate_jetAt_bound {ε : ℝ} {n : ℕ} {t : ℂ} {x y X Y : ℝ} (hn : 1 ≤ n) (ht : ‖t‖ ≤ 1)
    (hx : |x-X| ≤ (n:ℝ)^2/64*ε) (hy : |y-Y| ≤ (n:ℝ)^2/64*ε) :
    ‖jetAt n t x y - jetAt n t X Y‖ ≤ 1/32*ε := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : ‖Complex.I*t*((x-X:ℝ):ℂ)‖ ≤ (n:ℝ)^2/64*ε := by
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hx
  have h2 : ‖t^2/2*((y-Y:ℝ):ℂ)‖ ≤ (n:ℝ)^2/64*ε := by
    have q : ‖t‖^2 / 2 ≤ 1 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2]
    rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) q).trans hy
  have e : jetAt n t x y - jetAt n t X Y = jetAt n t (x-X) (y-Y) := by
    unfold jetAt
    push_cast
    ring
  rw [e,jetAt,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  linarith only [h1,h2]

theorem scalar_to_jet_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (i : Fin a.tail.length) (z : ℂ), ‖z‖ ≤ 40*R →
      ‖powerJet a f i z - powerIdeal a i z‖ ≤ 1/32*step a.M := by
  have rp : 0 < 40*R := by linarith
  obtain ⟨m₁,h₁⟩ := scalar_moments (by norm_num : (0:ℝ) < 64) 13
  obtain ⟨m₂,h₂⟩ := laterSigma_small (show 0 < 1/(40*R) by positivity)
  refine ⟨m₁+m₂,?_⟩
  intro a am f hf reg i z hz
  have t : ‖(laterSigma a widthJ i:ℂ)*z‖ ≤ 1 := by
    have pos := (laterSigma_step a i).1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left hz pos.le).trans
      ((lt_div_iff₀ rp).mp (h₂ a (by omega) i)).le
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have low := pow_le_pow_left₀ (Real.sqrt_nonneg _) (gap_size a f i.succ) 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _),jet_later_size,mul_pow,←pow_mul] at low
  change (a.M:ℝ) ≤ (laterDim a i:ℝ)^2 * Saddle.T a.M ^ 12 at low
  have v : (a.M:ℝ)/(64*Saddle.T a.M^13) ≤ (laterDim a i:ℝ)^2/64*step a.M := by
    calc
      _ ≤ (laterDim a i:ℝ)^2*Saddle.T a.M^12/(64*Saddle.T a.M^13) :=
        div_le_div_of_nonneg_right low (by positivity)
      _ = (laterDim a i:ℝ)^2/64*(1 / Saddle.T a.M) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rate_invT a) (by positivity)
  have hh := h₁ a (by omega) f hf reg i
  apply rate_jetAt_bound (laterRank a i).2.1 t
  · exact (hh 1 (Or.inl rfl)).trans v
  · exact (hh 2 (Or.inr rfl)).trans v

#print axioms fitted_height_cost_rate
#print axioms scalar_to_jet_rate
end OPAC038.Torus.Iterated.Fitted.Outside
