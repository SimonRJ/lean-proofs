import QuantMixedCollision

/-! Reflection of the two independent reference variables of a pairing.
A missing top coordinate is restored before either clipped list is reflected. -/
noncomputable section
open MeasureTheory Finset Metric
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries
open Shift Compact.Powers Compact.Slice Outside.FittedReference Coupled.Reality

variable {a : Sample} {R : ℝ} {N M : ℕ} {F : ℂ × ℂ → ℂ}

def ReflectedKernel (R : ℝ) (F : ℂ × ℂ → ℂ) : Prop :=
  ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → F (mirror x,mirror y) = conj (F (x,y))

theorem bilinear_reflects (hR : 1 ≤ R) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hf : ReflectedKernel R F) (x : Fin N → ℝ) (y : Fin M → ℝ) :
    bilinear R F (-x) (-y) = conj (bilinear R F x y) := by
  haveI := probability hN hR
  haveI := probability hM hR
  have m := (symmetric N hR).prod (symmetric M hR)
  have emb : MeasurableEmbedding (Prod.map mirror mirror) := by
    have c : Continuous (Prod.map mirror mirror) :=
      (mirror_cont.comp continuous_fst).prodMk (mirror_cont.comp continuous_snd)
    exact c.measurableEmbedding (Function.Involutive.injective
      (by intro z; simp [Prod.map] : Function.Involutive (Prod.map mirror mirror)))
  have a : ∀ᵐ z ∂(reference N R).prod (reference M R), ‖z.1‖ ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae ((support_real N hR).mono fun _ h => h.1)
  have b : ∀ᵐ z ∂(reference N R).prod (reference M R), ‖z.2‖ ≤ R :=
    Measure.quasiMeasurePreserving_snd.ae ((support_real M hR).mono fun _ h => h.1)
  have h (u v : ℝ) (hu : |u| ≤ R) (hv : |v| ≤ R) :
      F ((-u:ℝ),(-v:ℝ)) = conj (F ((u:ℂ),(v:ℂ))) := by
    simpa only [mirror,Complex.conj_ofReal,Complex.ofReal_neg] using
      hf (u:ℂ) (v:ℂ) (by simpa using hu) (by simpa using hv)
  rw [bilinear,bilinear,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  conv_lhs => rw [← m.integral_comp emb]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [a,b] with z ha hb
  have hx := clip_limit (by linarith : 0 < R) (x i)
  have hy := clip_limit (by linarith : 0 < R) (y j)
  have u := (Complex.abs_re_le_norm _).trans ha
  have v := (Complex.abs_re_le_norm _).trans hb
  simp only [KernelPair.sample,KernelPair.contrast,Prod.map,mirror,Complex.neg_re,Complex.conj_re,
    Pi.neg_apply,clip_neg hR,map_sub]
  rw [h _ _ hx hy,h _ _ u hy,h _ _ hx v,h _ _ u v]

def FullList.reflect (w : FullList) : FullList := ⟨w.n,w.positive,-w.points⟩

theorem pairing_reflects (hR : 1 ≤ R) (hf : ReflectedKernel R F)
    (i j : Empirical.Block a) (x : Coord a i) (y : Coord a j) :
    pairing R F i j (-x) (-y) = conj (pairing R F i j x y) := by
  suffices e : ∀ (i : Empirical.Block a) (x : Coord a i),
      full i (-x) = (full i x).reflect by
    rw [pairing,pairing,e i x,e j y]
    exact bilinear_reflects hR (full i x).positive (full j y).positive hf _ _
  intro i x
  by_cases hi : i = first a
  · have q : restorePair (0,-x) = -restorePair (0,x) := by
      funext k
      cases k using Fin.cases <;> simp
    rw [full,dif_pos hi,full,dif_pos hi,q]
    rfl
  · rw [full,dif_neg hi,full,dif_neg hi]
    rfl

#print axioms pairing_reflects
end OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries

