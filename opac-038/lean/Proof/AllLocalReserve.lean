import AllLocalTrace
import AllProfileNodeProduct

/-! Local slack for a physical pair, at the actual deformed traces.
The coefficient on U uses the preceding rank of this block. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Coupled Reduction WindowLaw Tilt.Layout
variable {γ D : ℝ} {e : ℕ → List ℕ}

theorem local_payment (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    (∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      e n = Fit.shape (N n) (B n) x y (expand (rest n t))) ∧
    ∀ f, Profile n f → rejected n f = false →
    ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
    (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) → ∀ u : Labels n t → Disk D, ‖u‖ ≤ 1/8 →
    ∀ i : Fin (B n :: t).length, let d := depth n (t.length+1) (i.val+1)
    ∀ a w : ℝ, |a-d| ≤ d/4 → |w| ≤ tolerance γ*d/4 →
    ∀ z : Tilt.Arc.C, weylLog z (exp (-(a-w))) + (tolerance γ * V z d +
        (M n/Limit.alpha - (before n t i:ℝ)^2)/(before n t i:ℝ)^2 * Tilt.Sweep.U z d)/10^16 ≤
        deficit z (exp (-(a+w))) f (deformed n t (e n) f laws u) (lowEnd n) := by
  have ep : 0 < tolerance γ := by unfold tolerance; linarith only [hu]
  have eu : tolerance γ ≤ 1 := by unfold tolerance; linarith only [hg]
  have band := tight_band (show 0 < tolerance γ/3 by positivity) hg hu
  have pay := Gap.pair_uniform hg hu (fun n => rank (e n))
    (rank_asymptotic hg hu (spec.mono fun _ h => h.1))
  filter_upwards [ready hg hu,spec,pay,tight_trace hg hu hd,band] with n h r p s bnd
  obtain ⟨_,t,chain,x,y,lo,hi,g,_⟩ := r.1
  refine ⟨t,chain,⟨x,y,lo,hi,g⟩,?_⟩
  intro f hf ok laws _ supp u bu i d a w later earlier z
  have eq : rank (e n) = N n+B n+t.sum := by rw [g,chain_rank]
  have close := s t chain (e n) f hf ok laws supp u bu
  have pd : 0 < d := depth_pos h (by omega)
  obtain ⟨q,b,c,v⟩ := radial_window hg hu pd later earlier
  have ip : 1 ≤ i.val+1 := by omega
  have rp : 0 < (before n t i:ℝ) := by exact_mod_cast (valid h chain i).1.R_pos
  apply p f hf ok d (a+w) (a-w) _ (radii h ip i.isLt).1 (depth_upper h ip i.isLt)
    q b c v rp (prefix_room h chain i) _ _ _ z
  · intro k kl ku
    obtain ⟨pos,x⟩ := close k kl ku
    refine ⟨pos,x.trans ?_⟩
    rw [eq]
    exact mul_le_mul (by linarith only [ep]) (radial_total h t k) (radial_positive n t k).le
      (by positivity)
  · intro k kl ku lower _
    have y := bnd t chain i k lower
    refine (close k kl ku).2.trans ((mul_le_mul_of_nonneg_left y
      (show 0 ≤ 1+tolerance γ/3 by positivity)).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ rp.le
    nlinarith only [ep,mul_le_mul_of_nonneg_left eu ep.le]

theorem local_node (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    (∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      e n = Fit.shape (N n) (B n) x y (expand (rest n t))) ∧
    ∀ f, Profile n f → rejected n f = false →
    ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
    (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
    ∀ u v : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
    ∀ i : Fin (B n :: t).length, ∀ j : Labels n t, j < i.succ →
    ∀ x y : ℂ, ‖x‖ ≤ D → ‖y‖ ≤ D →
    let s := source n t (e n) f
    let d := s.depth i.succ
    let a := nodeDepth s v i.succ x
    let w := nodeDepth s v j y
    ∀ z : Tilt.Arc.C, weylLog z (exp (-(a-w))) + (tolerance γ * V z d +
        (M n/Limit.alpha - (s.previous i.succ)^2)/(s.previous i.succ)^2 * Tilt.Sweep.U z d)/10^16 ≤
        deficit z (exp (-(a+w))) f (deformed n t (e n) f laws u) (lowEnd n) := by
  filter_upwards [local_payment hg hu spec hd,node_bounds hg hu hd] with n h b
  obtain ⟨t,chain,shape,p⟩ := h
  refine ⟨t,chain,shape,?_⟩
  intro f hf ok laws _ supp u v bu bv i j lt x y hx hy s d a w z
  obtain ⟨l,m⟩ := b t chain (e n) f hf ok i j lt v bv x y hx hy
  have r : s.previous i.succ = (before n t i:ℝ) := prev _ _ _ _ _
  rw [r]
  exact p f hf ok laws supp u bu i a w l m z


open Tilt.Damping Torus Tilt.Pairs
variable {n : ℕ} {t : List ℕ} {f : ℕ → ℕ}

def localReserve (γ : ℝ) (s : FiniteSource (Labels n t) (↥(active n f)))
    (i : Fin (B n :: t).length) (z : Tilt.Arc.C) :=
  (tolerance γ * V z (s.depth i.succ) +
        (M n/Limit.alpha - (s.previous i.succ)^2)/(s.previous i.succ)^2 * Tilt.Sweep.U z (s.depth i.succ))/10^16

theorem local_product (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    (∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      e n = Fit.shape (N n) (B n) x y (expand (rest n t))) ∧
    ∀ f, Profile n f → rejected n f = false →
    ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
    (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
    ∀ u v : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
    let s := source n t (e n) f
    let A := deformed n t (e n) f laws u
    let r := rank (e n)
    ∀ (ρ : Radii) (X : T r) (P : Finset (Edge r)) (i : Edge r → Fin (B n :: t).length),
    (∀ p ∈ P, assigned s v ρ X (i p) p) →
    low ρ X f A (lowEnd n) * (∏ p ∈ P, factor ρ X p)^2 ≤
      exp (Tilt.Pairs.base ρ X f A (lowEnd n) -
        (∑ p ∈ (both P)ᶜ, Tilt.Pairs.total ρ X f A (lowEnd n) p) -
        2 * ∑ p ∈ P, localReserve γ s (i p) (angle ρ X p)) := by
  filter_upwards [ready hg hu,local_node hg hu spec hd,node_bounds hg hu hd,
    deformed_trace hg hu hd] with n h p b a
  obtain ⟨t,chain,shape,pay⟩ := p
  refine ⟨t,chain,shape,?_⟩
  intro f hf ok laws _ supp u v bu bv s A r ρ X P i edges
  obtain ⟨x,y,_,_,g⟩ := shape
  have eq : r = N n+B n+t.sum := by unfold r; rw [g,chain_rank]
  have hr : 0 < r := by rw [eq];unfold N;positivity
  have ref := trace_reference h (a t chain (e n) f hf ok laws supp u bu) eq
  apply trade_product ρ X f A hr ref P (fun p => localReserve γ s (i p) (angle ρ X p))
  intro q hq
  obtain ⟨j,lt,X₁,X₂,a₁,a₂,e₁,e₂⟩ := edges q hq
  obtain ⟨l,m⟩ := b t chain (e n) f hf ok (i q) j lt v bv X₁ X₂ a₁ a₂
  have pd : 0 < s.depth (i q).succ :=
    depth_pos (L:=t.length+1) (l:=(i q).val+1) h (by omega)
  have w : tolerance γ * s.depth (i q).succ / 4 ≤ s.depth (i q).succ / 4 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left pd.le
      (by unfold tolerance;linarith only [hg])) (by norm_num)
  constructor
  · rw [distance,e₁,e₂]
    change |nodeDepth s v (i q).succ X₁ - s.depth (i q).succ| ≤ s.depth (i q).succ/4 at l
    change |nodeDepth s v j X₂| ≤ tolerance γ * s.depth (i q).succ/4 at m
    linarith only [pd,w,(abs_le.mp l).1,(abs_le.mp m).2]
  · rw [Tilt.Pairs.total,← at_ratio,← at_product,distance,attenuation,e₁,e₂]
    exact pay f hf ok laws supp u v bu bv (i q) j lt X₁ X₂ a₁ a₂ (angle ρ X q)


#print axioms local_payment
#print axioms local_product
end OPAC038.AllScale
