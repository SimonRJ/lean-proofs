import ChargedProduct

/-!
Bounds from the geometry of the nodes. Sufficient conditions for visibility and
separation imply the trace and pair estimates on every sampled profile.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Pairs
open Sweep Damping Torus Chord
variable {r K s M : ℕ} {ρ σ : Radii} {x y : T r} {R a : ℝ}

/-- Individual bound on log-radius, including a small outward displacement. -/
def cap (σ : Radii) (y : T r) (K : ℕ) : Prop :=
  ∀ i, -(K:ℝ)*depth σ y i ≤ 1/200

theorem node_bound (bound : cap σ y K) (i : Fin r) {k : ℕ} (hk : k ≤ K) :
    ‖node σ y i‖^k ≤ 101/100 := by
  have h : -(k:ℝ)*depth σ y i ≤ 1/200 := by
    rcases le_total 0 (depth σ y i) with p|p
    · exact (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (Nat.cast_nonneg _)) p).trans
        (by norm_num)
    · exact (mul_le_mul_of_nonpos_right (neg_le_neg (Nat.cast_le.mpr hk)) p).trans (bound i)
  rw [depth, neg_mul_neg,exp_le_exp.symm,exp_nat_mul,exp_log
    (norm_pos_iff.mpr (nz _ _ _))] at h
  exact h.trans ((exp_bound_div_one_sub_of_interval (by norm_num)
    (by norm_num : (1:ℝ)/200 < 1)).trans (by norm_num))

theorem sum_bound (bound : cap σ y K) (B : Finset (Fin r)) {k : ℕ} (hk : k ≤ K) :
    ∑ i ∈ B, ‖node σ y i‖^k ≤ 101/100*(B.card:ℝ) := by
  have h := sum_le_card_nsmul B _ _ (fun i _ => node_bound bound i hk)
  simpa only [nsmul_eq_mul,mul_comm (B.card:ℝ)] using h

/-- A cluster with a positive projection dominates the remaining radii. -/
def cluster (σ : Radii) (y : T r) (k : ℕ) : Prop :=
  ∃ B : Finset (Fin r), B.Nonempty ∧
    (∀ i ∈ B, 1/4 ≤ (node σ y i ^ k).re) ∧
    (∑ i ∈ Bᶜ, ‖node σ y i‖^k) ≤ (B.card:ℝ)/8

theorem visible {k : ℕ} (h : cluster σ y k) : 0 < ‖power σ y k‖ := by
  obtain ⟨B,p,core,tail⟩ := h
  have v : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr p
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [power,Spread.sum_form,Complex.re_sum,← sum_add_sum_compl B]
  simp_rw [natural_wave]
  have u := Finset.sum_le_sum core
  rw [Finset.sum_const,nsmul_eq_mul] at u
  have t : ∑ i ∈ Bᶜ, -(node σ y i ^ k).re ≤ ∑ i ∈ Bᶜ, ‖node σ y i‖^k := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [Complex.neg_re,norm_neg,norm_pow] using Complex.re_le_norm (-(node σ y i ^ k))
  rw [Finset.sum_neg_distrib] at t
  linarith only [v,t,u,tail]

theorem reference_of_nodes (bound : cap σ y K) (h : ∀ k, 1 ≤ k → k ≤ K → cluster σ y k) :
    reference (power σ y) K r := by
  intro k hk le
  refine ⟨visible (h _ hk le),(Damping.norm_le σ y k).trans ?_⟩
  simpa only [card_univ,Fintype.card_fin,ceiling] using sum_bound bound univ le

end Pairs

namespace Pairs
open Sweep Damping Torus Chord
variable {r K s M : ℕ} {ρ σ : Radii} {x y : T r} {R a : ℝ}

def separated (σ : Radii) (y : T r) (s : ℕ) (R : ℝ) : Prop :=
  ∃ B : Finset (Fin r), (B.card:ℝ) ≤ 3/2*R ∧
    ∀ i ∈ Bᶜ, 0 ≤ depth σ y i ∧ log (4*r/R) ≤ (2:ℝ)*s*depth σ y i

theorem separated_band (hr : 0 < r) (pr : 0 < R) (bound : cap σ y K)
    (cut : 4*s ≤ K) (h : separated σ y s R) :
    bandTrace (power σ y) s R := by
  obtain ⟨B,u,v⟩ := h
  intro k hk
  obtain ⟨lo,hi⟩ := mem_Ico.mp hk
  apply (Damping.norm_le σ y k).trans
  have far (i) (e : i ∈ Bᶜ) : ‖node σ y i‖^k ≤ R/(4*r) := by
    have q : (2:ℝ)*s ≤ k := by exact_mod_cast lo
    have l := (v i e).2.trans (mul_le_mul_of_nonneg_right q (v i e).1)
    have b := exp_le_exp.mpr (neg_le_neg l)
    rw [depth,mul_neg,neg_neg,exp_nat_mul,exp_log (norm_pos_iff.mpr (nz _ _ _)),
      exp_neg,exp_log (by positivity),inv_div] at b
    exact b
  have t := sum_le_card_nsmul Bᶜ _ _ far
  rw [nsmul_eq_mul] at t
  have c : ((Bᶜ : Finset (Fin r)).card:ℝ) ≤ r := by
    exact_mod_cast (show (Bᶜ : Finset (Fin r)).card ≤ r by
      simpa using Finset.card_le_univ (Bᶜ : Finset (Fin r)))
  have w := t.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [show (r:ℝ)*(R/(4*r)) = R/4 by field_simp;ring] at w
  rw [Damping.radial,← sum_add_sum_compl B]
  linarith only [sum_bound bound B (show k ≤ K by omega),w,u,pr]

structure Geometry (M : ℕ) (ρ : Radii) (x : T r) (σ : Radii) (y : T r)
    (e : Edge r) (a R : ℝ) : Prop where
  lower : -(2:ℝ)/3 ≤ a
  upper : a ≤ -(1:ℝ)/3
  later : |depth ρ x e.1 - (M:ℝ)^a| ≤ (M:ℝ)^a/10
  earlier : |depth ρ x e.2| ≤ (M:ℝ)^a/4096
  positive : 0 < R
  spread : separated σ y (bandIndex (attenuation ρ x e)) R

theorem charged_of_geometry {u n : ℕ} (h : 64 ≤ u) (sam : Sampling (index u) n M)
    (hr : 0 < r) (bound : cap σ y (standard M)) {e : Edge r}
    (g : Geometry M ρ x σ y e a R) : Charged M ρ x (power σ y) e a R := by
  obtain ⟨l,w⟩ := abs_le.mp g.later
  obtain ⟨v,z⟩ := abs_le.mp g.earlier
  have p : 0 ≤ (M:ℝ)^a := by positivity
  have low : (M:ℝ)^a ≤ 2*attenuation ρ x e := by
    unfold attenuation;linarith only [l,v,p]
  have high : attenuation ρ x e ≤ 2*(M:ℝ)^a := by
    unfold attenuation;linarith only [w,z,p]
  have c := radial sam (standard_gap (big_M sam) g.lower g.upper low high)
  obtain ⟨a',b'⟩ := cutoffs sam (standard_range (big_M sam))
  have cut := (band_fit h c a' b').2.2.1
  exact ⟨g.lower,g.upper,low,high,by unfold attenuation distance;linarith only [l,z,p],
    by unfold distance;linarith only [w,v,p],g.positive,
    separated_band hr g.positive bound cut g.spread⟩

end Pairs

namespace Pairs
open Sweep Damping Torus Chord

/-- Test for the actual power sums of a second (reference) configuration.
    The input conditions concern individual nodes and separation of depths. -/
def ProductBound (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → 200*r^2 ≤ 129*M →
  ∀ (ρ σ : Radii) (x y : T r), cap σ y (standard M) →
    (∀ k, 1 ≤ k → k ≤ standard M → cluster σ y k) →
  ∀ (P : Finset (Edge r)), Disjoint P (P.image Prod.swap) →
  ∀ (a R : Edge r → ℝ), (∀ e ∈ P, Geometry M ρ x σ y e (a e) (R e)) →
    low ρ x f (power σ y) (standard M) * (∏ e ∈ P, factor ρ x e)^2 ≤
    exp (base ρ x f (power σ y) (standard M) -
      (∑ e ∈ (both P)ᶜ, total ρ x f (power σ y) (standard M) e) -
      2 * ∑ e ∈ P, surplus (angle ρ x e) ((M:ℝ)^(a e)) M (R e))

theorem product_bound {M u n : ℕ} {f : ℕ → ℕ}
    (h : 64 ≤ u) (sam : Sampling (index u) n M) (hp : Paid M f) : ProductBound M f := by
  intro r hr rank ρ σ x y bound core P orient a R g
  exact charged_product hp hr rank (reference_of_nodes bound core) P orient a R
    (fun e he => charged_of_geometry h sam hr bound (g e he))

end Pairs

end OPAC038.Tilt
