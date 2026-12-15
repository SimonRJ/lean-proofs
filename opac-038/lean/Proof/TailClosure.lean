import CorePhase

noncomputable section
open MeasureTheory Real Finset UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038
open Torus Torus.Chart Torus.Spread Torus.Deformation Tilt Tilt.Growth Tilt.Sweep
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace TailTest
open WindowLaw Pivot Reflection EqualBlock Tilt.Damping Tilt.Pairs Tilt.Combined
local instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
variable {r u d n M K : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}
open Filter Topology

/-!
A test of the single-threshold tail criterion. The pivot path is unchanged
in its radii when any suffix outside the first block is rotated. This
symmetry has very different effects on the envelope and on the density.
-/

def half (q r : ℕ) : T r := fun i =>
  if i.val < q then 0 else ((1/2 : ℝ) : UnitAddCircle)

theorem minus : fourier 1 (((1/2:ℝ) : UnitAddCircle)) = -1 := by
  rw [fourier_apply,fourier_coe_apply']
  push_cast
  rw [show (2:ℂ)*π*Complex.I*1*(1/2)/1 = π*Complex.I by ring,Complex.exp_pi_mul_I]

theorem half_angle (x : T r) (i : Fin r) (q : ℕ) :
    Pivot.angle (x+half q r) i =
      if i.val < q then Pivot.angle x i else -Pivot.angle x i := by
  have e (y z : UnitAddCircle) : fourier 1 (y+z) = fourier 1 y * fourier 1 z := by
    simp [fourier_one,AddCircle.toCircle_add,Circle.coe_mul]
  rw [Pivot.angle,Pi.add_apply,e]
  by_cases h : i.val < q
  · simp [half,h,Pivot.angle]
  · simp only [half,if_neg h,minus,Pivot.angle,mul_neg,mul_one]

def TopFixed (ks : List ℕ) (q : ℕ) : Prop :=
  ∀ i : ℕ, slot ks i = 0 → i < q

theorem top_fixed {b q : ℕ} (h : b ≤ q) (t : List ℕ) : TopFixed (b::t) q := by
  intro i hi
  rw [slot] at hi
  split at hi <;> omega

theorem offset_eq {q : ℕ} (top : TopFixed ks q) (x : T r) :
    offset ks (x+half q r) = offset ks x := by
  unfold offset
  congr 1
  apply sum_congr rfl
  intro m hm
  obtain ⟨a,b⟩ := mem_product.mp hm
  have c := top m.1 (mem_filter.mp a).2
  have d := top m.2.1 (mem_filter.mp (mem_product.mp b).1).2
  simp [mode,wave,half,c,d]

theorem radii_eq {q : ℕ} (top : TopFixed ks q) (M : ℕ) (x : T r) :
    (path M ks r).radius (x+half q r) = (path M ks r).radius x := by
  change Deformation.radial (pivot M ks r) (Pivot.base M ks) (x+half q r) =
    Deformation.radial _ _ x
  ext i
  simp only [Deformation.radial]
  split
  · simp only [Units.val_mul,Units.val_mk0,displacement,offset_eq top]
  · rfl

theorem flip {q : ℕ} (top : TopFixed ks q) (M : ℕ) (x : T r) (i : Fin r) :
    entry (path M ks r) 1 (x + half q r) i =
      if i.val < q then entry (path M ks r) 1 x i else -entry (path M ks r) 1 x i := by
  simp only [path,forward,drift,displacement,offset_eq top,half_angle]
  split <;> simp

theorem leaves {q : ℕ} (lo : 0 < q) (hi : q < r) (x : T r) (c : x ∈ core r) :
    1 < ‖Pivot.angle (x+half q r) ⟨0,by omega⟩ -
      Pivot.angle (x+half q r) ⟨q,hi⟩‖ := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨q,hi⟩
  have y := norm_add_le (Pivot.angle x i - Pivot.angle x j) (Pivot.angle x i + Pivot.angle x j)
  rw [show Pivot.angle x i - Pivot.angle x j + (Pivot.angle x i + Pivot.angle x j)
      = (2:ℂ)*Pivot.angle x i by ring,norm_mul,angle_norm,Complex.norm_ofNat] at y
  rw [half_angle,half_angle,if_pos lo,if_neg (lt_irrefl q),sub_neg_eq_add]
  change 1 < ‖Pivot.angle x i + Pivot.angle x j‖
  linarith only [y,c i j]

theorem small_weyl (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : ks.sum = r) {x : T r} (c : x ∈ core r) (i j : Fin r) :
    ‖Phase.node M ks x (i,j)‖ ≤ 1/10 := by
  let D := path M ks r
  have a := near_angle h S len (pivot_small h S len) x i
  have b := near_angle h S len (pivot_small h S len) x j
  have w : ‖entry D 1 x i - entry D 1 x j‖ ≤ 1/20 := by
    have v := norm_sub_le_norm_sub_add_norm_sub (entry D 1 x i) (Pivot.angle x i) (entry D 1 x j)
    have z := norm_sub_le_norm_sub_add_norm_sub (Pivot.angle x i) (Pivot.angle x j) (entry D 1 x j)
    rw [norm_sub_rev (Pivot.angle x j)] at z
    change ‖entry D 1 x i - _‖ ≤ _ at a
    change ‖entry D 1 x j - _‖ ≤ _ at b
    linarith only [a,b,c i j,v,z]
  have q : ‖entry D (-1) x i‖ ≤ 3/2 := (uniform h S len (pivot_small h S len) x i).2
  have v := mul_le_mul q w (norm_nonneg _) (by norm_num)
  change ‖1-entry D (-1) x i*entry D 1 x j‖ ≤ _
  rw [← Spread.inverse D x i,← mul_sub,norm_mul]
  exact v.trans (by norm_num)

theorem cross_gain {q : ℕ} (top : TopFixed ks q)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = r)
    {x : T r} (c : x ∈ core r) (i j : Fin r) :
    (if (i.val < q ↔ j.val < q) then (1:ℝ) else 2) * ‖Phase.node M ks x (i,j)‖ ≤
      ‖Phase.node M ks (x+half q r) (i,j)‖ := by
  have v := small_weyl h S len c i j
  rw [Phase.ratio_eq] at v
  rw [Phase.ratio_eq,Phase.ratio_eq,flip top,flip top]
  let y := entry (path M ks r) 1 x j / entry (path M ks r) 1 x i
  have z := norm_add_le (1-y) (1+y)
  rw [show (1:ℂ)-y+(1+y) = 2 by ring,Complex.norm_ofNat] at z
  have w : 2*‖1-y‖ ≤ ‖1+y‖ := by
    change ‖1-y‖ ≤ 1/10 at v
    linarith only [v,z]
  by_cases a : i.val < q <;> by_cases b : j.val < q <;>
    simp [a,b,div_neg,neg_div] <;> exact w

theorem same_gain {q : ℕ} (top : TopFixed ks q) (M : ℕ) (x : T r)
    (i j : Fin r) (e : (i.val < q ↔ j.val < q)) :
    Phase.node M ks (x+half q r) (i,j) = Phase.node M ks x (i,j) := by
  rw [Phase.ratio_eq,Phase.ratio_eq,flip top,flip top]
  by_cases a : j.val < q <;> simp [e,a]

def multiplier (q : ℕ) (p : Pair) : ℝ :=
  if p.1 < q ↔ p.2 < q then 1 else 2

theorem disc_gain {q : ℕ} (top : TopFixed ks q)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = r)
    {x : T r} (c : x ∈ core r) (ps : List Pair) (nd : ps.Nodup)
    (inside : ∀ p ∈ ps, p.1 < r ∧ p.2 < r) :
    (∏ p ∈ ps.toFinset, multiplier q p) *
      ‖discriminant ((path M ks r).radius x) ps x‖ ≤
      ‖discriminant ((path M ks r).radius (x+half q r)) ps (x+half q r)‖ := by
  change (∏ p ∈ ps.toFinset, multiplier q p) * ‖(ps.map (Phase.node M ks x)).prod‖ ≤
    ‖(ps.map (Phase.node M ks (x+half q r))).prod‖
  rw [← List.prod_toFinset _ nd,← List.prod_toFinset _ nd,norm_prod,norm_prod,
    ← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    apply mul_nonneg _ (norm_nonneg _)
    unfold multiplier;split <;> norm_num
  · intro p hp
    obtain ⟨a,b⟩ := inside p (List.mem_toFinset.mp hp)
    exact cross_gain top h S len c ⟨_,a⟩ ⟨_,b⟩

theorem at_least_one (q : ℕ) (s : Finset Pair) : 1 ≤ ∏ p ∈ s, multiplier q p := by
  rw [← Finset.prod_const_one (s:=s) (β:=ℝ)]
  apply Finset.prod_le_prod (by intros;exact zero_le_one)
  intro i _
  unfold multiplier;split <;> norm_num

theorem root_count (q r : ℕ) :
    2^(q*(r-q)) ≤ ∏ p ∈ (roots r).toFinset, multiplier q p := by
  let Q := range q ×ˢ Ico q r
  have sub : Q ⊆ (roots r).toFinset := by
    rintro ⟨a,b⟩ h
    simp only [Q,mem_product,mem_range,mem_Ico] at h
    rw [List.mem_toFinset,roots_spec]
    omega
  rw [← prod_sdiff sub]
  have v : ∏ p ∈ Q, multiplier q p = 2^(q*(r-q)) := by
    have e : ∀ p ∈ Q, multiplier q p = 2 := by
      rintro ⟨a,b⟩ h
      simp only [Q,mem_product,mem_range,mem_Ico] at h
      exact if_neg (by simp only;omega)
    rw [prod_congr rfl e,prod_const,show Q.card = q*(r-q) by
      simp [Q,Nat.card_Ico]]
  rw [v]
  exact le_mul_of_one_le_left (by positivity) (at_least_one _ _)

theorem root_gain {q : ℕ} (top : TopFixed ks q)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = r)
    {x : T r} (c : x ∈ core r) :
    2^(q*(r-q)) * ‖discriminant ((path M ks r).radius x) (roots r) x‖ ≤
      ‖discriminant ((path M ks r).radius (x+half q r)) (roots r) (x+half q r)‖ := by
  refine (mul_le_mul_of_nonneg_right (root_count q r) (norm_nonneg _)).trans
    (disc_gain top h S len c _ (roots_nd r) ?_)
  rintro ⟨i,j⟩ h
  rw [roots_spec] at h
  exact ⟨h.1.trans h.2,h.2⟩

theorem back_gain {q : ℕ} (top : TopFixed ks q)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = r)
    {x : T r} (c : x ∈ core r) :
    ‖discriminant ((path M ks r).radius x) (reverseAll 0 ks) x‖ ≤
      ‖discriminant ((path M ks r).radius (x+half q r)) (reverseAll 0 ks) (x+half q r)‖ := by
  have e : 1 ≤ ∏ p ∈ (reverseAll 0 ks).toFinset, multiplier q p := by
    exact at_least_one _ _
  refine (le_mul_of_one_le_left (norm_nonneg _) e).trans
    (disc_gain top h S len c _ (Phase.all_nd _ _) ?_)
  rintro ⟨j,i⟩ h
  rw [Phase.all_spec] at h
  simp only;omega

theorem mon_invariant (ρ : Radii) (e : Character.Exp) (x y : T r) :
    ‖mon ρ e x‖ = ‖mon ρ e y‖ := by
  simp only [mon,norm_prod,wave,dif_pos (Fin.isLt _),norm_mul,fourier_apply,Circle.norm_coe]

theorem radial_invariant (ρ : Radii) (x y : T r) (k : ℕ) :
    Damping.radial ρ x k = Damping.radial ρ y k := by
  simp only [Damping.radial,Damping.node,wave,dif_pos (Fin.isLt _),norm_mul,
    fourier_apply,Circle.norm_coe]

theorem power_bound (ρ : Radii) (x y : T r) (hn : 1 ≤ n) (f : ℕ → ℕ) :
    (‖Torus.S ρ 1 x‖^2)^(f 1-1)*‖highProduct ρ f (n-1) x‖^2 ≤ Combined.mass ρ y f n := by
  have z (k : ℕ) : ‖Torus.S ρ k x‖ ≤ Damping.radial ρ y k :=
    (Damping.norm_le _ _ _).trans_eq (radial_invariant _ x y k)
  have w (k a : ℕ) := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (z k) 2) a
  rw [Damping.high_eq,show n-1+2=n+1 by omega]
  exact mul_le_mul (by simpa using w 1 (f 1-1))
    (Finset.prod_le_prod (fun _ _ => by positivity) (fun k _ => w k _))
    (prod_nonneg fun _ _ => by positivity) (by positivity)

theorem translation_gain {q : ℕ} (top : TopFixed ks q)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = rank row)
    {x : T (rank row)} (c : x ∈ core (rank row)) (f : ℕ → ℕ) :
    2^(q*(rank row-q)) * ‖density n f row ks (path M ks (rank row)) x‖ ≤
      √(Combined.envelope n f row ks (path M ks (rank row)) (x+half q (rank row))) := by
  have hn : 1 ≤ n := by
    have a := S.banded.1
    have b := (scale_big S.big).2
    have v := Nat.le_self_pow (by decide : 2≠0) (scale (index u))
    omega
  let P := path M ks (rank row)
  let y := x + half q (rank row)
  have re : P.radius y = P.radius x := radii_eq top M x
  have m := power_bound (P.radius x) x y hn f
  have a := pow_le_pow_left₀ (by positivity) (root_gain top h S len c) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (back_gain top h S len c) 2
  have z := mul_le_mul_of_nonneg_left (mul_le_mul b (mul_le_mul m a (sq_nonneg _)
    ((mul_nonneg (by positivity) (sq_nonneg _)).trans m)) (by positivity) (sq_nonneg _))
    (sq_nonneg ‖mon (P.radius x) (Character.target row) y‖)
  change 2^(q*(rank row-q)) * ‖density n f row ks P x‖ ≤ √(Combined.envelope n f row ks P y)
  have ja : P.jac x = 1 := pivot_jac _ _ _
  have jb : P.jac y = 1 := pivot_jac _ _ _
  change (2:ℝ)^(q*(rank row-q)) * ‖_‖ ≤ _
  apply (Real.le_sqrt (by positivity) ?_).mpr
  · simp only [density,ja,norm_mul,norm_pow,mul_pow,norm_one,one_pow,mul_one,Torus.weight,polynomial,
      Combined.envelope,jb,re]
    rw [← pow_mul ‖Torus.S _ _ _‖, Nat.mul_comm (f 1-1),pow_mul,mon_invariant _ _ x y]
    dsimp only [y,P] at z ⊢
    rw [radii_eq top] at z
    refine le_trans ?_ z
    exact le_of_eq (by ring)
  · simp only [Combined.envelope,Combined.mass,Damping.raw]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity))
      (sq_nonneg _)))) (sq_nonneg _)

theorem translate_integral {C : Set (T r)} (hc : MeasurableSet C)
    (F G : T r → ℝ) (f : Integrable F) (g : Integrable G)
    (nn : ∀ x, 0 ≤ G x) (w : T r) (d : ℝ)
    (map : ∀ x ∈ C, x+w ∈ Cᶜ) (cmp : ∀ x ∈ C, d * F x ≤ G (x+w)) :
    d * (∫ x in C, F x) ≤ ∫ x in Cᶜ, G x := by
  rw [← integral_indicator hc,← integral_const_mul,← integral_indicator hc.compl,
    ← integral_add_right_eq_self (μ:=volume) (Cᶜ.indicator G) w]
  have v := g.indicator hc.compl
  apply integral_mono ((f.indicator hc).const_mul d)
    ((measurePreserving_add_right volume w).integrable_comp v.aestronglyMeasurable |>.mpr v)
  intro x
  by_cases e : x ∈ C
  · simp only [Pi.mul_apply,Function.comp_apply,Set.indicator_of_mem e,
      Set.indicator_of_mem (map x e)]
    exact cmp x e
  · simp only [Set.indicator_of_not_mem e,mul_zero,Function.comp_apply]
    exact Set.indicator_nonneg (fun x _ => nn x) _

theorem envelope_expansion {q : ℕ} (top : TopFixed ks q) (lo : 0 < q) (hi : q < rank row)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) (len : ks.sum = rank row)
    (same : matchesAt (Character.target row) 0 ks) (f : ℕ → ℕ)
    {C : Set (T (rank row))} (hc : MeasurableSet C) (sub : C ⊆ core (rank row)) :
    2^(q*(rank row-q)) * (∫ x in C, ‖density n f row ks (path M ks (rank row)) x‖) ≤
      ∫ x in Cᶜ, √(Combined.envelope n f row ks (path M ks (rank row)) x) := by
  apply translate_integral hc _ _ (moments_AB n f row ks _ len same).1.norm
    (envelope_int _ _ _ _ _) (fun _ => Real.sqrt_nonneg _) (half q (rank row))
  · intro x hx bad
    have a := leaves lo hi x (sub hx)
    have b := sub bad ⟨0,by omega⟩ ⟨q,hi⟩
    linarith only [a,b]
  · exact fun x hx => translation_gain top h S len (sub hx) f

def price (ρ : Radii) (x : T r) (k : ℕ) :=
  ((Damping.radial ρ x k)^2 - ‖Torus.S ρ k x‖^2)/(Damping.radial ρ x k)^2

theorem pressure_eq (ρ : Radii) (x : T r) (hr : 0 < r) (f : ℕ → ℕ) (K : ℕ) :
    pressure ρ x f K =
      (∑ i ∈ range K, (cycles f (i+1):ℝ) * price ρ x (i+1)) / 2 := by
  rw [pressure]
  unfold Pairs.total deficit
  rw [Finset.sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  have a := Pairs.sum_entry ρ x f (Combined.flat ρ x) hr (i+1)
  rw [Pairs.radialCost,flat_norm ρ x hr,sub_self,mul_zero,zero_div,zero_sub,Pairs.power] at a
  change ∑ e, Pairs.entry ρ x f (Combined.flat ρ x) (i+1) e =
    (cycles f (i+1):ℝ) * price ρ x (i+1)
  rw [← neg_neg (∑ e, _),a,price]
  ring

theorem pressure_cont (P : Param r) (hr : 0 < r) (f : ℕ → ℕ) (K : ℕ) :
    Continuous (fun x => pressure (P.radius x) x f K) := by
  simp_rw [pressure_eq _ _ hr]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  have a := (Sector.radial_cont P (i+1)).pow 2
  exact continuous_const.mul ((a.sub ((Sector.size_cont P _).norm.pow 2)).div a
    (fun x => (pow_pos (Damping.positive hr _ _ _) _).ne'))

theorem cost_cap (ρ : Radii) (x : T r) (hr : 0 < r) (s : ℕ) (hs : 0 < s)
    (d : ℕ) : Sector.cost d ρ x s ≤ (scale d:ℝ)/524288 := by
  let c := floorShare ρ x s
  have v : ∑ i, c i ≤ 1 := by
    rw [← normalized hr ρ x (2*s)]
    exact sum_le_sum fun i _ => actual_share hr ρ x s (2*s) (mem_Ico.mpr ⟨le_rfl,by omega⟩) i
  have w : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => (floor_pos _ _ _ _).le
  have t : Damping.separation c (directions ρ x) s ≤ 1 := by
    have z := pow_le_pow_left₀ w v 2
    rw [one_pow,sq,Finset.sum_mul] at z
    apply le_trans _ z
    apply sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    have m : 0 ≤ c i*c j := mul_nonneg (floor_pos _ _ _ _).le (floor_pos _ _ _ _).le
    apply mul_le_of_le_one_right m
    apply pow_le_one₀
    · unfold Chord.level;positivity
    · exact min_le_left _ _
  have e : 0 ≤ Chord.amp := by unfold Chord.amp; positivity
  have b : Chord.amp ≤ 1 := by
    unfold Chord.amp
    linarith only [exp_le_one_iff.mpr (by norm_num : (-4:ℝ) ≤ 0)]
  unfold Sector.cost
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (mul_le_of_le_one_right (by positivity) t).trans
    (mul_le_of_le_one_left (by positivity) b)

theorem depth_nn (M : ℕ) (ks : List ℕ) (i : ℕ) : 0 ≤ Pivot.depth M ks i := by
  unfold Pivot.depth Saddle.delta
  split <;> positivity

theorem zero_node (M : ℕ) (ks : List ℕ) (i : Fin r) :
    Damping.node ((path M ks r).radius 0) 0 i = (↑(exp (-Pivot.depth M ks i)):ℂ) :=
  Phase.first_eq _ _ _

theorem aligned (M : ℕ) (ks : List ℕ) (k : ℕ) :
    ‖Torus.S ((path M ks r).radius 0) k (0 : T r)‖ =
      Damping.radial ((path M ks r).radius 0) (0 : T r) k := by
  rw [Spread.sum_form,Damping.radial]
  simp only [natural_wave,zero_node,Complex.norm_of_nonneg (exp_pos _).le,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)]

theorem many_top {N : ℕ} {l : List ℕ} (ks_eq : ks = N::l) (le : N ≤ r)
    (M : ℕ) (k : ℕ) :
    (N:ℝ) ≤ Damping.radial ((path M ks r).radius 0) (0 : T r) k := by
  let B := Finset.univ.image (Fin.castLE le)
  have v : B.card = N := by
    rw [show B = _ from rfl,card_image_of_injective _ (Fin.castLE_injective le),
        card_univ,Fintype.card_fin]
  let F := fun i : Fin r => ‖Damping.node ((path M ks r).radius 0) 0 i‖^k
  have a : ∑ i ∈ B, F i = N := by
    have b : ∀ i ∈ B, F i = 1 := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      simp [F,zero_node,Pivot.depth,ks_eq,slot,j.isLt,Saddle.delta]
    rw [sum_congr rfl b,sum_const,v,nsmul_eq_mul,mul_one]
  exact a.ge.trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => by unfold F;positivity))

theorem one_outlier {j : ℕ} (top : TopFixed ks j) (M : ℕ) (k : ℕ) :
    let x := half j (j+1)
    let ρ := (path M ks (j+1)).radius x
    Damping.radial ρ x k - ‖Torus.S ρ k x‖ ≤ 2 := by
  let r := j+1
  let D := path M ks r
  let x := half j r
  have rad : D.radius x = D.radius 0 := by simpa using radii_eq top M (0:T r)
  let a : Fin r := ⟨j,by unfold r;omega⟩
  have v (i : Fin r) : Damping.node (D.radius x) x i =
      if i.val < j then Damping.node (D.radius 0) 0 i else -Damping.node (D.radius 0) 0 i := by
    simpa using flip top M (0:T r) i
  have w : ‖Damping.node (D.radius 0) 0 a‖ ≤ 1 := by
    rw [zero_node,Complex.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (depth_nn _ _ _))
  have cmp : ‖Torus.S (D.radius 0) k (0:T r) - Torus.S (D.radius x) k x‖ ≤ 2 := by
    rw [Spread.sum_form,Spread.sum_form,← sum_sub_distrib]
    simp only [natural_wave]
    rw [Finset.sum_eq_single a]
    · apply (norm_sub_le _ _).trans
      rw [v,if_neg (by simp [a]),norm_pow,norm_pow,norm_neg]
      linarith only [pow_le_one₀ (norm_nonneg _) w (n:=k)]
    · intro i _ hi
      have h : i.val < j := by
        have : i.val ≠ j := fun e => hi (Fin.ext e)
        have := i.isLt
        unfold r at *
        omega
      rw [v,if_pos h,sub_self]
    · simp
  have e := (norm_sub_norm_le _ _).trans cmp
  rw [aligned M ks k] at e
  change Damping.radial (D.radius x) x k - ‖Torus.S (D.radius x) k x‖ ≤ 2
  conv_lhs => lhs; rw [rad,radial_invariant _ x (0:T r)]
  exact e

theorem price_one {j N : ℕ} {l : List ℕ} (e : ks = N::l) (le : N ≤ j)
    (p : 0 < N) (M k : ℕ) :
    let x := half j (j+1)
    let ρ := (path M ks (j+1)).radius x
    price ρ x k ≤ 4/N := by
  intro x ρ
  have top := top_fixed le l
  rw [← e] at top
  have b : (N:ℝ) ≤ Damping.radial ρ x k := by
    rw [show ρ = (path M ks (j+1)).radius 0 by simpa [x,ρ] using radii_eq top M (0:T (j+1)),radial_invariant _ x (0:T (j+1))]
    exact many_top e (by omega) _ _
  let R := Damping.radial ρ x k
  let y := ‖Torus.S ρ k x‖
  have z : 0 < R := (Nat.cast_pos.mpr p).trans_le b
  have t : R-y ≤ 2 := one_outlier top M k
  have a : R+y ≤ 2*R := by
    have : y ≤ R := Damping.norm_le ρ x k
    linarith
  have c : 0 ≤ y := norm_nonneg _
  refine le_trans (b:=4/R) ?_ (div_le_div_of_nonneg_left (by norm_num) (by positivity) b)
  change (R^2-y^2)/R^2 ≤ 4/R
  rw [div_le_div_iff₀ (by positivity) z]
  have w := mul_le_mul t a (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right w z.le]

def harmonic (K : ℕ) := ∑ i ∈ range K, 1/((i:ℝ)+1)

theorem doubling (j : ℕ) : harmonic (2^j) ≤ (j:ℝ)+1 := by
  induction j with
  | zero => simp [harmonic]
  | succ j ih =>
    have a : ∑ i ∈ Ico ((2:ℕ)^j) (2^(j+1)), 1/((i:ℝ)+1) ≤ 1 := by
      have h := sum_le_card_nsmul (Ico (2^j) (2^(j+1)) : Finset ℕ)
        (fun i => 1/((i:ℝ)+1)) ((1:ℝ)/(2:ℝ)^j) (fun i hi =>
          one_div_le_one_div_of_le (by positivity) (by
            have c : (2:ℝ)^j ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
            linarith))
      rw [Nat.card_Ico,show 2^(j+1)-2^j=2^j by rw [pow_succ];omega,nsmul_eq_mul] at h
      push_cast at h
      exact h.trans (by rw [mul_one_div,div_self (by positivity)])
    unfold harmonic at *
    rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ j))]
    push_cast
    linarith only [a,ih]

theorem cycle_count (g : Estimates d f) (cut : K ≤ scale d) :
    (∑ i ∈ range K, (cycles f (i+1):ℝ)) ≤
      scale d*(1+Tilt.factor d)*(8*(d:ℝ)+1) := by
  have v := sum_le_sum_of_subset_of_nonneg (range_mono cut)
    (f:=fun i : ℕ => 1/((i:ℝ)+1)) (fun _ _ _ => by positivity)
  have z := v.trans (doubling (8*d))
  push_cast at z
  have t := mul_le_mul_of_nonneg_left z (by unfold Tilt.factor;positivity :
    0 ≤ scale d*(1+Tilt.factor d))
  rw [Finset.mul_sum] at t
  apply le_trans _ t
  apply sum_le_sum
  intro i _
  have a := g.cap (i+1)
  push_cast at a
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ a
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show cycles f (i+1) ≤ f (i+1) by unfold cycles; split <;> omega)

theorem first_huge (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) :
    Saddle.T M ^ 3 ≤ Saddle.startBlock M := by
  let t := Saddle.T M
  have a : (10000:ℝ)^3 ≤ t := Saddle.large h S
  have p : 0 < t := by linarith
  have big := big_M S
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have z : t^9 ≤ √(M:ℝ) := by
    apply (Real.le_sqrt (by positivity) mp.le).mpr
    have w := pow_le_pow_left₀ (by positivity) (Saddle.scale_power a mp) 3
    rw [← pow_mul,← rpow_mul_natCast mp.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one] at w
    rw [← pow_mul]
    exact w
  have v : t^9 ≤ Saddle.startBlock M*(2*t^5) := z.trans (Saddle.first_room h S).2.2
  change t^3 ≤ Saddle.startBlock M
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*t^5)
  linarith only [v,mul_le_mul_of_nonneg_right (by linarith : 2 ≤ t) (pow_nonneg p.le 8)]

theorem index_le (S : Sampling (index u) n M) : (index u:ℝ) ≤ Saddle.T M := by
  let j := 8*index u-3
  have b : (2:ℝ)^j ≤ M := by exact_mod_cast (size_bracket S).1
  have c : 2*(index u:ℝ) ≤ j := by
    have := S.big
    exact_mod_cast (show 2*index u ≤ j by unfold j;omega)
  have m := log_le_log (by positivity) b
  rw [log_pow] at m
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at a
  unfold Saddle.T
  linarith only [m,c,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]

theorem total_budget (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Estimates (index u) f) :
    2000 * (∑ i ∈ range (standard M), (cycles f (i+1):ℝ)) ≤
      M*(Saddle.startBlock M:ℝ) := by
  obtain ⟨_,a⟩ := cutoffs S (standard_range (big_M S))
  have b := cycle_count g (show standard M ≤ scale (index u) by omega)
  let t := Saddle.T M
  have u1 : (10000:ℝ)^3 ≤ t := Saddle.large h S
  have v : 0 < t := by linarith
  have m := index_le S
  have l : (scale (index u):ℝ) ≤ 5*M := by exact_mod_cast S.scaleLower
  have q : 1+Tilt.factor (index u) ≤ 130*t := by
    unfold Tilt.factor
    change (index u:ℝ) ≤ t at m
    linarith only [m,u1]
  have w : 8*(index u:ℝ)+1 ≤ 9*t := by
    change (index u:ℝ) ≤ t at m
    linarith only [m,u1]
  have z := b.trans (mul_le_mul (mul_le_mul l q (by unfold Tilt.factor;positivity)
    (by positivity)) w (by positivity) (by positivity))
  have r : t^3 ≤ Saddle.startBlock M := first_huge h S
  linarith only [z,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) M),
    mul_le_mul_of_nonneg_right (by linarith : 11700000 ≤ t)
      (by positivity : 0 ≤ (M:ℝ)*t^2)]

theorem pressure_one {j : ℕ} {l : List ℕ} (e : ks = Saddle.startBlock M::l)
    (le : Saddle.startBlock M ≤ j) (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Estimates (index u) f) :
    let x := half j (j+1)
    pressure ((path M ks (j+1)).radius x) x f (standard M) ≤ (M:ℝ)/1000 := by
  intro x
  have p : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  rw [pressure_eq _ _ (by omega : 0 < j+1)]
  have a := sum_le_sum (s:=range (standard M)) (fun i _ =>
    mul_le_mul_of_nonneg_left (price_one e le p M (i+1)) (Nat.cast_nonneg (α:=ℝ) (cycles f (i+1))))
  rw [← Finset.sum_mul,← mul_div_assoc] at a
  apply le_trans (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2))
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith only [total_budget h S g]

theorem threshold_le {j : ℕ} {l : List ℕ} (e : ks = Saddle.startBlock M::l)
    (le : Saddle.startBlock M ≤ j) (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Estimates (index u) f) {C A B : Set (T (j+1))} (sub : C ⊆ core (j+1))
    (parts : Cᶜ = A ∪ B) (null : volume B = 0) {H : ℝ}
    (sep : ∀ x ∈ A, H ≤ Combined.score (index u) M f (path M ks (j+1)) x) :
    H ≤ (M:ℝ)/100 := by
  by_contra! bad
  have p : 0 < j := lt_of_lt_of_le (by unfold Saddle.startBlock;positivity) le
  let P := path M ks (j+1)
  let a : Fin (j+1) := ⟨0,by omega⟩
  let b : Fin (j+1) := ⟨j,by omega⟩
  let s := scale (index u)
  let U := {x : T (j+1) | 1 < ‖Pivot.angle x a - Pivot.angle x b‖} ∩
    {x | pressure (P.radius x) x f (standard M) + (s:ℝ)/524288 < H}
  have co (i : Fin (j+1)) : Continuous (fun x : T (j+1) => Pivot.angle x i) :=
    (fourier 1).continuous.comp (continuous_apply _)
  have o : IsOpen U := (isOpen_lt continuous_const ((co a).sub (co b)).norm).inter
    (isOpen_lt ((pressure_cont P (by omega) f (standard M)).add continuous_const) continuous_const)
  have w : half j (j+1) ∈ U := by
    constructor
    · simpa only [zero_add] using leaves p (by omega : j < j+1) 0 (core_zero _)
    · have low := pressure_one e le h S g
      have z : (s:ℝ) ≤ 5*M := by exact_mod_cast S.scaleLower
      change pressure ((path M ks (j+1)).radius _) _ f _ + (s:ℝ)/524288 < H
      linarith only [bad,low,z,Nat.cast_nonneg (α:=ℝ) M]
  have ub : U ⊆ B := by
    intro x hx
    have v : x ∈ Cᶜ := by
      intro c
      have k := sub c a b
      have k' : 1 < ‖Pivot.angle x a - Pivot.angle x b‖ := hx.1
      linarith
    rw [parts] at v
    rcases v with z|z
    · have d := sep x z
      have cost := cost_cap (P.radius x) x (by omega : 0 < j+1) s
        (by unfold s scale;positivity) (index u)
      have a' : pressure (P.radius x) x f (standard M) + (s:ℝ)/524288 < H := hx.2
      exact False.elim (not_lt_of_ge (d.trans (add_le_add_left cost _)) a')
    · exact z
  exact not_lt_of_ge ((measure_mono ub).trans null.le) (o.measure_pos volume ⟨_,w⟩)

theorem half_size (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (rank_lo : 16*M ≤ 25*(r*r)) :
    Saddle.startBlock M ≤ r/2 ∧ 0 < r/2 ∧ r/2 < r := by
  let t := Saddle.T M
  have a : (10000:ℝ)^3 ≤ t := Saddle.large h S
  have b : 1 ≤ t := by linarith
  have q := pow_le_pow_right₀ b (by decide : 1 ≤ 5)
  rw [pow_one] at q
  have v : (Saddle.startBlock M:ℝ) ≤ √(M:ℝ)/t^5 := by
    simpa only [Saddle.startBlock,Nat.cast_pow,Nat.cast_ofNat] using
      (first_bounds (Saddle.initial h) S).1
  have w := (le_div_iff₀ (by positivity : 0 < t^5)).mp v
  have y : 2*(Saddle.startBlock M:ℝ) ≤ r := by
    have j := (mul_le_mul_of_nonneg_left (by linarith : 10 ≤ t^5)
      (Nat.cast_nonneg (α:=ℝ) (Saddle.startBlock M))).trans w
    have e : 16*(M:ℝ) ≤ 25*((r:ℝ)*r) := by exact_mod_cast rank_lo
    have g := pow_le_pow_left₀ (by positivity) j 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at g
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    linarith only [e,g,sq_nonneg (Saddle.startBlock M:ℝ)]
  have m : 2*Saddle.startBlock M ≤ r := by exact_mod_cast y
  have := (Saddle.first_room h S).1
  omega

theorem threshold_exp (rank_lo : 16*M ≤ 25*(r*r)) (p : 0 < r/2)
    {H : ℝ} (v : H ≤ (M:ℝ)/100) : exp H ≤ 2^((r/2)*(r-r/2)) := by
  have a := Nat.mul_le_mul (by omega : r ≤ 3*(r/2)) (by omega : r ≤ 3*(r-r/2))
  have q : M ≤ 50*((r/2)*(r-r/2)) := by
    have b : 16*M ≤ 225*((r/2)*(r-r/2)) := by nlinarith only [rank_lo,a]
    omega
  have t : (M:ℝ) ≤ 50*↑((r/2)*(r-r/2)) := by exact_mod_cast q
  have l : 1/2 ≤ log 2 := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at e
    linarith
  rw [← exp_log (by positivity : 0 < (2:ℝ)^((r/2)*(r-r/2))),log_pow,exp_le_exp]
  linarith only [v,t,mul_le_mul_of_nonneg_left l
    (Nat.cast_nonneg (α:=ℝ) ((r/2)*(r-r/2)))]

theorem threshold_rank {l : List ℕ} (e : ks = Saddle.startBlock M::l)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Estimates (index u) f) (rank_lo : 16*M ≤ 25*(r*r))
    {C A B : Set (T r)} (sub : C ⊆ core r)
    (parts : Cᶜ = A ∪ B) (null : volume B = 0) {H : ℝ}
    (sep : ∀ x ∈ A, H ≤ Combined.score (index u) M f (path M ks r) x) :
    H ≤ (M:ℝ)/100 := by
  have v := half_size h S rank_lo
  cases r with
  | zero => omega
  | succ j =>
    exact threshold_le e (by omega) h S g sub parts null sep

/-- With the smooth dispersion chart, a single uniform threshold on the
    full complement cannot establish the required integral comparison. -/
theorem obstruction {l : List ℕ} (e : ks = Saddle.startBlock M::l)
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Estimates (index u) f)
    (len : ks.sum = rank row) (same : matchesAt (Character.target row) 0 ks)
    (rank_lo : 16*M ≤ 25*(rank row*rank row))
    {C A B : Set (T (rank row))} (hc : MeasurableSet C) (sub : C ⊆ core (rank row))
    (hb : MeasurableSet B) (parts : Cᶜ = A ∪ B) (dis : Disjoint A B)
    (null : volume B = 0) {H : ℝ}
    (sep : ∀ x ∈ A, H ≤ Combined.score (index u) M f (path M ks (rank row)) x)
    (pos : 0 < ∫ x in C, ‖density n f row ks (path M ks (rank row)) x‖) :
    (∫ x in C, ‖density n f row ks (path M ks (rank row)) x‖) <
      10000 * (exp (-H) *
        (∫ x in A, √(Combined.envelope n f row ks (path M ks (rank row)) x)) +
        (∫ x in B, ‖density n f row ks (path M ks (rank row)) x‖)) := by
  have ub := threshold_rank e h S g rank_lo sub parts null sep
  obtain ⟨m,a,b⟩ := half_size h S rank_lo
  have top := top_fixed m l
  rw [← e] at top
  have v := envelope_expansion top a b h S len same f hc sub
  have bound := (mul_le_mul_of_nonneg_right (threshold_exp rank_lo a ub) pos.le).trans v
  have it := envelope_int n f row ks (path M ks (rank row))
  rw [parts,setIntegral_union dis hb it.integrableOn it.integrableOn,
    setIntegral_zero_measure _ null,add_zero] at bound
  rw [exp_neg,inv_mul_eq_div, setIntegral_zero_measure _ null,add_zero]
  have t := (le_div_iff₀ (exp_pos H)).mpr (by rw [mul_comm]; exact bound :
    (∫ x in C, ‖density n f row ks (path M ks (rank row)) x‖)*exp H ≤
      ∫ x in A, √(Combined.envelope n f row ks (path M ks (rank row)) x))
  linarith only [pos,t]

end TailTest

open WindowLaw Pivot

/-- A negative result for this choice of chart and the single threshold
    estimate. It makes no assertion about other contours or Controlled. -/
theorem uniform_tail_impossible {u n M : ℕ}
    (h : Saddle.threshold ≤ u) (S : Joint (index u) n M)
    (t : List ℕ) (g : Recipe M t) (x y : ℕ)
    (a : Tilt.Layout.Built n (plan g (Saddle.analyticHeights h S.toSampling g)) x y)
    (f : ℕ → ℕ) (reg : Regular (index u) M f) :
    let P := plan g (Saddle.analyticHeights h S.toSampling g)
    let row := P.row x y
    let D := path M P.ks (rank row)
    ∀ (C A B : Set (T (rank row))) (H : ℝ),
      MeasurableSet C → C ⊆ core (rank row) → MeasurableSet B →
      Cᶜ = A ∪ B → Disjoint A B → volume B = 0 →
      (∀ z ∈ A, H ≤ Combined.score (index u) M f D z) →
      0 < (∫ z in C, ‖density n f row P.ks D z‖) →
      ¬ 10000 * (exp (-H) * (∫ z in A, √(Combined.envelope n f row P.ks D z)) +
          (∫ z in B, ‖density n f row P.ks D z‖)) ≤
        (∫ z in C, ‖density n f row P.ks D z‖) := by
  intro P row D C A B H hc sub hb parts dis nu sep pos
  have e : P.ks = Saddle.startBlock M :: second M :: t := by
    simp [P,Tilt.Layout.Plan.ks,plan,Heights.shape,Saddle.startBlock]
  exact not_le_of_gt (TailTest.obstruction e h S.toSampling reg.estimates
    a.len a.same a.lower hc sub hb parts dis nu sep pos)

/-!
Finite geometric bounds keep the frequency loss inside the integral.
The error tends to zero even at a zero of a trace. No log or nonzero
hypothesis on the actual trace is needed.
-/
namespace Weighted
open WindowLaw Pivot Tilt.Damping Tilt.Combined Filter Topology
variable {r n M m k : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

def denom (m : ℕ) (y : ℝ) := ∑ i ∈ range (m+1), (1-y)^i
def bound (m : ℕ) (y : ℝ) := 1 / denom m y

theorem denom_le {y : ℝ} (up : y ≤ 1) (m : ℕ) : 1 ≤ denom m y := by
  have h := sub_nonneg.mpr up
  rw [denom,sum_range_succ',pow_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)

theorem sharp {y : ℝ} (lo : 0 ≤ y) (up : y ≤ 1) (m : ℕ) :
    y ≤ bound m y ∧ bound m y ≤ 1 ∧ bound m y - y ≤ 1/((m:ℝ)+1) := by
  have l : 0 ≤ 1-y := sub_nonneg.mpr up
  have u : 1-y ≤ 1 := by linarith
  have a := geom_sum_mul_neg (1-y) (m+1)
  rw [sub_sub_cancel] at a
  change denom m y * y = 1-(1-y)^(m+1) at a
  have p := zero_lt_one.trans_le (denom_le up m)
  have b : ((m:ℝ)+1)*(1-y)^(m+1) ≤ denom m y := by
    have v := Finset.sum_le_sum (s:=range (m+1)) (fun i hi =>
      pow_le_pow_of_le_one l u (mem_range.mp hi).le)
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using v
  rw [bound,le_div_iff₀ p,div_le_iff₀ p]
  refine ⟨by linarith only [a,pow_nonneg l (m+1)],by linarith only [denom_le up m],?_⟩
  rw [div_sub' p.ne',div_le_div_iff₀ p (by positivity)]
  linarith only [b,congrArg (fun a : ℝ => a*((m:ℝ)+1)) a]

theorem product_gap {a b x y : ℝ}
    (pa : a ≤ 1) (xa : x ≤ a) (yb : y ≤ b) (hy : y ≤ 1) :
    a*b-x*y ≤ (a-x)+(b-y) := by
  have u := mul_le_mul_of_nonneg_left (sub_nonneg.mpr yb) (sub_nonneg.mpr pa)
  have v := mul_le_mul_of_nonneg_left (sub_nonneg.mpr xa) (sub_nonneg.mpr hy)
  linarith only [u,v]

theorem pow_gap {x a : ℝ} (x0 : 0 ≤ x) (xa : x ≤ a) (a1 : a ≤ 1) (n : ℕ) :
    a^n - x^n ≤ (n:ℝ)*(a-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have w := product_gap (pow_le_one₀ (x0.trans xa) a1)
      (pow_le_pow_left₀ x0 xa n) xa (xa.trans a1)
    linarith only [ih,w]

theorem prod_gap (I : Finset ℕ) (a b : ℕ → ℝ)
    (p : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i) (q : ∀ i, b i ≤ 1) :
    ∏ i ∈ I, b i - ∏ i ∈ I, a i ≤ ∑ i ∈ I, (b i-a i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s e ih =>
    rw [prod_insert e,prod_insert e,sum_insert e]
    have v := product_gap (q i) (h i)
      (Finset.prod_le_prod (s:=s) (fun j _ => p j) (fun j _ => h j))
      (prod_le_one (fun j _ => p j) (fun j _ => (h j).trans (q j)))
    exact v.trans (add_le_add_left ih _)

def ratioSq (P : Param r) (x : T r) (k : ℕ) :=
  (‖Torus.S (P.radius x) k x‖/Damping.radial (P.radius x) x k)^2

def exactProd (n : ℕ) (f : ℕ → ℕ) (P : Param r) (x : T r) :=
  ∏ k ∈ Ico 1 (n+1), (ratioSq P x k)^(cycles f k)

def approxProd (m n : ℕ) (f : ℕ → ℕ) (P : Param r) (x : T r) :=
  ∏ k ∈ Ico 1 (n+1), (bound m (ratioSq P x k))^(cycles f k)

def count (n : ℕ) (f : ℕ → ℕ) := ∑ k ∈ Ico 1 (n+1), (cycles f k:ℝ)

theorem ratio_le (hr : 0 < r) (P : Param r) (x : T r) (k : ℕ) :
    ratioSq P x k ≤ 1 := by
  have p := Damping.positive hr (P.radius x) x k
  exact pow_le_one₀ (div_nonneg (norm_nonneg _) p.le)
    ((div_le_one p).mpr (Damping.norm_le _ _ _))

theorem ratios (hr : 0 < r) (m n : ℕ) (f : ℕ → ℕ) (P : Param r) (x : T r) :
    0 ≤ exactProd n f P x ∧ exactProd n f P x ≤ approxProd m n f P x ∧
    approxProd m n f P x ≤ 1 ∧
    approxProd m n f P x - exactProd n f P x ≤ count n f / ((m:ℝ)+1) := by
  let a (k : ℕ) := ratioSq P x k ^ cycles f k
  let b (k : ℕ) := bound m (ratioSq P x k) ^ cycles f k
  have y (k) := sharp (by unfold ratioSq;positivity : 0 ≤ ratioSq P x k) (ratio_le hr P x k) m
  have p (k) : 0 ≤ a k := pow_nonneg (sq_nonneg _) _
  have e (k) : a k ≤ b k := pow_le_pow_left₀ (sq_nonneg _) (y k).1 _
  have z (k) : b k ≤ 1 :=
    pow_le_one₀ ((sq_nonneg _).trans (y k).1) (y k).2.1
  refine ⟨prod_nonneg (fun i _ => p i),
    Finset.prod_le_prod (fun i _ => p i) (fun i _ => e i),
    prod_le_one (fun i _ => (p i).trans (e i)) (fun i _ => z i),
    (prod_gap _ a b p e z).trans ?_⟩
  rw [count,sum_div]
  apply sum_le_sum
  intro k _
  apply le_trans (pow_gap (sq_nonneg _) (y k).1 (y k).2.1 (cycles f k))
  rw [div_eq_mul_one_div (cycles f k:ℝ)]
  exact mul_le_mul_of_nonneg_left (y k).2.2 (by positivity)

theorem exact_square (hr : 0 < rank row) (hn : 1 ≤ n)
    (P : Param (rank row)) (x : T (rank row)) :
    ‖density n f row ks P x‖^2 = exactProd n f P x * Combined.envelope n f row ks P x := by
  have a : 0 < Combined.mass (P.radius x) x f n := mul_pos
    (pow_pos (pow_pos (Damping.positive hr _ _ _) _) _)
    (Finset.prod_pos fun i _ => pow_pos (pow_pos (Damping.positive hr _ _ _) _) _)
  have b : (‖Torus.S (P.radius x) 1 x‖^2)^(f 1-1)*‖highProduct (P.radius x) f (n-1) x‖^2 =
      exactProd n f P x * Combined.mass (P.radius x) x f n :=
    (div_eq_iff a.ne').mp (whole (P.radius x) x f hn)
  simp only [Chart.density,Torus.weight,polynomial,norm_mul,norm_pow,mul_pow,Combined.envelope]
  rw [← pow_mul ‖Torus.S _ _ _‖, Nat.mul_comm (f 1-1),pow_mul,b]
  ring

theorem env_nonneg (n : ℕ) (f : ℕ → ℕ) (P : Param (rank row)) (x : T (rank row)) :
    0 ≤ Combined.envelope n f row ks P x := by
  simp only [Combined.envelope,Combined.mass,Damping.raw]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity))
    (sq_nonneg _)))) (sq_nonneg _)

def weighted (m n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) (P : Param (rank row))
    (x : T (rank row)) :=
  √(approxProd m n f P x) * √(Combined.envelope n f row ks P x)

theorem root_diff {a b c : ℝ} (pb : 0 ≤ b) (le : a-b ≤ c) :
    √a ≤ √b+√c := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have pc : c ≤ (√c)^2 := by
    rcases le_total 0 c with h|h
    · exact (Real.sq_sqrt h).ge
    · exact h.trans (sq_nonneg _)
  linarith only [Real.sq_sqrt pb,le,pc,mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

theorem pointwise (hr : 0 < rank row) (hn : 1 ≤ n) (m : ℕ)
    (P : Param (rank row)) (x : T (rank row)) :
    ‖density n f row ks P x‖ ≤ weighted m n f row ks P x ∧
      weighted m n f row ks P x ≤ ‖density n f row ks P x‖ +
        √(count n f / ((m:ℝ)+1)) * √(Combined.envelope n f row ks P x) := by
  obtain ⟨a,b,c,d⟩ := ratios hr m n f P x
  have s := congrArg Real.sqrt (exact_square (ks:=ks) (f:=f) hr hn P x)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul a] at s
  rw [s,weighted]
  constructor
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt b) (by positivity)
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (root_diff a d) (by positivity)

theorem approx_cont (hr : 0 < r) (P : Param r) (m n : ℕ) (f : ℕ → ℕ) :
    Continuous (approxProd m n f P) := by
  apply continuous_finset_prod
  intro k _
  have a : Continuous (fun x => ratioSq P x k) :=
    ((Sector.size_cont P k).norm.div (Sector.radial_cont P k)
      (fun x => (Damping.positive hr _ _ _).ne')).pow _
  have b : Continuous (fun x => denom m (ratioSq P x k)) :=
    continuous_finset_sum _ fun i _ => (continuous_const.sub a).pow i
  exact (continuous_const.div b
    (fun x => (zero_lt_one.trans_le (denom_le (ratio_le hr P x k) m)).ne')).pow _

theorem integrable (hr : 0 < rank row) (P : Param (rank row)) (m n : ℕ) (f : ℕ → ℕ) :
    Integrable (weighted m n f row ks P) := by
  have c := (approx_cont hr P m n f).sqrt
  apply (envelope_int n f row ks P).bdd_mul c.aestronglyMeasurable
  refine ⟨1,fun x => ?_⟩
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using (ratios hr m n f P x).2.2.1⟩

theorem integrated (hr : 0 < rank row) (hn : 1 ≤ n)
    (len : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (m : ℕ) (P : Param (rank row)) (A : Set (T (rank row))) (ma : MeasurableSet A) :
    (∫ x in A, ‖density n f row ks P x‖) ≤ (∫ x in A, weighted m n f row ks P x) ∧
    (∫ x in A, weighted m n f row ks P x) ≤ (∫ x in A, ‖density n f row ks P x‖) +
      √(count n f / ((m:ℝ)+1)) * ∫ x in A, √(Combined.envelope n f row ks P x) := by
  have v := (moments_AB n f row ks P len same).1.norm.integrableOn (s:=A)
  have w := (integrable (ks:=ks) hr P m n f).integrableOn (s:=A)
  have z := ((envelope_int n f row ks P).const_mul (√(count n f / ((m:ℝ)+1)))).integrableOn (s:=A)
  refine ⟨setIntegral_mono_on v w ma (fun x _ => (pointwise hr hn m P x).1),?_⟩
  rw [← integral_const_mul,← integral_add v z]
  exact setIntegral_mono_on w (v.add z) ma fun x _ => (pointwise hr hn m P x).2

theorem convergence (hr : 0 < rank row) (hn : 1 ≤ n)
    (len : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (f : ℕ → ℕ) (P : Param (rank row)) (A : Set (T (rank row))) (ma : MeasurableSet A) :
    Tendsto (fun m => ∫ x in A, weighted m n f row ks P x) atTop
      (𝓝 (∫ x in A, ‖density n f row ks P x‖)) := by
  let V := ∫ x in A, ‖density n f row ks P x‖
  let E := ∫ x in A, √(Combined.envelope n f row ks P x)
  have t : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have b := (tendsto_const_nhds (x:=V)).add (((t.const_div_atTop (count n f)).sqrt).mul_const E)
  rw [Real.sqrt_zero,zero_mul,add_zero] at b
  exact Tendsto.squeeze tendsto_const_nhds b
    (fun m => (integrated hr hn len same m P A ma).1)
    (fun m => (integrated hr hn len same m P A ma).2)

theorem finite_iff (hr : 0 < rank row) (hn : 1 ≤ n)
    (len : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (f : ℕ → ℕ) (P : Param (rank row)) (A : Set (T (rank row))) (ma : MeasurableSet A)
    (b : ℝ) :
    (∫ x in A, ‖density n f row ks P x‖) < b ↔
      ∃ m : ℕ, (∫ x in A, weighted m n f row ks P x) < b := by
  constructor
  · intro h
    exact ((convergence hr hn len same f P A ma).eventually_lt_const h).exists
  · rintro ⟨m,w⟩
    exact lt_of_le_of_lt (integrated hr hn len same m P A ma).1 w

theorem sector_control (hr : 0 < rank row) (hn : 1 ≤ n)
    (len : ks.sum = rank row) (same : EqualBlock.matchesAt (Character.target row) 0 ks)
    (P : Param (rank row)) (C : Set (T (rank row))) (hc : MeasurableSet C)
    (glob : ∀ x, Near P x 9) (clust : ∀ x ∈ C, Near P x (1/400))
    (arg : ∀ x ∈ C, 100001 * |(density n f row ks P x).arg| ≤ 1)
    (pos : 0 < ∫ x in C, ‖density n f row ks P x‖)
    (m : ℕ) (small : 10000 * (∫ x in Cᶜ, weighted m n f row ks P x) ≤
      ∫ x in C, ‖density n f row ks P x‖) :
    Torus.Dominance.Controlled n row ks f := by
  have v := (integrated (f:=f) hr hn len same m P Cᶜ hc.compl).1
  have b := (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 10000)).trans small
  exact ⟨P,_,_,1,_,_,Sector.core_model (moments_AB _ _ _ _ _ len same).1 hc pos b glob clust arg⟩

end Weighted

open WindowLaw Pivot
/-- Conditional alternative to the failed uniform threshold. The final
    premise is a weighted integral comparison and is open. -/
theorem weighted_control {u n M : ℕ} {row ks : List ℕ}
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hr : 0 < rank row) (len : ks.sum = rank row)
    (same : EqualBlock.matchesAt (Character.target row) 0 ks) (f : ℕ → ℕ) (m : ℕ)
    (tail : 10000 * (∫ x in (Phase.region M n f row ks)ᶜ,
        Weighted.weighted m n f row ks (path M ks (rank row)) x) ≤
      ∫ x in Phase.region M n f row ks, ‖density n f row ks (path M ks (rank row)) x‖) :
    Torus.Dominance.Controlled n row ks f := by
  have hn : 1 ≤ n := by
    have v := S.banded.1
    have b := (scale_big S.big).2
    have l := Nat.le_self_pow (by decide : 2 ≠ 0) (scale (index u))
    omega
  obtain ⟨_,glob,near⟩ := path_properties h S len
  exact Weighted.sector_control hr hn len same _ _ (Phase.region_open _ _ _ _ _).measurableSet
    glob (fun x hx => near x hx.1) (Phase.phase_bound len M n f)
    (Phase.positive f S len same hr) m tail

/-- Once the actual absolute tail has a strict margin, a finite geometric
    approximation already suffices. The box need not fill the cluster. -/
theorem exact_tail_control {u n M : ℕ} {row ks : List ℕ}
    (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hr : 0 < rank row) (len : ks.sum = rank row)
    (same : EqualBlock.matchesAt (Character.target row) 0 ks) (f : ℕ → ℕ)
    (tail : 10000 * (∫ x in (Phase.region M n f row ks)ᶜ,
        ‖density n f row ks (path M ks (rank row)) x‖) <
      ∫ x in Phase.region M n f row ks, ‖density n f row ks (path M ks (rank row)) x‖) :
    Torus.Dominance.Controlled n row ks f := by
  have hn : 1 ≤ n := by
    have v := S.banded.1
    have b := (scale_big S.big).2
    have l := Nat.le_self_pow (by decide : 2 ≠ 0) (scale (index u))
    omega
  rw [mul_comm,← lt_div_iff₀ (by norm_num : (0:ℝ)<10000)] at tail
  obtain ⟨m,w⟩ := (Weighted.finite_iff hr hn len same f _ _
    (Phase.region_open _ _ _ _ _).measurableSet.compl _).mp tail
  apply weighted_control h S hr len same f m
  rw [mul_comm]
  exact ((lt_div_iff₀ (by norm_num : (0:ℝ)<10000)).mp w).le

end OPAC038

namespace OPAC038
namespace Outlier
open Tilt Tilt.Moments Torus Clipped
variable {N d M n : ℕ} {R x u : ℝ} {I : Finset (Fin N)} {X : Fin N → ℝ} {f : ℕ → ℕ}

/-- Arguments use turns. The factor 2π is included in the frequency. -/
def omegaK (k : ℕ) : ℝ := k * (2 * π)
def loss (t : ℝ) := 1-cos t

theorem nonneg (t : ℝ) : 0 ≤ loss t := sub_nonneg.mpr (cos_le_one t)

theorem taylor (a : |x| ≤ 1) : x^2/4 ≤ loss x ∧ loss x ≤ x^2 ∧ |sin x - x| ≤ x^2 := by
  have p := abs_nonneg x
  have b : |x|^4 ≤ x^2 := by
    rw [show |x|^4 = |x|^2 * |x|^2 by ring,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_abs x])
  have t := abs_le.mp (cos_bound a)
  have c : |x^3| ≤ x^2 := by
    rw [abs_pow,pow_succ,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) a
  unfold loss
  have z := abs_le.mp (sin_bound a)
  refine ⟨by linarith [t.2,sq_nonneg x],by linarith [t.1,sq_nonneg x],?_⟩
  exact abs_le.mpr ⟨by linarith [(abs_le.mp c).2,z.1,sq_nonneg x],
    by linarith [(abs_le.mp c).1,z.2,sq_nonneg x]⟩

theorem sine_charge (y t : ℝ) : y*|sin t| ≤ 2*loss t + y^2/4 := by
  unfold loss
  nlinarith only [sq_nonneg (y-2*|sin t|),sq_abs (sin t),sin_sq_add_cos_sq t,sq_nonneg (1-cos t)]

theorem cos_local (q : 0 ≤ u) (v : u*R ≤ 1/100) (b : |x| ≤ R) :
    99/100 ≤ cos (u*x) ∧ |sin (u*x)-u*x| ≤ (u*R)/100 := by
  have d : |u*x| ≤ u*R := by
    rw [abs_mul,abs_of_nonneg q]
    exact mul_le_mul_of_nonneg_left b q
  have z := taylor (d.trans (v.trans (by norm_num)))
  have a : (u*x)^2 ≤ u*R/100 := by
    rw [← sq_abs, sq]
    exact (mul_le_mul d (d.trans v) (abs_nonneg _) ((abs_nonneg _).trans d)).trans (by linarith)
  unfold loss at z
  exact ⟨by linarith [z.2.1],z.2.2.trans a⟩

structure Narrow (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) : Prop where
  pos : 0 < R
  card : 10 * Iᶜ.card ≤ N
  size : ∀ i ∈ I, |X i| ≤ R
  trace : |∑ i ∈ I, X i| ≤ (Iᶜ.card:ℝ)*R

theorem of_active (h : Cut R) {U : T N} (a : Active R U) :
    Narrow R (fun j => rel (U j-pivot R U)) (inside R U) := by
  refine ⟨h.pos,outliers h a,?_,trace_control h a⟩
  intro j hj
  rw [abs_rel,← dist_eq_norm]
  exact (mem_filter.mp hj).2

theorem Narrow.many (a : Narrow R X I) : 9*(N:ℝ) ≤ 10*I.card := by
  have w := a.card
  rw [card_compl,Fintype.card_fin] at w
  exact_mod_cast (by omega : 9*N ≤ 10*I.card)

theorem Narrow.sines (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) :
    |∑ j ∈ I, sin (u*X j)| ≤ 11/100*N*(u*R) := by
  have e : |∑ j ∈ I, (sin (u*X j)-u*X j)| ≤ (I.card:ℝ)*(u*R/100) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul I _ (u*R/100)
      (fun j hj => (cos_local q v (a.size j hj)).2)
  rw [sum_sub_distrib,← Finset.mul_sum] at e
  have t : |u * ∑ j ∈ I, X j| ≤ u*(Iᶜ.card*R) := by
    rw [abs_mul,abs_of_nonneg q]
    exact mul_le_mul_of_nonneg_left a.trace q
  have c : (I.card:ℝ) ≤ N := by exact_mod_cast (show I.card ≤ N by simpa using card_le_univ I)
  have b : 10*(Iᶜ.card:ℝ) ≤ N := by exact_mod_cast a.card
  have p := mul_nonneg q a.pos.le
  have s := abs_add_le (∑ j ∈ I, sin (u*X j) - u*∑ j ∈ I, X j) (u * ∑ j ∈ I, X j)
  rw [sub_add_cancel] at s
  linarith only [e,t,s,mul_le_mul_of_nonneg_right c p,mul_le_mul_of_nonneg_right b p]

theorem Narrow.cosines (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) :
    89/100*N ≤ ∑ j ∈ I, cos (u*X j) := by
  have t := sum_le_sum (s:=I) (fun j hj => (cos_local q v (a.size j hj)).1)
  rw [sum_const,nsmul_eq_mul] at t
  linarith only [t,a.many,Nat.cast_nonneg (α:=ℝ) N]

def gain (X : Fin N → ℝ) (I : Finset (Fin N)) (x u : ℝ) :=
  ∑ j ∈ I, (loss (u*(x-X j))-loss (u*X j))

theorem split_gain (X : Fin N → ℝ) (I : Finset (Fin N)) (x u : ℝ) :
    gain X I x u = loss (u*x) * ∑ j ∈ I, cos (u*X j) -
      sin (u*x) * ∑ j ∈ I, sin (u*X j) := by
  rw [gain,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sub,loss,loss,loss,cos_sub]
  ring

theorem Narrow.one (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) (x : ℝ) :
    N * (67/100 * loss (u*x) - 11/400*(u*R)^2) ≤ gain X I x u := by
  rw [split_gain]
  have z := (le_abs_self (sin (u*x)*∑ j ∈ I, sin (u*X j))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (a.sines q v) (abs_nonneg _)))
  linarith only [z,mul_le_mul_of_nonneg_left (a.cosines q v) (nonneg (u*x)),
    mul_le_mul_of_nonneg_left (sine_charge (u*R) (u*x)) (Nat.cast_nonneg (α:=ℝ) N)]

variable {J : ℕ}

/-- High band, from J+1 through the proved support cutoff. -/
def band (d J : ℕ) := Ico (J+1) (cutoff d+1)

def cost (d J : ℕ) (f : ℕ → ℕ) (x : ℝ) :=
  ∑ k ∈ band d J, (f k:ℝ) * loss (omegaK k*x)

def energy (d J : ℕ) (f : ℕ → ℕ) (R : ℝ) :=
  ∑ k ∈ band d J, (f k:ℝ) * (omegaK k*R)^2

def saving (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) (I : Finset (Fin N)) (x : ℝ) :=
  ∑ k ∈ band d J, (f k:ℝ) * gain X I x (omegaK k)

def Small (d : ℕ) (R : ℝ) := (cutoff d:ℝ)*R ≤ Chord.amp/1000000

theorem freq_nn (k : ℕ) : 0 ≤ omegaK k := by unfold omegaK;positivity

theorem small_frequency (p : 0 < R) (s : Small d R) {k : ℕ} (h : k ∈ band d J) :
    omegaK k * R ≤ 1/100 := by
  have t : k ≤ cutoff d := Nat.le_of_lt_succ (mem_Ico.mp h).2
  have b := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ cutoff d by exact_mod_cast t) p.le
  have e := mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p.le)
  unfold Small at s
  unfold omegaK
  linarith only [b,s,e,Chord.amp_small]

theorem Narrow.aggregate (a : Narrow R X I) (s : Small d R) (J : ℕ) (f : ℕ → ℕ) (x : ℝ) :
    N * (67/100 * cost d J f x - 11/400 * energy d J f R) ≤ saving d J f X I x := by
  unfold cost energy saving
  rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  linarith only [mul_le_mul_of_nonneg_left
    (a.one (freq_nn k) (small_frequency a.pos s hk) x) (Nat.cast_nonneg (α:=ℝ) (f k))]

theorem cost_nn (d J : ℕ) (f : ℕ → ℕ) (x : ℝ) : 0 ≤ cost d J f x :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (nonneg _)

theorem energy_eq (t : J ≤ cutoff d) (f : ℕ → ℕ) (R : ℝ) :
    energy d J f R = (2*π*R)^2 * (empirical 1 (cutoff d) f - empirical 1 J f) := by
  unfold energy band empirical
  rw [← Finset.sum_Ico_add',← Finset.sum_Ico_eq_sub _ t,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  unfold omegaK
  push_cast
  ring

theorem energy_le (hd : 64 ≤ d) (g : Estimates d f) (t : J ≤ cutoff d) (R : ℝ) :
    energy d J f R ≤ 6400*(scale d:ℝ)^3 * R^2 := by
  rw [energy_eq t]
  have a : empirical 1 (cutoff d) f - empirical 1 J f ≤ 100*(scale d:ℝ)^3 := by
    have b : 0 ≤ empirical 1 J f := by
      unfold empirical
      exact sum_nonneg fun _ _ => by positivity
    have z := moment_bound hd g (m:=1) (by decide)
    norm_num at z
    linarith [show 0 ≤ (scale d:ℝ)^3 by positivity]
  apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
  have p := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  linarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ (scale d:ℝ)^3 * R^2 by positivity)]

def unit (x : ℝ) : Chord.Circle :=
  ⟨Complex.exp (Complex.ofReal (2*π*x) * Complex.I),Complex.norm_exp_ofReal_mul_I (2*π*x)⟩

theorem chord_identity (x : ℝ) (k : ℕ) :
    Chord.D (unit x).val k ^ 2 = 2 * loss (omegaK k*x) := by
  have e : (unit x).val ^ k = Complex.exp (Complex.ofReal (omegaK k*x) * Complex.I) := by
    simp only [unit,← Complex.exp_nat_mul]
    congr 1
    unfold omegaK
    push_cast
    ring
  unfold Chord.D
  rw [e,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I,Complex.normSq_one,map_one,mul_one,
    Complex.exp_ofReal_mul_I_re,loss]
  ring

theorem room (_hd : 64 ≤ d) : 4*scale d ≤ cutoff d := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem detect (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d) (x : ℝ) :
    Chord.amp * scale d * (Chord.level (scale d) (unit x).val)^2 ≤ 262144 * cost d J f x := by
  have l : 2^d ≤ scale d := Nat.pow_le_pow_right (by decide) (by omega : d ≤ 8*d)
  have v := g.angular (unit x) (scale d) l le_rfl
  have m : Ico (2*scale d) (4*scale d) ⊆ band d J := by
    intro k hk
    have t := room hd
    have p : 0 < scale d := lt_of_lt_of_le (by positivity) l
    rw [band,mem_Ico]
    rw [mem_Ico] at hk
    omega
  have y : ∑ k ∈ Ico (2*scale d) (4*scale d), (f k:ℝ)*Chord.D (unit x).val k ^2 ≤
      2 * cost d J f x := by
    unfold cost
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ k ∈ Ico (2*scale d) (4*scale d), 2*((f k:ℝ)*loss (omegaK k*x)))
    · apply sum_le_sum
      intro k _
      rw [chord_identity]
      exact le_of_eq (by ring)
    · exact sum_le_sum_of_subset_of_nonneg m (fun _ _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (nonneg _)))
  linarith only [v,y]

theorem near_cost (d J : ℕ) (f : ℕ → ℕ) (p : 0 < R) (out : R ≤ |x|)
    (near : (cutoff d:ℝ)*|2*π*x| ≤ 1) : energy d J f R ≤ 4*cost d J f x := by
  unfold energy cost
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  have c : (k:ℝ) ≤ cutoff d := by exact_mod_cast Nat.le_of_lt_succ (mem_Ico.mp hk).2
  have t : |omegaK k*x| ≤ 1 := by
    rw [omegaK,mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
    exact (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans near
  have b : (omegaK k*R)^2 ≤ (omegaK k*x)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ p.le out 2) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (b.trans
    (show (omegaK k*x)^2 ≤ 4*loss (omegaK k*x) by linarith only [(taylor t).1]))
    (Nat.cast_nonneg (α:=ℝ) (f k))]

theorem far_level (hd : 64 ≤ d) (turn : |x| ≤ 1/2)
    (far : 1 ≤ (cutoff d:ℝ)*|2*π*x|) :
    (scale d:ℝ) ≤ 2 * (cutoff d:ℝ) * Chord.level (scale d) (unit x).val := by
  have p : 1 ≤ (cutoff d:ℝ) := by exact_mod_cast (range_cut hd).1
  have t : 0 < (cutoff d:ℝ) := by linarith
  have a : 0 ≤ 1/(cutoff d:ℝ) := by positivity
  have b : 1/(cutoff d:ℝ) ≤ 1 := (div_le_iff₀ t).mpr (by linarith)
  have v : 1/(cutoff d:ℝ) ≤ |2*π*x| := by
    rw [div_le_iff₀ t,mul_comm]
    exact far
  have h : |2*π*x| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith only [mul_le_mul_of_nonneg_left turn pi_pos.le]
  have y := cos_le_cos_of_nonneg_of_le_pi a h v
  rw [cos_abs] at y
  have z := (taylor (show |1/(cutoff d:ℝ)| ≤ 1 by rwa [abs_of_nonneg a])).1
  have w := chord_identity x 1
  simp only [Chord.D,pow_one,omegaK,Nat.cast_one,one_mul,loss] at w
  unfold loss at z
  have e : 1/(cutoff d:ℝ) ≤ 2*‖(unit x).val-1‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [w,y,z,sq_nonneg (1/(cutoff d:ℝ))]
  rw [div_le_iff₀ t] at e
  rw [Chord.level,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*(cutoff d:ℝ))]
  apply le_min
  · have r : 4*(scale d:ℝ) ≤ cutoff d := by exact_mod_cast room hd
    linarith
  · linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (scale d))]

theorem far_cost (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (p : 0 < R) (s : Small d R) (turn : |x| ≤ 1/2)
    (far : 1 ≤ (cutoff d:ℝ)*|2*π*x|) : energy d J f R ≤ 4*cost d J f x := by
  have a := far_level hd turn far
  have b := detect hd g j x
  have pc : 0 < (cutoff d:ℝ) := by exact_mod_cast (range_cut hd).1
  have pl := Nat.cast_nonneg (α:=ℝ) (scale d)
  have c : J ≤ cutoff d := by have := room hd;omega
  have e := energy_le hd g c R
  have m := Chord.amp_pos
  have z : ((cutoff d:ℝ)*R)^2 ≤ Chord.amp/1000000000000 := by
    have t := pow_le_pow_left₀ (mul_nonneg pc.le p.le) s 2
    linarith only [t,mul_le_mul_of_nonneg_left Chord.amp_small m.le,m]
  have w : 6400*(scale d:ℝ)^3*((cutoff d:ℝ)*R)^2 ≤
      Chord.amp*(scale d:ℝ)^3/262144 := by
    linarith only [mul_le_mul_of_nonneg_left z (pow_nonneg pl 3),mul_nonneg m.le (pow_nonneg pl 3)]
  apply e.trans
  apply le_of_mul_le_mul_left _ (pow_pos pc 2)
  have al := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl a 2) (mul_nonneg m.le pl)
  have bl := mul_le_mul_of_nonneg_left b (sq_nonneg (cutoff d:ℝ))
  linarith only [w,al,bl]

theorem floor_cost (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (p : 0 < R) (s : Small d R) (out : R ≤ |x|) (turn : |x| ≤ 1/2) :
    energy d J f R ≤ 4*cost d J f x := by
  rcases le_total ((cutoff d:ℝ)*|2*π*x|) 1 with t|t
  · exact near_cost d J f p out t
  · exact far_cost hd g j p s turn t

theorem Narrow.half (a : Narrow R X I) (hd : 64 ≤ d) (g : Estimates d f)
    (j : J ≤ scale d) (s : Small d R) (out : R ≤ |x|) (turn : |x| ≤ 1/2) :
    N * cost d J f x / 2 ≤ saving d J f X I x := by
  have t := floor_cost hd g j a.pos s out turn
  have p := Nat.cast_nonneg (α:=ℝ) N
  linarith only [a.aggregate s J f x,mul_le_mul_of_nonneg_left t p,
    mul_nonneg p (cost_nn d J f x)]

theorem Narrow.energy_saving (a : Narrow R X I) (hd : 64 ≤ d) (g : Estimates d f)
    (j : J ≤ scale d) (s : Small d R) (out : R ≤ |x|) (turn : |x| ≤ 1/2) :
    N * energy d J f R / 8 ≤ saving d J f X I x := by
  have e := floor_cost hd g j a.pos s out turn
  linarith only [a.half hd g j s out turn,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) N)]

open Sweep Growth
variable {u₀ : ℕ} {H : ℝ}

/-- The top cutoff in turns, with the fixed multiplier H absorbing
    conversion from radians and the quadratic normalisation. -/
def radius (M : ℕ) (H : ℝ) := H * Saddle.startBlock M / ((M:ℝ)*√(M:ℝ))

theorem amp_floor : 1/1024 ≤ Chord.amp := by
  have a : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num)
    (by norm_num)).trans (by norm_num)
  have z := pow_le_pow_left₀ (exp_pos _).le a 8
  rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(1/2) = 4 by norm_num] at z
  rw [Chord.amp,exp_neg,← one_div,div_right_comm]
  exact (le_div_iff₀ (exp_pos _)).mpr (by linarith)

theorem top_small (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M) : Small (index u₀) (radius M H) := by
  let t := Saddle.T M
  let l := scale (index u₀)
  have big : (10000:ℝ)^3 ≤ t := Saddle.large h S
  have pt : 0 < t := by linarith
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  have a : (Saddle.startBlock M:ℝ) ≤ √(M:ℝ) / t^5 :=
    by simpa only [Saddle.startBlock,Nat.cast_pow,Nat.cast_ofNat] using
      (first_bounds (show 4096 ≤ u₀ by unfold Saddle.threshold at h;omega) S).1
  have b : (l:ℝ) ≤ 5*(M:ℝ) := by exact_mod_cast S.scaleLower
  have c : 82+48*(index u₀:ℝ) ≤ 130*t := by
    have e : (index u₀:ℝ) ≤ t := TailTest.index_le S
    linarith
  have d : (cutoff (index u₀):ℝ) ≤ 650*(M:ℝ)*t := by
    unfold cutoff
    push_cast
    have v := mul_le_mul b c (by positivity) (by positivity)
    unfold l at v
    linarith only [v]
  have e : radius M H ≤ 1 / ((M:ℝ)*t^4) := by
    rw [radius,div_le_div_iff₀ (by positivity) (by positivity)]
    have z := (le_div_iff₀ (by positivity : 0<t^5)).mp a
    have m := mul_le_mul_of_nonneg_right size
      (show 0 ≤ (Saddle.startBlock M:ℝ) * M * t^4 by positivity)
    linarith only [m,mul_le_mul_of_nonneg_left z mp.le]
  unfold Small
  have p : 0 ≤ radius M H := by unfold radius;positivity
  apply (mul_le_mul d e p (by positivity)).trans
  apply le_trans (b:=(1/1024:ℝ)/1000000)
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000^3) big 3
    linarith only [mul_le_mul_of_nonneg_left k (mul_pos mp pt).le,mul_pos mp pt]
  · exact div_le_div_of_nonneg_right amp_floor (by norm_num)

def replace (X : Fin N → ℝ) (I : Finset (Fin N)) (j : Fin N) := if j ∈ I then X j else 0

def waveSum (X : Fin N → ℝ) (u : ℝ) :=
  ∑ i, Complex.exp (Complex.ofReal (u*X i)*Complex.I)

def recovery (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) (I : Finset (Fin N)) :=
  ∑ k ∈ band d J, (f k:ℝ) * (‖waveSum (replace X I) (omegaK k)‖^2 - ‖waveSum X (omegaK k)‖^2)

theorem square (X : Fin N → ℝ) (u : ℝ) :
    ‖waveSum X u‖^2 = ∑ i, ∑ j, cos (u*(X i-X j)) := by
  let z := fun i => Complex.exp (Complex.ofReal (u*X i)*Complex.I)
  have e (i j) : cos (u*(X i-X j)) = (z i * conj (z j)).re := by
    unfold z
    rw [← Complex.exp_conj,← Complex.exp_add]
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 2
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  simp_rw [e,← Complex.re_sum,← Finset.mul_sum,← map_sum,← Finset.sum_mul,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

theorem partition_sum (I : Finset (Fin N)) (G : Fin N → Fin N → ℝ)
    (sym : ∀ i j, G i j = G j i) (zero : ∀ i ∈ I, ∀ j ∈ I, G i j = 0)
    (nn : ∀ i ∈ Iᶜ, ∀ j ∈ Iᶜ, 0 ≤ G i j) :
    2*(∑ i ∈ Iᶜ, ∑ j ∈ I, G i j) ≤ ∑ i, ∑ j, G i j := by
  have a : ∑ i ∈ I, ∑ j ∈ I, G i j = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => zero i hi j hj
  have b : ∑ i ∈ I, ∑ j ∈ Iᶜ, G i j = ∑ i ∈ Iᶜ, ∑ j ∈ I, G i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sym _ _
  have c : 0 ≤ ∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, G i j :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => nn i hi j hj
  have e (i) := sum_add_sum_compl I (G i)
  rw [← sum_add_sum_compl I (fun i => ∑ j, G i j)]
  simp_rw [← e,sum_add_distrib]
  linarith only [a,b,c]

theorem square_recovery (X : Fin N → ℝ) (I : Finset (Fin N)) (u : ℝ) :
    2*(∑ i ∈ Iᶜ, gain X I (X i) u) ≤ ‖waveSum (replace X I) u‖^2 - ‖waveSum X u‖^2 := by
  let G := fun i j => cos (u*(replace X I i - replace X I j)) - cos (u*(X i-X j))
  have sym (i j) : G i j = G j i := by
    have v (a b : ℝ) : cos (u*(a-b)) = cos (u*(b-a)) := by
      rw [← cos_neg,← mul_neg,neg_sub]
    exact congrArg₂ (· - ·) (v _ _) (v _ _)
  have z : ∀ i ∈ I, ∀ j ∈ I, G i j = 0 := by
    intro i hi j hj
    simp [G,replace,hi,hj]
  have b : ∀ i ∈ Iᶜ, ∀ j ∈ Iᶜ, 0 ≤ G i j := by
    intro i hi j hj
    simpa [G,replace,mem_compl.mp hi,mem_compl.mp hj] using sub_nonneg.mpr (cos_le_one (u*(X i-X j)))
  have w : ∑ i ∈ Iᶜ, gain X I (X i) u = ∑ i ∈ Iᶜ, ∑ j ∈ I, G i j := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp [G,replace,mem_compl.mp hi,hj,loss]
  rw [w,square,square,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  exact partition_sum I G sym z b

theorem total_recovery (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) (I : Finset (Fin N)) :
    2*(∑ i ∈ Iᶜ, saving d J f X I (X i)) ≤ recovery d J f X I := by
  unfold saving recovery
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (square_recovery _ _ _) (Nat.cast_nonneg _)

def offsets (R : ℝ) (U : T N) (j : Fin N) := rel (U j - pivot R U)

theorem narrow_recovery (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (h : Cut R) (s : Small d R) {U : T N} (a : Active R U) :
    ((inside R U)ᶜ.card:ℝ)*N*energy d J f R/4 ≤
      recovery d J f (offsets R U) (inside R U) := by
  apply le_trans _ (total_recovery _ _ _ _ _)
  have z (i) (hi : i ∈ (inside R U)ᶜ) : N * energy d J f R / 8 ≤
      saving d J f (offsets R U) (inside R U) (offsets R U i) := by
    have y : R < dist (U i) (pivot R U) := by
      by_contra! e
      exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,e⟩)
    apply (of_active h a).energy_saving hd g j s
    · rw [offsets,abs_rel,← dist_eq_norm];exact y.le
    · rw [offsets,abs_rel]
      simpa using (AddCircle.norm_le_half_period 1 (x:=U i - pivot R U) one_ne_zero)
  have e := sum_le_sum z
  rw [sum_const,nsmul_eq_mul] at e
  linarith only [e]

theorem top_cut (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M) : Cut (radius M H) := by
  have m := big_M S
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have p : 0 < radius M H := by unfold radius Saddle.startBlock;positivity
  have s := top_small h S pos size
  unfold Small at s
  have z : 1 ≤ (cutoff (index u₀):ℝ) := by exact_mod_cast (range_cut S.big).1
  exact ⟨p,by linarith only [s,Chord.amp_small,mul_le_mul_of_nonneg_right z p.le]⟩

theorem scale_energy (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f)
    (H : ℝ) : (Saddle.startBlock M:ℝ)^2 * H^2 / 262144 ≤
      energy d (standard M) f (radius M H) := by
  have z := (cutoffs S (standard_range (big_M S))).2
  have l : standard M ≤ cutoff d := by have := room S.big;omega
  have b := high_floor S hf g (j:=standard M) (by omega)
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  have e := pow_le_pow_left₀ mp.le (show (M:ℝ) ≤ 4*scale d by exact_mod_cast S.scaleUpper) 3
  have k : (M:ℝ)^3/262144 ≤ empirical 1 (cutoff d) f - empirical 1 (standard M) f := by
    linarith only [b,e]
  have t : (M:ℝ)^3 * radius M H ^2 = (Saddle.startBlock M:ℝ)^2 * H^2 := by
    rw [radius,div_pow,mul_pow (M:ℝ),sq_sqrt mp.le]
    field_simp
    ring
  rw [energy_eq l,← t]
  have a : 1 ≤ π := by
    have q := Saddle.alpha_bounds.1
    rw [Saddle.alpha,le_div_iff₀ (by positivity)] at q
    have w : 1 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have v : (radius M H)^2 ≤ (2*π*radius M H)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_left k (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right v (pow_nonneg mp.le 3)]

theorem scale_recovery (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (hf : Profile n f) (g : Sweep.Regular (index u₀) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M))
    (w : rad U ≤ radius M H/16) :
    let R := radius M H
    ((inside R U)ᶜ.card:ℝ)*(Saddle.startBlock M:ℝ)^3*H^2/1048576 ≤
      recovery (index u₀) (standard M) f (offsets R U) (inside R U) := by
  intro R
  have c := top_cut h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have z := (cutoffs S (standard_range (big_M S))).2
  have j : standard M ≤ scale (index u₀) := by omega
  have a : Active R U := active_of_lt pn (w.trans_lt (by change R/16 < R/8;linarith [show 0 < R from c.pos]))
  apply le_trans _ (narrow_recovery S.big g.estimates j c (top_small h S pos size) a)
  have e : (Saddle.startBlock M:ℝ)^2 * H^2 / 262144 ≤ energy (index u₀) (standard M) f R :=
    scale_energy S hf g.estimates H
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ ((inside R U)ᶜ.card:ℝ) * Saddle.startBlock M by positivity)]

theorem ref_bound (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) :
    (N:ℝ)^2/2 ≤ ‖waveSum (replace X I) u‖^2 ∧
    ‖waveSum (replace X I) u‖^2 ≤ (N:ℝ)^2 := by
  have b : ∀ i, |replace X I i| ≤ R := by
    intro i
    unfold replace
    split
    · exact a.size i (by assumption)
    · rw [abs_zero];exact a.pos.le
  have t : 99/100*N ≤ (waveSum (replace X I) u).re := by
    rw [waveSum,Complex.re_sum]
    simp_rw [Complex.exp_ofReal_mul_I_re]
    have s := sum_le_sum (s:=Finset.univ) (fun i _ => (cos_local q v (b i)).1)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at s
    exact s
  have d := t.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  constructor
  · have c := pow_le_pow_left₀ (by positivity) d 2
    linarith only [c,sq_nonneg (N:ℝ)]
  · apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp_rw [Complex.norm_exp_ofReal_mul_I]
    simp

def drift (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) (u : ℝ) :=
  ((Iᶜ.card:ℝ)*(u*R)^2/8 - ∑ i ∈ Iᶜ, loss (u*X i)) / N

theorem one_wave (pn : 0 < N) (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) :
    ‖waveSum X u‖ ≤ exp (drift R X I u / 2) * ‖waveSum (replace X I) u‖ := by
  let B := ‖waveSum (replace X I) u‖^2
  let A := ∑ i ∈ Iᶜ, loss (u*X i)
  let P := (Iᶜ.card:ℝ)*(u*R)^2
  have pa : 0 ≤ A := sum_nonneg fun _ _ => nonneg _
  have pp : 0 ≤ P := by unfold P;positivity
  have b : (N:ℝ)^2/2 ≤ B ∧ B ≤ (N:ℝ)^2 := ref_bound a q v
  have g : N*(67/100*A - 11/400*P) ≤ ∑ i ∈ Iᶜ, gain X I (X i) u := by
    have t := sum_le_sum (s:=Iᶜ) (fun i _ => a.one q v (X i))
    simp only [← Finset.mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at t
    unfold A P
    linarith only [t]
  have d : ‖waveSum X u‖^2 - B ≤ drift R X I u * B := by
    have pn' : 0 < (N:ℝ) := by exact_mod_cast pn
    change _ ≤ (P/8-A)/N*B
    rw [div_mul_eq_mul_div,le_div_iff₀ pn']
    have z : 2*(∑ i ∈ Iᶜ, gain X I (X i) u) ≤ B - ‖waveSum X u‖^2 :=
      square_recovery X I u
    linarith only [mul_le_mul_of_nonneg_right z pn'.le,mul_le_mul_of_nonneg_right g pn'.le,
      mul_le_mul_of_nonneg_left b.1 pp,mul_le_mul_of_nonneg_left b.2 pa,
      mul_nonneg (sq_nonneg (N:ℝ)) pp,mul_nonneg (sq_nonneg (N:ℝ)) pa]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(drift R X I u/2) = drift R X I u by push_cast;ring]
  change _ ≤ _ * B
  linarith only [d,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (drift R X I u))
    (show 0 ≤ B by unfold B;positivity)]

def product (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) :=
  ∏ k ∈ band d J, ‖waveSum X (omegaK k)‖^(f k)

def exponent (d J : ℕ) (f : ℕ → ℕ) (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) :=
  ∑ k ∈ band d J, (f k:ℝ)*(drift R X I (omegaK k)/2)

theorem exponent_eq (d J : ℕ) (f : ℕ → ℕ) (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) :
    exponent d J f R X I =
      ((Iᶜ.card:ℝ)*energy d J f R/8 - ∑ j ∈ Iᶜ, cost d J f (X j))/(2*N) := by
  unfold exponent energy cost drift
  rw [Finset.mul_sum,Finset.sum_div,Finset.sum_comm (s:=Iᶜ),← sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

theorem product_step (pn : 0 < N) (a : Narrow R X I) (s : Small d R)
    (J : ℕ) (f : ℕ → ℕ) :
    product d J f X ≤ exp (exponent d J f R X I) * product d J f (replace X I) := by
  rw [product,exponent,Real.exp_sum,product,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => by positivity) ?_
  intro k hk
  rw [Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (one_wave pn a (freq_nn k) (small_frequency a.pos s hk)) (f k)

theorem exponent_bound (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (h : Cut R) (s : Small d R) (U : T N) :
    exponent d J f R (offsets R U) (inside R U) ≤
      -(((inside R U)ᶜ.card:ℝ)*energy d J f R)/(16*N) := by
  let I := inside R U
  have z (i) (hi : i ∈ Iᶜ) : energy d J f R ≤ 4*cost d J f (offsets R U i) := by
    have y : R < dist (U i) (pivot R U) := by
      by_contra! e
      exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,e⟩)
    apply floor_cost hd g j h.pos s
    · rw [offsets,abs_rel,← dist_eq_norm];exact y.le
    · rw [offsets,abs_rel]
      simpa using (AddCircle.norm_le_half_period 1 (x:=U i - pivot R U) one_ne_zero)
  have t := sum_le_sum z
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum] at t
  rw [exponent_eq]
  calc
    _ ≤ (-((Iᶜ.card:ℝ)*energy d J f R)/8)/(2*N) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold I at *
      linarith only [t]
    _ = _ := by unfold I;ring

theorem top_product (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (hf : Profile n f) (g : Sweep.Regular (index u₀) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M))
    (w : rad U ≤ radius M H/16) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    product (index u₀) (standard M) f X ≤
      exp (-((Iᶜ.card:ℝ) * Saddle.startBlock M * H^2)/4194304) *
      product (index u₀) (standard M) f (replace X I) := by
  intro R I X
  have c : Cut R := top_cut h S pos size
  have s : Small (index u₀) R := top_small h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have pr : 0 < (Saddle.startBlock M:ℝ) := by exact_mod_cast pn
  have a : Active R U := active_of_lt pn (w.trans_lt (by change R/16 < R/8;linarith [c.pos]))
  have z := (cutoffs S (standard_range (big_M S))).2
  have j : standard M ≤ scale (index u₀) := by omega
  apply (product_step pn (of_active c a) s (standard M) f).trans
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
  apply Real.exp_le_exp.mpr
  apply (exponent_bound S.big g.estimates j c s U).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ)<16*Saddle.startBlock M)]
  have e : (Saddle.startBlock M:ℝ)^2 * H^2 / 262144 ≤ energy (index u₀) (standard M) f R :=
    scale_energy S hf g.estimates H
  unfold I
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (inside R U)ᶜ.card)]

def original (d M : ℕ) (f : ℕ → ℕ) (H : ℝ) (U : T (Saddle.startBlock M)) :=
  product d (standard M) f (offsets (radius M H) U)

def reference (d M : ℕ) (f : ℕ → ℕ) (H : ℝ) (U : T (Saddle.startBlock M)) :=
  product d (standard M) f (replace (offsets (radius M H) U) (inside (radius M H) U))

def count (M : ℕ) (H : ℝ) (U : T (Saddle.startBlock M)) :=
  (inside (radius M H) U)ᶜ.card

theorem pay {C P Q : ℝ} (a : 400 ≤ N) {m : ℕ} (p : 1 ≤ m)
    (budget : 4194304*(C+1) ≤ H^2) (q : 0 ≤ Q)
    (loss_bound : P ≤ exp (-((m:ℝ)*N*H^2)/4194304)*Q) :
    10000*(exp (C*N*m)*P) ≤ Q := by
  have t : (400:ℝ) ≤ (m:ℝ)*N := by
    have b : (400:ℝ) ≤ N := by exact_mod_cast a
    exact b.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p))
  have s : (10000:ℝ) ≤ exp ((m:ℝ)*N) := by
    have e : 201 ≤ exp ((m:ℝ)*N/2) := by linarith only [t,Real.add_one_le_exp ((m:ℝ)*N/2)]
    have u := pow_le_pow_left₀ (by norm_num) e 2
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(m*N/2) = (m:ℝ)*N by push_cast;ring] at u
    linarith only [u]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loss_bound
    (exp_pos _).le) (by norm_num : (0:ℝ)≤10000)).trans
  rw [← mul_assoc (exp _),← Real.exp_add,← mul_assoc]
  apply mul_le_of_le_one_left q
  apply (mul_le_mul_of_nonneg_right s (exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left budget (show 0 ≤ (m:ℝ)*N by positivity)]

/-- A comparison of actual integrals in the undeformed top block.
    The measure and the other nonnegative factors may be arbitrary.
    The integrable function on the right retains the pivot replacements. -/
theorem integrated_top (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (hf : Profile n f) (g : Sweep.Regular (index u₀) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) {C : ℝ} (budget : 4194304*(C+1) ≤ H^2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → T (Saddle.startBlock M)) (W : Ω → ℝ)
    (nn : ∀ᵐ y ∂μ, 0 ≤ W y) (narrow : ∀ᵐ y ∂μ, rad (U y) ≤ radius M H/16)
    (out : ∀ᵐ y ∂μ, 1 ≤ count M H (U y))
    (hi : Integrable (fun y => W y * reference (index u₀) M f H (U y)) μ) :
    10000 * (∫ y, W y * (exp (C * Saddle.startBlock M * count M H (U y)) *
      original (index u₀) M f H (U y)) ∂μ) ≤
      ∫ y, W y * reference (index u₀) M f H (U y) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg _ hi
  · filter_upwards [nn,narrow,out] with y p q t
    have r : 0 ≤ reference (index u₀) M f H (U y) := by
      unfold reference product
      exact prod_nonneg fun _ _ => by positivity
    have e := pay (Saddle.first_room h S).1 t budget r (top_product h S hf g pos size _ q)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left e p
  · filter_upwards [nn] with y p
    have z : 0 ≤ original (index u₀) M f H (U y) := by
      unfold original product
      exact prod_nonneg fun _ _ => by positivity
    exact mul_nonneg (by norm_num) (mul_nonneg p (mul_nonneg (exp_pos _).le z))

/-- Complementary estimate when no short arc contains nine tenths. -/
theorem wrap_cost (d J : ℕ) (f : ℕ → ℕ) (x : ℝ) :
    cost d J f (rel (x:UnitAddCircle)) = cost d J f x := by
  have c := cast_rel (x:UnitAddCircle)
  obtain ⟨m,z⟩ := close_iff.mpr (show dist (rel (x:UnitAddCircle):UnitAddCircle)
    (x:UnitAddCircle) ≤ 0 by rw [c,dist_self])
  have w := sub_eq_zero.mp (abs_nonpos_iff.mp z)
  rw [w]
  apply sum_congr rfl
  intro k _
  rw [loss,loss,show omegaK k*(x+m) = omegaK k*x + (↑((k:ℤ)*m):ℝ)*(2*π) by
    unfold omegaK;push_cast;ring,Real.cos_add_int_mul_two_pi]

theorem outside_row (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (p : 0 < R) (s : Small d R) (X : Fin N → ℝ)
    (wide : R < rad (turns X)) (i : Fin N) :
    N * energy d J f R / 40 ≤ ∑ k, cost d J f (X i-X k) := by
  let A := Finset.univ.filter fun k => dist (turns X i) (turns X k) ≤ R
  have few : 10*A.card < 9*N := by
    by_contra! e
    apply (not_le_of_gt wide)
    apply csInf_le (below _)
    refine ⟨p.le,turns X i,A,e,?_⟩
    intro k hk
    rw [dist_comm]
    exact (mem_filter.mp hk).2
  have many : (N:ℝ) ≤ 10*Aᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    exact_mod_cast (by omega : N ≤ 10*(N-A.card))
  have t (k) (hk : k ∈ Aᶜ) : energy d J f R ≤ 4*cost d J f (X i-X k) := by
    rw [← wrap_cost]
    apply floor_cost hd g j p s
    · rw [abs_rel,AddCircle.coe_sub,← dist_eq_norm]
      exact le_of_not_ge (fun e => (mem_compl.mp hk) (mem_filter.mpr ⟨mem_univ _,e⟩))
    · rw [abs_rel]
      simpa using (AddCircle.norm_le_half_period 1 (x:=((X i-X k:ℝ):UnitAddCircle)) one_ne_zero)
  have b := sum_le_sum t
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum] at b
  have e : 0 ≤ energy d J f R := sum_nonneg fun _ _ => by positivity
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun k => cost d J f (X i-X k))
    (Finset.subset_univ Aᶜ) (fun _ _ _ => cost_nn _ _ _ _)
  linarith only [a,b,mul_le_mul_of_nonneg_right many e]

def pairLoss (X : Fin N → ℝ) (u : ℝ) := ∑ i, ∑ j, loss (u*(X i-X j))

theorem pair_exact (X : Fin N → ℝ) (u : ℝ) :
    pairLoss X u = (N:ℝ)^2 - ‖waveSum X u‖^2 := by
  rw [square,pairLoss]
  simp only [loss,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem normalized_wave (pn : 0 < N) (X : Fin N → ℝ) (u : ℝ) :
    ‖waveSum X u‖ ≤ exp (-pairLoss X u / (2*(N:ℝ)^2)) * N := by
  have p : 0 < (N:ℝ) := by exact_mod_cast pn
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-pairLoss X u / (2*(N:ℝ)^2)) =
    -pairLoss X u / (N:ℝ)^2 by push_cast;ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _))
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ)^2 ≠ 0),pair_exact]
  linarith

theorem wide_sum (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (p : 0 < R) (s : Small d R) (X : Fin N → ℝ) (wide : R < rad (turns X)) :
    (N:ℝ)^2 * energy d J f R/40 ≤ ∑ k ∈ band d J, (f k:ℝ)*pairLoss X (omegaK k) := by
  have a := sum_le_sum (s:=Finset.univ) (fun i _ => outside_row hd g j p s X wide i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have e : (∑ i, ∑ l, cost d J f (X i-X l)) =
      ∑ k ∈ band d J, (f k:ℝ)*pairLoss X (omegaK k) := by
    unfold cost pairLoss
    simp_rw [Finset.mul_sum]
    rw [sum_comm (s:=band d J)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [← e]
  linarith only [a]

theorem wide_product (pn : 0 < N) (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (p : 0 < R) (s : Small d R) (X : Fin N → ℝ) (wide : R < rad (turns X)) :
    product d J f X ≤ exp (-energy d J f R / 80) *
      ∏ k ∈ band d J, (N:ℝ)^(f k) := by
  let e (k : ℕ) := (f k:ℝ)*(-pairLoss X (omegaK k)/(2*(N:ℝ)^2))
  have t : ∑ k ∈ band d J, e k ≤ -energy d J f R / 80 := by
    have pos : 0 < (N:ℝ) := by exact_mod_cast pn
    unfold e
    simp_rw [← mul_div_assoc,mul_neg,← Finset.sum_div,Finset.sum_neg_distrib]
    rw [div_le_iff₀ (by positivity)]
    linarith only [wide_sum hd g j p s X wide]
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr t) (by positivity))
  rw [Real.exp_sum,← prod_mul_distrib,product]
  refine prod_le_prod (fun _ _ => by positivity) ?_
  intro k _
  rw [show e k = (f k:ℝ)*(-pairLoss X (omegaK k)/(2*(N:ℝ)^2)) from rfl,
    exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (normalized_wave pn X _) _

theorem top_wide (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (hf : Profile n f) (g : Sweep.Regular (index u₀) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (X : Fin (Saddle.startBlock M) → ℝ)
    (w : radius M H/16 < rad (turns X)) :
    product (index u₀) (standard M) f X ≤
      exp (-((Saddle.startBlock M:ℝ)^2 * H^2)/5368709120) *
      ∏ k ∈ band (index u₀) (standard M), (Saddle.startBlock M:ℝ)^(f k) := by
  have c := top_cut h S (by positivity : 0 < H/16) (by linarith)
  have t := top_small h S (by positivity : 0 < H/16) (by linarith)
  have e : radius M (H/16) = radius M H /16 := by unfold radius;ring
  rw [← e] at w
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have z := (cutoffs S (standard_range (big_M S))).2
  have j : standard M ≤ scale (index u₀) := by omega
  apply (wide_product pn S.big g.estimates j c.pos t X w).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [scale_energy S hf g.estimates (H/16)]

end Outlier

end OPAC038

namespace OPAC038
namespace Perturbed
open Torus Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n t : ℕ} {R H u ε : ℝ} {f : ℕ → ℕ}
variable {X : Fin N → ℝ} {I : Finset (Fin N)}

/-- Perturb both sides, allowing zeros of the actual sum. -/
theorem transfer {A B A' B' : ℂ} {c : ℝ} (lo : -(1:ℝ)/2 ≤ c)
    (size : (N:ℝ)/2 ≤ ‖B‖) (nn : 0 ≤ ε) (small : ε ≤ 1/4)
    (a : ‖A'-A‖ ≤ N*ε) (b : ‖B'-B‖ ≤ N*ε)
    (h : ‖A‖ ≤ exp c * ‖B‖) :
    ‖A'‖ ≤ exp (c+12*ε)*‖B'‖ := by
  have ec : 1/2 ≤ exp c := by linarith only [lo,add_one_le_exp c]
  have e := (norm_sub_norm_le A' A).trans a
  rw [norm_sub_rev] at b
  have v := (norm_sub_norm_le B B').trans b
  have tb : (N:ℝ) ≤ 4*‖B'‖ := by
    linarith only [v,size,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) N)]
  have w := mul_le_mul_of_nonneg_right tb nn
  rw [exp_add,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_one_le_exp _) (norm_nonneg B')) (exp_pos c).le)
  linarith only [e,h,w,mul_le_mul_of_nonneg_left v (exp_pos c).le,
    mul_le_mul_of_nonneg_left w (exp_pos c).le,
    mul_le_mul_of_nonneg_right ec (mul_nonneg nn (norm_nonneg B'))]

theorem drift_floor (pn : 0 < N) (a : Narrow R X I) (u : ℝ) :
    -(1:ℝ)/2 ≤ drift R X I u / 2 := by
  have c : 10*(Iᶜ.card:ℝ) ≤ N := by exact_mod_cast a.card
  have w : ∑ i ∈ Iᶜ, loss (u*X i) ≤ (Iᶜ.card:ℝ)*2 := by
    have b (i) (_ : i ∈ Iᶜ) : loss (u*X i) ≤ 2 := by
      unfold loss;linarith [neg_one_le_cos (u*X i)]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ b
  have p : 0 < (N:ℝ) := by exact_mod_cast pn
  unfold drift
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ p]
  linarith only [w,c,p,show 0 ≤ (Iᶜ.card:ℝ)*(u*R)^2 by positivity]

theorem wave_compare (pn : 0 < N) (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100)
    {A B : ℂ} (nn : 0 ≤ ε) (small : ε ≤ 1/4)
    (ex : ‖A-waveSum X u‖ ≤ N*ε) (ey : ‖B-waveSum (Outlier.replace X I) u‖ ≤ N*ε) :
    ‖A‖ ≤ exp (drift R X I u/2+12*ε)*‖B‖ := by
  apply transfer (drift_floor pn a u) _ nn small ex ey (one_wave pn a q v)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  linarith only [(ref_bound a q v).1,sq_nonneg (N:ℝ)]

/-- A half-depth margin suffices for all subsequent blocks. -/
def tol (M : ℕ) := 1/(M:ℝ)^5

theorem gap (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    {k : ℕ} (hk : standard M < k) :
    6 * Saddle.T M ≤ (k:ℝ)*((M:ℝ)^(-(2:ℝ)/3)/2) := by
  have z := Saddle.large h S
  have e := big_M S
  have m : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have p : 0 < (M:ℝ) := by linarith
  have q : 0 < Saddle.T M := by linarith
  have a := Saddle.scale_power z p
  have b : Saddle.T M ^ 3 ≤ (M:ℝ)^((1:ℝ)/6) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul,← rpow_mul_natCast p.le,show (1:ℝ)/6*↑(2:ℕ)=1/3 by norm_num]
    exact a
  have c : (M:ℝ)^((17:ℝ)/20) ≤ k := ((Nat.floor_lt (by positivity)).mp hk).le
  have d := b.trans (rpow_le_rpow_of_exponent_le m
    (by norm_num : (1:ℝ)/6 ≤ 17/20 + -2/3))
  rw [Real.rpow_add p] at d
  have w := d.trans (mul_le_mul_of_nonneg_right c (by positivity))
  have v : 12 ≤ Saddle.T M ^ 2 := (by norm_num : (12:ℝ) ≤ (10000^3)^2).trans
    (pow_le_pow_left₀ (by norm_num) z 2)
  linarith only [w,mul_le_mul_of_nonneg_right v q.le]

theorem later_decay (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    {k : ℕ} (hk : standard M < k) {b : ℝ} (hb : (M:ℝ)^(-(2:ℝ)/3)/2 ≤ b) :
    exp (-((k:ℝ)*b)) ≤ 1/(M:ℝ)^6 := by
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by have := big_M S;omega)
  have w := (gap h S hk).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k))
  have e := exp_le_exp.mpr (neg_le_neg w)
  rw [exp_neg (6*Saddle.T M),Saddle.T,show (6:ℝ) = ↑(6:ℕ) by norm_num,Real.exp_nat_mul,
    Real.exp_log p,← one_div] at e
  exact e

theorem summed_later (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    {r k : ℕ} (hk : standard M < k) (hr : r ≤ M)
    (Z : Fin r → ℂ)
    (hz : ∀ i, ‖Z i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    ‖∑ i, (Z i)^k‖ ≤ tol M := by
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by have := big_M S;omega)
  have a (i : Fin r) (_ : i ∈ Finset.univ) : ‖Z i ^ k‖ ≤ 1/(M:ℝ)^6 := by
    rw [norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) (hz i) k).trans
    rw [← Real.exp_nat_mul,mul_neg]
    exact later_decay h S hk le_rfl
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ a).trans
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ M by exact_mod_cast hr) (by positivity)).trans
  unfold tol
  exact le_of_eq (by field_simp;ring)

theorem cycle_error (S : Sampling d n M) (g : Estimates d f) (J : ℕ) :
    (∑ k ∈ Outlier.band d J, (f k:ℝ)*(12*tol M)) ≤ 1/(M:ℝ) := by
  have e := big_M S
  have m : (2:ℝ)^24 ≤ M := by exact_mod_cast e
  have p : 0 < (M:ℝ) := by linarith
  have q : (∑ k ∈ Outlier.band d J, (f k:ℝ)) ≤ empirical 1 (cutoff d) f := by
    apply le_trans (b:=∑ k ∈ Ico 1 (cutoff d+1), (f k:ℝ))
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
      intro k hk
      rw [Outlier.band,mem_Ico] at hk
      rw [mem_Ico];omega
    rw [sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel,empirical]
    apply sum_le_sum
    intro i _
    rw [Nat.add_comm 1 i]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by simp))
  have b : (∑ k ∈ Outlier.band d J, (f k:ℝ)) ≤ 12500 * (M:ℝ)^3 := by
    have z := moment_bound S.big g (m:=1) (by decide)
    norm_num at z
    have c := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (scale d))
      (show (scale d:ℝ) ≤ 5*M by exact_mod_cast S.scaleLower) 3
    linarith only [q,z,c,show 0 ≤ (M:ℝ)^3 by positivity]
  rw [← Finset.sum_mul,tol]
  apply (mul_le_mul_of_nonneg_right b (by positivity)).trans
  field_simp
  rw [div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_right m (pow_nonneg p.le 4),pow_nonneg p.le 4]

theorem tol_small (S : Sampling d n M) : tol M ≤ 1/4 := by
  have z : (4:ℝ) ≤ M := by exact_mod_cast (show 4 ≤ M by have := big_M S;omega)
  exact one_div_le_one_div_of_le (by norm_num) (z.trans
    (le_self_pow₀ (by linarith : 1 ≤ (M:ℝ)) (by decide : 5 ≠ 0)))

def pertProduct (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) {r : ℕ} (Z : Fin r → ℂ) :=
  ∏ k ∈ Outlier.band d J, ‖waveSum X (omegaK k) + ∑ i, (Z i)^k‖^(f k)

theorem comparison (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (g : Estimates (index t) f) (pn : 0 < N) (a : Narrow R X I) (s : Small (index t) R)
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (ha : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hb : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    pertProduct (index t) (standard M) f X A ≤
      exp (exponent (index t) (standard M) f R X I + 1/(M:ℝ)) *
      pertProduct (index t) (standard M) f (Outlier.replace X I) B := by
  have b := cycle_error S g (standard M)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (add_le_add_left b (exponent (index t) (standard M) f R X I))) _)
  · rw [exponent,← sum_add_distrib,Real.exp_sum,pertProduct,pertProduct,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro k hk
    have v : standard M < k := (mem_Ico.mp hk).1
    rw [← mul_add,exp_nat_mul,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have nn : 0 ≤ tol M := by unfold tol;positivity
    apply wave_compare pn a (freq_nn _) (small_frequency a.pos s hk) nn (tol_small S)
    · rw [add_sub_cancel_left]
      exact (summed_later h S v hr A ha).trans
        (le_mul_of_one_le_left nn (by exact_mod_cast pn))
    · rw [add_sub_cancel_left]
      exact (summed_later h S v hr B hb).trans
        (le_mul_of_one_le_left nn (by exact_mod_cast pn))
  · unfold pertProduct
    exact prod_nonneg fun _ _ => by positivity

theorem narrow_product (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Sweep.Regular (index t) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (U : T (Saddle.startBlock M))
    (w : rad U ≤ radius M H/16)
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (ha : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hb : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    pertProduct (index t) (standard M) f X A ≤
      exp (-((Iᶜ.card:ℝ) * Saddle.startBlock M * H^2)/4194304 + 1/(M:ℝ)) *
      pertProduct (index t) (standard M) f (Outlier.replace X I) B := by
  intro R I X
  have c : Cut R := top_cut h S pos size
  have s : Small (index t) R := top_small h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have pr : 0 < (Saddle.startBlock M:ℝ) := by exact_mod_cast pn
  have a : Active R U := active_of_lt pn (w.trans_lt (by change R/16 < R/8;linarith [c.pos]))
  have z := (cutoffs S (standard_range (big_M S))).2
  have j : standard M ≤ scale (index t) := by omega
  apply (comparison h S g.estimates pn (of_active c a) s hr A B ha hb).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold pertProduct;exact prod_nonneg fun _ _ => by positivity)
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  apply (exponent_bound S.big g.estimates j c s U).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ)<16*Saddle.startBlock M)]
  have e : (Saddle.startBlock M:ℝ)^2 * H^2 / 262144 ≤ energy (index t) (standard M) f R :=
    scale_energy S hf g.estimates H
  unfold I
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (inside R U)ᶜ.card)]

theorem depth_bound (S : Sampling d n M) {ks : List ℕ} {i : ℕ}
    (hi : i < ks.sum) (later : 1 ≤ Pivot.slot ks i) :
    (M:ℝ)^(-(2:ℝ)/3) ≤ Pivot.depth M ks i := by
  have m : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by have := big_M S;omega)
  exact (Saddle.radii m later (by have := Pivot.slot_le ks i hi;omega)).1

theorem shifted_node (S : Sampling d n M) {ks : List ℕ}
    {r : ℕ} {i : Fin r} (len : ks.sum = r) (later : 1 ≤ Pivot.slot ks i)
    (D : Fin r → T r → ℂ) (U : T r)
    (small : (Deformation.turn * D i U).re ≤ Pivot.depth M ks i / 2) :
    ‖wave (Mollify.shifted D (Pivot.base M ks) U) i 1 U‖ ≤
      exp (-((M:ℝ)^(-(2:ℝ)/3)/2)) := by
  have a := depth_bound S (ks:=ks) (i:=i) (by rw [len];exact i.isLt) later
  simp only [wave,dif_pos i.isLt,zpow_one,Mollify.shifted,Units.val_mul,Units.val_mk0,
    Pivot.base,norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_exp,
    Complex.neg_re,Complex.ofReal_re,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem wide_comparison (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (g : Estimates (index t) f) (pn : 0 < N) (p : 0 < R) (s : Small (index t) R)
    (X : Fin N → ℝ) (wide : R < rad (turns X))
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (ha : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hb : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    pertProduct (index t) (standard M) f X A ≤
      exp (-energy (index t) (standard M) f R/80 + 1/(M:ℝ)) *
      pertProduct (index t) (standard M) f (0:Fin N → ℝ) B := by
  let e (k : ℕ) := (f k:ℝ)*(-pairLoss X (omegaK k)/(2*(N:ℝ)^2))
  have pos : 0 < (N:ℝ) := by exact_mod_cast pn
  have j : standard M ≤ scale (index t) := by
    have := (cutoffs S (standard_range (big_M S))).2;omega
  have z : ∑ k ∈ Outlier.band (index t) (standard M), e k ≤
      -energy (index t) (standard M) f R / 80 := by
    unfold e
    simp_rw [← mul_div_assoc,mul_neg,← Finset.sum_div,Finset.sum_neg_distrib]
    rw [div_le_iff₀ (by positivity)]
    linarith only [wide_sum S.big g j p s X wide]
  have b := cycle_error S g (standard M)
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add z b)) _)
  · rw [← sum_add_distrib,Real.exp_sum,pertProduct,pertProduct,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro k hk
    have v : standard M < k := (mem_Ico.mp hk).1
    unfold e
    rw [← mul_add,exp_nat_mul,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have nn : 0 ≤ tol M := by unfold tol;positivity
    have q : ‖waveSum (0:Fin N → ℝ) (omegaK k)‖ = (N:ℝ) := by simp [waveSum]
    have c : -(1:ℝ)/2 ≤ -pairLoss X (omegaK k)/(2*(N:ℝ)^2) := by
      rw [le_div_iff₀ (by positivity),pair_exact]
      linarith only [sq_nonneg ‖waveSum X (omegaK k)‖]
    apply transfer (N:=N) (A:=waveSum X (omegaK k)) (B:=waveSum (0:Fin N → ℝ) (omegaK k))
      c (by rw [q];linarith) nn (tol_small S)
    · rw [add_sub_cancel_left]
      exact (summed_later h S v hr A ha).trans
        (le_mul_of_one_le_left nn (by exact_mod_cast pn))
    · rw [add_sub_cancel_left]
      exact (summed_later h S v hr B hb).trans
        (le_mul_of_one_le_left nn (by exact_mod_cast pn))
    · rw [q]
      exact normalized_wave pn X _
  · unfold pertProduct
    exact prod_nonneg fun _ _ => by positivity

theorem wide_product (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Sweep.Regular (index t) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (X : Fin (Saddle.startBlock M) → ℝ)
    (w : radius M H/16 < rad (turns X))
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (ha : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hb : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    pertProduct (index t) (standard M) f X A ≤
      exp (-((Saddle.startBlock M:ℝ)^2 * H^2)/5368709120 + 1/(M:ℝ)) *
      pertProduct (index t) (standard M) f (0:Fin (Saddle.startBlock M) → ℝ) B := by
  have c := top_cut h S (by positivity : 0 < H/16) (by linarith)
  have u := top_small h S (by positivity : 0 < H/16) (by linarith)
  have e : radius M (H/16) = radius M H /16 := by unfold radius;ring
  rw [← e] at w
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  apply (wide_comparison h S g.estimates pn c.pos u X w hr A B ha hb).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold pertProduct;exact prod_nonneg fun _ _ => by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [scale_energy S hf g.estimates (H/16)]

end Perturbed

end OPAC038
