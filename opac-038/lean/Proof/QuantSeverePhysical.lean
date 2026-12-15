import QuantSevereNodes
import ShiftFar

/-! First-failure estimate in the actual physical coordinates, including
the small real motions of both the first and the later labels. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Severe
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Later Clipped
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R K : ℝ}

theorem chord_up (t : ℝ) : ‖(Outlier.unit t).val-1‖ ≤ 32*|t| := by
  rw [norm_sub_rev,Outlier.unit]
  simp only
  refine (Shift.chord_exp _ (by simp)).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < 2*π)]
  linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg t)]

theorem chord_down (x : UnitAddCircle) (w : ℝ) :
    4*|rel x| - 32*|w| ≤ ‖(Outlier.unit (rel x+w)).val-1‖ := by
  have h : |rel x| ≤ 1/2 := by
    rw [abs_rel]
    simpa using (AddCircle.norm_le_half_period 1 (x:=x) one_ne_zero)
  have e : (Outlier.unit (rel x+w)).val = (Outlier.unit (rel x)).val*(Outlier.unit w).val := by
    simp only [Outlier.unit,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have s := norm_sub_le ((Outlier.unit (rel x+w)).val - 1)
    ((Outlier.unit (rel x)).val * ((Outlier.unit w).val-1))
  rw [norm_mul,(Outlier.unit (rel x)).property,one_mul,e,
     show (Outlier.unit (rel x)).val*(Outlier.unit w).val - 1 -
       (Outlier.unit (rel x)).val*((Outlier.unit w).val-1) =
       (Outlier.unit (rel x)).val-1 by ring] at s
  rw [e]
  linarith only [s, Shift.chord_lower h,chord_up w]

theorem later_chords {d σ t w : ℝ} (hR : 10^6 ≤ R) (dt : 0 < d) (tp : 0 < t)
    (width : 2*π*t = d*σ) (hw : |w| ≤ t/4) (small : σ < 1/(64*R))
    (x : UnitAddCircle) :
    (¬ |rel x| < t*R → 2*(R/100*(d*σ)) ≤ ‖(Outlier.unit (rel x+w)).val-1‖) ∧
    (|rel x| < t*R → ‖(Outlier.unit (rel x+w)).val-1‖ < d) := by
  constructor
  · intro h
    rw [←width]
    apply le_trans _ (chord_down x w)
    have rp : 0 < R := by linarith
    linarith only [tp,hw,le_of_not_gt h,mul_le_mul_of_nonneg_right hR tp.le,
      mul_le_mul_of_nonneg_right Real.pi_le_four (mul_pos rp tp).le]
  · intro h
    have rp : 0 < R := by linarith
    have g := (lt_div_iff₀ (by positivity : 0 < 64*R)).mp small
    apply lt_of_le_of_lt (chord_up _) _
    have d1 : t ≤ d*σ := by
      rw [←width]
      linarith only [tp,mul_le_mul_of_nonneg_right Real.two_le_pi tp.le]
    linarith only [mul_lt_mul_of_pos_left g dt, mul_le_mul_of_nonneg_right hR tp.le,
      tp,abs_add_le (rel x) w, hw, h,mul_le_mul_of_nonneg_right d1 rp.le]

theorem near_top_limit (R : ℝ) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      32*(1+512*(R+1)) ≤ (a.M:ℝ)^((1:ℝ)/10) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((32*(1+512*(R+1)))^10)
  refine ⟨m,?_⟩
  intro a am
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show (1:ℝ)/10 * ↑(10:ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact hm.le.trans (by exact_mod_cast am)

theorem far_physical (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (scale : 32*(1+512*(R+1)) ≤ (a.M:ℝ)^((1:ℝ)/10)) :
    let g := p.safe.widths.geom U
    (far a (dir p U x) (centre g x)).card ≤
      (Shift.farSet a.M (g.frameX x) (g.frameI x)).card := by
  intro g
  apply le_trans _ (card_image_le (f:=Fin.val))
  apply card_le_card
  intro k hk
  obtain ⟨kp,hh⟩ := mem_filter.mp hk
  let i : Fin (N a) := ⟨k,mem_range.mp kp⟩
  refine mem_image.mpr ⟨i,?_,rfl⟩
  have mp : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  have tp := p.safe.widths.ht
  have rp := p.safe.widths.one
  have s := (topTurns_bounds hf reg).2.2
  have w : |(p.topShift U x i).re| ≤ topTurns a f/4 :=
    (Complex.abs_re_le_norm _).trans (p.shiftAt_bound U x (first a) _)
  have too : 1/(a.M:ℝ) + topTurns a f * R < |g.frameX x i| := by
    by_contra! h
    have c := (dir_top p U x i)
    change (a.M:ℝ)^(-(9:ℝ)/10) < ‖dir p U x i.val - centre g x‖ at hh
    rw [c] at hh
    have bound : 32 * |g.frameX x i + (p.topShift U x i).re| ≤
        32 * (1+512*(R+1))/(a.M:ℝ) := by
      have rt : 0 ≤ R := by linarith
      have z := mul_le_mul_of_nonneg_right s rt
      rw [div_mul_eq_mul_div] at z
      rw [show 32*(1+512*(R+1))/(a.M:ℝ) =
        32*(1/(a.M:ℝ)+(512*R)/(a.M:ℝ)+512/(a.M:ℝ)) by ring]
      linarith only [abs_add_le (g.frameX x i) (p.topShift U x i).re,w,h,z,s,tp]
    have b : (a.M:ℝ)^((1:ℝ)/10)/(a.M:ℝ) = (a.M:ℝ)^(-(9:ℝ)/10) := by
      rw [← Real.rpow_sub_one mp.ne']
      norm_num
    exact (not_lt_of_ge ((chord_up _).trans (bound.trans
      ((div_le_div_of_nonneg_right scale mp.le).trans_eq b)))) hh
  rw [Shift.farSet,mem_filter,mem_compl]
  refine ⟨?_,by linarith only [too,mul_pos tp (by linarith only [rp] : 0 < R)]⟩
  intro hi
  have q := ((g.frame_mem x i).mp hi).2
  rw [g.db] at q
  rw [Geometry.frameX,Input.relative,abs_rel,← dist_eq_norm] at too
  change _ < topTurns a f * R at q
  linarith only [too,q,show 0 < 1/(a.M:ℝ) by positivity]

theorem physical (hR : 10^6 ≤ R) (hK : 0 ≤ K) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R)
      (U : Fields a R) (x : Circles a),
      let g := p.safe.widths.geom U
      let z := dir p U x
      let P := centre g x
      let b := labels a (g.deleted x)
      (R/100)^2/4 * budget (n a) b a.tail.length +
        (K*step a.M*√(a.M:ℝ))*(((far a z P).card:ℝ)+count (severe a z P) a.tail.length) ≤
        Later.total (N a) (n a) (angular (N a) (n a) a.M (d a) z) b a.tail.length +
          ((a.M:ℝ)/8)/(N a)*(Shift.farSet a.M (g.frameX x) (g.frameI x)).card := by
  have rp : 0 < R := by linarith
  obtain ⟨m₁,h₁⟩ := fitted_severe hR hK
  obtain ⟨m₂,h₂⟩ := laterSigma_small (by positivity : 0 < 1/(64*R))
  obtain ⟨m₃,h₃⟩ := near_top_limit R
  refine ⟨m₁+m₂+m₃,?_⟩
  intro a am f hf reg p U x g z P b
  have leaf (i : Fin a.tail.length) (v : Fin (a.tail.get i)) :
      let j := laterBefore a i + v.val
      (j ∈ b i.val → 2*(R/100*(d a i.val*σ a i.val)) ≤ ‖z j - P‖) ∧
      (j ∉ b i.val → ‖z j - P‖ < d a i.val) := by
    intro j
    let u := Fin.cast (suffix_size a i).symm v
    let w := p.shiftAt U x i.succ u
    have t := (p.safe.widths.later i).2.1
    have ht : 2*π*laterTurns a widthJ i = laterDepth a i * laterSigma a widthJ i := by
      rw [laterTurns,mul_div_cancel₀ _ (by positivity)]
    have hw : |w.re| ≤ laterTurns a widthJ i / 4 := by
      have y := p.shiftAt_bound U x i.succ u
      rw [turnsAt_later] at y
      exact (Complex.abs_re_le_norm _).trans y
    have q := later_chords hR (later_pos a i) t ht hw (h₂ a (by omega) i) (x i.succ u)
    have e : j ∉ b i.val ↔ |rel (x i.succ u)| < laterTurns a widthJ i * R :=
      slot_kept g x i v
    have c : ‖z j - P‖ = ‖(Outlier.unit (rel (x i.succ u) + w.re)).val - 1‖ :=
      dir_later p U x i v
    rw [c,d,dif_pos i.isLt,σ,dif_pos i.isLt]
    exact ⟨fun hj => q.1 (fun ht => e.mpr ht hj),fun hj => q.2 (e.mp hj)⟩
  have loc : ∀ l < a.tail.length, b l ⊆ block a l := fun _ _ => filter_subset _ _
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (far_physical p U x hf reg (h₃ a (by omega))))
      (by positivity : 0 ≤ ((a.M:ℝ)/8)/(N a))))
  refine h₁ a (by omega) z P b loc ?_ ?_
  · intro l hl j hj
    obtain ⟨v,rfl⟩ := (block_iff ⟨l,hl⟩ j).mp (loc l hl hj)
    exact (leaf ⟨l,hl⟩ v).1 hj
  · intro l hl j hj ne
    obtain ⟨v,rfl⟩ := (block_iff ⟨l,hl⟩ j).mp hj
    exact (leaf ⟨l,hl⟩ v).2 ne

#print axioms far_physical
#print axioms physical
end OPAC038.Torus.Iterated.Fitted.Outside.Severe

