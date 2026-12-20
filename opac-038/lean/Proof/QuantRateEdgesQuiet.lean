import QuantRateRestoreBase
import QuantSevereEnergy

/-! A chord absent from the charged cross pairs is short. Its later
endpoint is retained. The earlier endpoint is either retained or outside
the exceptional set at its own (much smaller) scale. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace EdgePayment

theorem normalized_exp (c z : ℂ) (d : ℝ) (hc : ‖c‖ = 1) :
    c * Complex.exp (-(d:ℂ) + z * Complex.I) /
      (‖c * Complex.exp (-(d:ℂ) + z * Complex.I)‖:ℂ) =
      c * Complex.exp ((z.re:ℂ) * Complex.I) := by
  rw [norm_mul,hc,one_mul,Complex.norm_exp,Complex.ofReal_exp,mul_div_assoc,← Complex.exp_sub]
  congr 2
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem kept_chord (U : Fields a R) (w : Widths a f R) (i : Index a)
    (z c : ℂ) (hz : ‖z‖ ≤ R) (hc : ‖c‖ = 1) :
    ‖c * fittedNode f U i z / (‖c * fittedNode f U i z‖:ℂ) - c‖ ≤
      4*R*(fittedSource a f).width i := by
  let u := ((fittedSource a f).width i:ℂ) * (z + Coupled.ext (U.u i) z)
  have hp := w.rad_pos.trans_le (w.rad_le i)
  have h : ‖u‖ ≤ (fittedSource a f).width i * (2*R) := by
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hp.le
    linarith only [hz,w.one,(Coupled.ext_norm (U.u i) z).trans ((norm_le_pi_norm U.u i).trans U.bound)]
  have he : ‖(u.re:ℂ) * Complex.I‖ ≤ (fittedSource a f).width i * (2*R) := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans h
  rw [fittedNode,normalized_exp _ _ _ hc,← mul_sub_one,norm_mul,hc,one_mul]
  exact (Complex.norm_exp_sub_one_le
    (by linarith only [he,w.rad_cap i] : ‖(u.re:ℂ) * Complex.I‖ ≤ 1)).trans
      (by linarith only [he])

end EdgePayment

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def edgeDir (k : Fin (WindowLaw.rank a.row)) : ℂ :=
  (Damping.directions (p.physicalRadius U x) (p.physicalAngle U x) k).val

theorem edgeDir_unit (k : Fin (WindowLaw.rank a.row)) : ‖p.edgeDir U x k‖ = 1 :=
  (Damping.directions (p.physicalRadius U x) (p.physicalAngle U x) k).property

theorem edgeDir_deg (k : Fin (WindowLaw.rank a.row)) :
    Severe.dir p U x k.val = p.edgeDir U x k := by
  rw [Severe.dir,Later.nodes,Severe.idx,dif_pos k.isLt]
  rfl

theorem edgeDir_kept (k : Fin (WindowLaw.rank a.row)) (hk : k ∉ p.deletedPositions U x) :
    ‖p.edgeDir U x k - p.commonPhase U x‖ ≤
      4*R*(fittedSource a f).width (physicalLabel a k).1 := by
  simp only [edgeDir,Damping.directions,p.physical_kept U x k hk,p.saved_node]
  exact EdgePayment.kept_chord U p.safe.widths _ _ _
    ((p.safe.widths.geom U).saved_bound x _ _) (p.phase_unit U x)

include p in
theorem edge_quiet_width (d : Severe.Fit a 1 0)
    (i : Fin a.tail.length) (j : Index a) (hj : j < i.succ) :
    (fittedSource a f).width j ≤ (fittedSource a f).width i.succ ∧
      (fittedSource a f).depth j ≤ (fittedSource a f).width i.succ := by
  change Fin (a.tail.length+1) at j
  induction j using Fin.cases with
  | zero => exact ⟨p.safe.widths.rad_le i.succ,
      (p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i.succ)).le⟩
  | succ j =>
    have h := d.separation i.val i.isLt j.val (Fin.succ_lt_succ_iff.mp hj)
    rw [Severe.d,dif_pos j.isLt,one_mul,Severe.d,dif_pos i.isLt,Severe.σ,dif_pos i.isLt] at h
    rw [depth_later,width_later a f i]
    change laterDepth a j ≤ laterDepth a i * laterSigma a widthJ i at h
    refine ⟨?_,h⟩
    have t := scale_tiny p j j.succ le_rfl
    linarith only [t,h,later_pos a j]

theorem edgeDir_quiet (d : Severe.Fit a 1 0) (i : Fin a.tail.length)
    (k l : Fin (WindowLaw.rank a.row))
    (hk : (physicalLabel a k).1 = i.succ)
    (hl : (physicalLabel a l).1 < i.succ)
    (h : (k,l) ∉ p.livePairs U x) :
    ‖p.edgeDir U x k - p.edgeDir U x l‖ ≤ 8*R*(fittedSource a f).width i.succ := by
  let g := p.safe.widths.geom U
  have sel : k ∈ p.deletedPositions U x ∨ l ∈ p.deletedPositions U x →
      (k,l) ∈ p.selected U x := by
    intro e
    refine mem_filter.mpr ⟨mem_univ _,(show (physicalLabel a l).1 < (physicalLabel a k).1 by rw [hk]; exact hl),?_⟩
    rcases e with b|b
    · exact Or.inl (mem_filter.mp b).2
    · exact Or.inr (mem_filter.mp b).2
  have no : k ∉ p.deletedPositions U x :=
    fun a => h ((p.mem_livePairs U x).mpr ⟨sel (Or.inl a),Or.inl a⟩)
  have e := p.edgeDir_kept U x k no
  rw [hk] at e
  have q : ‖p.edgeDir U x l - p.commonPhase U x‖ ≤
      4*R*(fittedSource a f).width i.succ := by
    have w := p.edge_quiet_width d i _ hl
    by_cases n : l ∈ p.deletedPositions U x
    · have hno : ¬ p.activeEarlier U x l :=
        fun a => h ((p.mem_livePairs U x).mpr ⟨sel (Or.inr n),Or.inr a⟩)
      refine le_trans ?_ (le_mul_of_one_le_left
        (p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i.succ)).le
        (by linarith only [p.safe.widths.one] : 1 ≤ 4*R))
      simp only [activeEarlier,edgeDir_deg] at hno
      split at hno
      · have a₀ := d.cutoff i.val i.isLt
        rw [one_mul,Severe.d,dif_pos i.isLt,Severe.σ,dif_pos i.isLt] at a₀
        rw [width_later]
        exact (le_of_not_gt hno).trans a₀
      · exact (lt_of_not_ge hno).le.trans w.2
    · exact (p.edgeDir_kept U x l n).trans
        (mul_le_mul_of_nonneg_left w.1 (by linarith only [p.safe.widths.one]))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.commonPhase U x) _).trans ?_
  rw [norm_sub_rev (p.commonPhase U x)]
  linarith only [e,q]

#print axioms edgeDir_kept
#print axioms edgeDir_quiet
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
