import QuantRateQuietPower
import QuantRateQuietGap
import QuantRateRestoreWeyl

/- Signed angular comparison on a quiet edge. The later endpoint
is retained, hence common to both terms. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

private theorem phase_change (z u v : Chord.Circle) :
    ‖z.val/u.val-z.val/v.val‖ = ‖u.val-v.val‖ := by
  have hu := norm_ne_zero_iff.mp (by rw [u.property]; norm_num : ‖u.val‖ ≠ 0)
  have hv := norm_ne_zero_iff.mp (by rw [v.property]; norm_num : ‖v.val‖ ≠ 0)
  have e : z.val/u.val-z.val/v.val = z.val*(v.val-u.val)/(u.val*v.val) := by
    field_simp
    <;> ring
  rw [e,norm_div,norm_mul,norm_mul,z.property,u.property,v.property,one_mul,one_mul,div_one,
    norm_sub_rev]

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem quiet_angle (e : Formula.Edge a) (he : e ∈ p.quietPairs U x) :
    ‖(Pairs.angle (p.physicalRadius U x) (p.physicalAngle U x) e).val -
      (Pairs.angle (p.savedRadius U x) (0:T (rank a.row)) e).val‖ ≤
        quietScale a f R (physicalLabel a e.2).1 := by
  have t := (p.mem_quietPairs U x).mp he
  have q : (Damping.directions (p.physicalRadius U x) (p.physicalAngle U x) e.1).val =
      (Damping.directions (p.savedRadius U x) (0:T (rank a.row)) e.1).val := by
    simp only [Damping.directions,p.physical_kept U x _ t.2.1]
  simp only [Pairs.angle,Damping.phase,q,phase_change]
  exact p.quiet_endpoint U x e.2 t.2.2

theorem quiet_separation (i : Fin a.tail.length) (l k : NameAt a)
    (hl : l.1 = i.succ) (hk : k.1 < i.succ) :
    let A := p.labelExponent U x l
    let b := p.labelExponent U x k
    let c := p.savedExponent U x k
    laterDepth a i/4 ≤ A-b ∧ laterDepth a i/4 ≤ A-c ∧
      laterDepth a i/4 ≤ A+b ∧ laterDepth a i/4 ≤ A+c := by
  have u : |p.labelExponent U x l - (fittedSource a f).depth l.1| ≤
      (fittedSource a f).width l.1 / 4 := p.exponent_bound U x _ _
  rw [hl,depth_later] at u
  have v : |p.labelExponent U x k - (fittedSource a f).depth k.1| ≤
      (fittedSource a f).width k.1 / 4 := p.exponent_bound U x _ _
  have u' := abs_le.mp (u.trans (scale_tiny p i _ le_rfl))
  have v' := abs_le.mp (v.trans (scale_tiny p i _ hk.le))
  have w' := abs_le.mp ((p.saved_depth_close U x k).trans (scale_tiny p i _ hk.le))
  have y := separation_all a f i _ hk
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [u'.1,v'.1,v'.2,w'.1,w'.2,y.1,y.2,later_pos a i]

theorem quiet_edge (reg : Sweep.Regular (index a.u) a.M f)
    (e : Formula.Edge a) (he : e ∈ p.quietPairs U x)
    (i : Fin a.tail.length) (hi : (physicalLabel a e.1).1 = i.succ) :
    |p.quietCost U x e| * laterDepth a i ≤
      624*quietScale a f R (physicalLabel a e.2).1*Saddle.T a.M^12 := by
  let l := physicalLabel a e.1
  let k := physicalLabel a e.2
  let A := p.labelExponent U x l
  let b := p.labelExponent U x k
  let c := p.savedExponent U x k
  let z := Pairs.angle (p.physicalRadius U x) (p.physicalAngle U x) e
  let w := Pairs.angle (p.savedRadius U x) (0:T (rank a.row)) e
  let η := quietScale a f R k.1
  let d := laterDepth a i
  obtain ⟨sel,keep,_⟩ := (p.mem_quietPairs U x).mp he
  have lt : k.1 < i.succ := (mem_filter.mp sel).2.1.trans_eq hi
  have kep : p.savedExponent U x l = A := by
    exact (sub_eq_zero.mp (p.radialShift_kept U x l
      (fun m => keep (mem_filter.mpr ⟨mem_univ _,m⟩)))).symm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.quiet_separation U x i l k hi lt
  have h : |b-c| ≤ η := p.quiet_radial U x k
  have hz : ‖z.val-w.val‖ ≤ η := p.quiet_angle U x e he
  have gap : |A-b-(A-c)| ≤ η := by rw [show A-b-(A-c) = c-b by ring,abs_sub_comm]; exact h
  have add : |A+b-(A+c)| ≤ η := by rw [show A+b-(A+c) = b-c by ring]; exact h
  have act_ratio : Pairs.ratio (p.physicalRadius U x) (p.physicalAngle U x) e =
      exp (-(A-b)) := by
    change ‖p.physicalNode U x e.1‖ / ‖p.physicalNode U x e.2‖ = _
    rw [p.physicalNode_norm,p.physicalNode_norm,← Real.exp_sub]
    unfold A b l k
    ring_nf
  have sv_ratio : Pairs.ratio (p.savedRadius U x) (0:T (rank a.row)) e =
      exp (-(A-c)) := by
    rw [p.saved_ratio,savedGap,kep]
  have act_prod : Pairs.product (p.physicalRadius U x) (p.physicalAngle U x) e =
      exp (-(A+b)) := by
    change ‖p.physicalNode U x e.1‖ * ‖p.physicalNode U x e.2‖ = _
    rw [p.physicalNode_norm,p.physicalNode_norm,← Real.exp_add,neg_add]
  have sv_prod : Pairs.product (p.savedRadius U x) (0:T (rank a.row)) e =
      exp (-(A+c)) := by
    have q (j : Fin (rank a.row)) : ‖Damping.node (p.savedRadius U x) 0 j‖ =
        exp (-p.savedExponent U x (physicalLabel a j)) := by
      rw [p.saved_node,savedPhysicalNode,norm_mul,p.phase_unit,one_mul]
      exact p.replaced_norm U x (physicalLabel a j)
    rw [Pairs.product,q,q,←Real.exp_add,kep,neg_add]
  have v : |p.actualWeyl U x e-p.savedWeyl U x e| * d ≤ 24*η := by
    rw [actualWeyl,savedWeyl,act_ratio,sv_ratio]
    exact Quiet.weyl_change (later_pos a i) ((laterDepth_bounds a i).2.trans (by norm_num))
      h₁ h₂ gap z w hz
  have bnd : |p.savedTotal U x e-p.actualTotal U x e| * d ≤ 600*η*Saddle.T a.M^12 := by
    rw [abs_sub_comm,actualTotal,savedTotal,Pairs.total,Pairs.total,act_prod,sv_prod]
    simpa only [Sweep.deficit,term,p.saved_power_norm] using
      p.quiet_deficit U x reg i h₃ h₄ add z w hz
  have t := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [a.large] :
    1 ≤ Saddle.T a.M) (n:=12)) ((abs_nonneg _).trans h)
  change |p.quietCost U x e| * d ≤ 624*η*Saddle.T a.M^12
  rw [quietCost,add_sub_assoc]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (later_pos a i).le).trans ?_
  linarith only [v,bnd,t]

#print axioms quiet_edge
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
