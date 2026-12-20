import QuantSeverePhysical
import QuantAngularProduct

/-! Embed the exceptional-later labels into the selected angular pairs.
Only the natural order of the fitted blocks and actual physical labels
are used. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Severe
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Later Clipped
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def depthExp (a : Sample) (k : Index a) :=
  -(2:ℝ)/3 + (k.val:ℝ)/(3*((a.tail.length:ℝ)+1))

theorem depthExp_eq (a : Sample) (f : ℕ → ℕ) (k : Index a)
    (hk : k ≠ first a) :
    (a.M:ℝ)^(depthExp a k) = (fittedSource a f).depth k := by
  change Fin (a.tail.length+1) at k
  induction k using Fin.cases with
  | zero => exact False.elim (hk rfl)
  | succ i =>
    rw [depth_later,laterDepth,Saddle.delta,if_neg (Nat.succ_ne_zero i.val)]
    rfl

theorem earlier_index (i : Fin a.tail.length) {j : ℕ}
    (hj : j < prior (N a) (n a) i.val) :
    (physicalLabel a (idx a j)).1 < i.succ := by
  rcases Later.locate hj with top|⟨k,hk,hl,hu⟩
  · let v : Fin (N a) := ⟨j,top⟩
    rw [show idx a j = _ from left_index v, physicalLabel_left]
    exact Nat.zero_lt_succ _
  · let u : Fin a.tail.length := ⟨k,hk.trans i.isLt⟩
    obtain ⟨v,rfl⟩ := (block_iff u j).mp (mem_Ico.mpr ⟨hl,hu⟩)
    rw [slot_label]
    exact Fin.succ_lt_succ_iff.mpr hk

theorem subenergy (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) :
    let g := p.safe.widths.geom U
    Later.total (N a) (n a) (angular (N a) (n a) a.M (d a) (dir p U x))
        (labels a (g.deleted x)) a.tail.length / 10^16 ≤
      ∑ e ∈ p.selected U x, p.angularGain U x e := by
  intro g
  let A := fun e : Pairs.Edge (rank a.row) => depthExp a (physicalLabel a e.1).1
  let B := fun e : Pairs.Edge (rank a.row) => earlierCount a (physicalLabel a e.1).1
  refine (Later.subenergy (p.physicalRadius U x) (p.physicalAngle U x)
    (b:=labels a (g.deleted x)) (idx:=idx a) (P:=p.selected U x)
    (a:=A) (R:=B) (M:=a.M) (d:=d a)
    (final_eq a).le (fun _ _ _ hi => mem_Ico.mp (mem_filter.mp hi).1)
    (indexing a) ?_).trans_eq ?_
  · intro l hl k hk j hj
    let i : Fin a.tail.length := ⟨l,hl⟩
    obtain ⟨inb,del⟩ := mem_filter.mp hk
    obtain ⟨v,rfl⟩ := (block_iff i k).mp inb
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_,Or.inl del⟩,?_,?_⟩
    · dsimp only
      rw [slot_label]
      exact earlier_index i hj
    · dsimp only [A]
      rw [slot_label]
      change (a.M:ℝ)^(depthExp a i.succ) = d a l
      rw [depthExp_eq a f _ (Fin.succ_ne_zero i),depth_later,d,dif_pos hl]
    · dsimp only [B]
      rw [slot_label]
      change earlierCount a i.succ = _
      rw [earlierCount,Fin.cons_succ]
      exact congrArg Nat.cast (prior_eq a i).symm
  · refine sum_congr rfl ?_
    intro e he
    have h : (physicalLabel a e.2).1 < (physicalLabel a e.1).1 := (mem_filter.mp he).2.1
    have ne := ne_of_gt ((first_le a _).trans_lt h)
    unfold A
    rw [depthExp_eq a f _ ne]
    rfl

theorem physical_gain (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
    Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R,
    ∀ U : Fields a R, ∀ x : Circles a,
    let g := p.safe.widths.geom U
    (R/100)^2/4 * Later.budget (n a) (labels a (g.deleted x)) a.tail.length ≤
    10^16 * (∑ e ∈ p.selected U x, p.angularGain U x e) +
      ((a.M:ℝ)/8)/(N a)*(Shift.farSet a.M (g.frameX x) (g.frameI x)).card := by
  obtain ⟨m,H⟩ := physical (show 10^6 ≤ R by linarith) (K:=0) le_rfl
  refine ⟨m,?_⟩
  intro b hm f hf reg p U x
  have h := H b hm f hf reg p U x
  dsimp only at h ⊢
  rw [zero_mul,zero_mul,zero_mul,add_zero] at h
  refine h.trans (add_le_add ?_ le_rfl)
  have q := subenergy p U x
  dsimp only at q
  rw [mul_comm (10^16:ℝ)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 10^16)).mp q

#print axioms subenergy
#print axioms physical_gain
end OPAC038.Torus.Iterated.Fitted.Outside.Severe

