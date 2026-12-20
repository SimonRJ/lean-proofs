import TransportDisk
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Closed analytic constraint in the actual sup norm. -/
noncomputable section
open Filter Topology MeasureTheory Metric
open scoped Classical
namespace OPAC038.Coupled

instance diskCompact (R : ℝ) : CompactSpace (↥(closedBall (0:ℂ) (16*R))) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

abbrev Disk (R : ℝ) := C(↥(closedBall (0 : ℂ) (16*R)), ℂ)
variable {R : ℝ} {ι : Type} [Fintype ι]

def ext (u : Disk R) (x : ℂ) :=
  if hx : x ∈ closedBall (0 : ℂ) (16*R) then u ⟨x,hx⟩ else 0

theorem ext_apply (u : Disk R) (x : ↥(closedBall (0 : ℂ) (16*R))) :
    ext u x = u x := by simp [ext,x.property]

theorem ext_norm (u : Disk R) (x : ℂ) : ‖ext u x‖ ≤ ‖u‖ := by
  unfold ext
  split
  · exact ContinuousMap.norm_coe_le_norm _ _
  · simp

theorem ext_sub (u v : Disk R) (x : ℂ) : ext (u-v) x = ext u x - ext v x := by
  unfold ext
  split <;> simp

theorem ext_sub_norm (u v : Disk R) (x : ℂ) : ‖ext u x - ext v x‖ ≤ ‖u-v‖ := by
  rw [← ext_sub]
  exact ext_norm _ _

theorem ext_zero : ext (0 : Disk R) = fun _ => 0 := by
  funext x
  unfold ext
  split <;> simp

theorem ext_cont (u : Disk R) : ContinuousOn (ext u) (closedBall 0 (16*R)) := by
  rw [continuousOn_iff_continuous_restrict]
  have h : (closedBall (0:ℂ) (16*R)).restrict (ext u) = u := funext (ext_apply u)
  rw [h]
  exact u.continuous

def pack (R : ℝ) (g : ℂ → ℂ) : Disk R := by
  classical
  exact if h : ContinuousOn g (closedBall 0 (16*R)) then
    ⟨_,h.restrict⟩ else 0

theorem pack_apply {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 (16*R)))
    (x : ↥(closedBall (0 : ℂ) (16*R))) : pack R g x = g x := by
  rw [pack,dif_pos hg.continuousOn_ball]; rfl

theorem ext_pack {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 (16*R)))
    {x : ℂ} (hx : ‖x‖ ≤ 16*R) : ext (pack R g) x = g x := by
  have h : x ∈ closedBall (0:ℂ) (16*R) := by simpa [mem_closedBall] using hx
  rw [ext,dif_pos h]
  exact pack_apply hg ⟨x,h⟩

def analyticSet (ι : Type) (R : ℝ) : Set (ι → Disk R) :=
  {u | ∀ l, DiffContOnCl ℂ (ext (u l)) (ball 0 (16*R))}

theorem pack_holo {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 (16*R))) :
    DiffContOnCl ℂ (ext (pack R g)) (ball 0 (16*R)) := by
  refine DiffContOnCl.mk_ball ?_ (ext_cont _)
  apply hg.differentiableOn.congr
  intro x hx
  exact ext_pack hg (by simpa [mem_closedBall] using ball_subset_closedBall hx)

theorem zero_analytic (ι : Type) (R : ℝ) : 0 ∈ analyticSet ι R := by
  intro l
  rw [Pi.zero_apply,ext_zero]
  exact diffContOnCl_const

theorem analytic_closed (ι : Type) [Fintype ι] (R : ℝ) :
    IsClosed (analyticSet ι R) := by
  apply IsSeqClosed.isClosed
  intro x u hx hu l
  refine DiffContOnCl.mk_ball ?_ (ext_cont _)
  have t : TendstoUniformlyOn (fun n => ext (x n l)) (ext (u l)) atTop
      (ball (0:ℂ) (16*R)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
    intro z _
    rw [dist_comm,dist_eq_norm]
    rw [dist_eq_norm] at hn
    exact ((ext_sub_norm _ _ _).trans (norm_le_pi_norm (x n - u) l)).trans_lt hn
  exact t.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n => (hx n l).differentiableOn)) isOpen_ball

#print axioms analytic_closed
#print axioms pack_holo
end OPAC038.Coupled
