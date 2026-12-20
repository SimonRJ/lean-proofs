import QuantRateRestoreBase

/-! The angular gain budget uses only the live pairs. Every connection
from a deleted later node to an earlier node is live. A free multiple
of the severe and far count is left in the estimate. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Later Clipped
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R K : ℝ}
namespace Severe

theorem live_subenergy (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) :
    let g := p.safe.widths.geom U
    Later.total (N a) (n a) (angular (N a) (n a) a.M (d a) (dir p U x))
        (labels a (g.deleted x)) a.tail.length / 10^16 ≤
      ∑ e ∈ p.livePairs U x, p.angularGain U x e := by
  intro g
  let A := fun e : Pairs.Edge (rank a.row) => depthExp a (physicalLabel a e.1).1
  let B := fun e : Pairs.Edge (rank a.row) => earlierCount a (physicalLabel a e.1).1
  refine (Later.subenergy (p.physicalRadius U x) (p.physicalAngle U x)
    (b:=labels a (g.deleted x)) (idx:=idx a) (P:=p.livePairs U x)
    (a:=A) (R:=B) (M:=a.M) (d:=d a)
    (final_eq a).le (fun _ _ _ hi => mem_Ico.mp (mem_filter.mp hi).1)
    (indexing a) ?_).trans_eq ?_
  · intro l hl k hk j hj
    let i : Fin a.tail.length := ⟨l,hl⟩
    obtain ⟨inb,del⟩ := mem_filter.mp hk
    obtain ⟨v,rfl⟩ := (block_iff i k).mp inb
    refine ⟨(p.mem_livePairs U x).mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,Or.inl del⟩,
      Or.inl (mem_filter.mpr ⟨mem_univ _,del⟩)⟩,?_,?_⟩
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
    have h : (physicalLabel a e.2).1 < (physicalLabel a e.1).1 := (mem_filter.mp (p.live_sub U x he)).2.1
    have ne := ne_of_gt ((first_le a _).trans_lt h)
    unfold A
    rw [depthExp_eq a f _ ne]
    rfl


theorem live_physical (hR : 10^15 ≤ R) (hK : 0 ≤ K) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
    Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R,
    ∀ U : Fields a R, ∀ x : Circles a,
    let g := p.safe.widths.geom U
    (R/100)^2/4 * Later.budget (n a) (labels a (g.deleted x)) a.tail.length ≤
    10^16 * (p.liveGain U x - 2*(K*step a.M*√(a.M:ℝ)*p.liveCount U x)) +
      ((a.M:ℝ)/8)/(N a)*(p.distant U x:ℝ) := by
  obtain ⟨m,H⟩ := physical (show 10^6 ≤ R by linarith) (K:=2*10^16*K) (by positivity)
  refine ⟨m,?_⟩
  intro b hm f hf reg p U x
  have h := H b hm f hf reg p U x
  have q := (div_le_iff₀ (by norm_num : (0:ℝ)<10^16)).mp (live_subenergy p U x)
  dsimp only [PreparedColumn.liveGain,PreparedColumn.distant,PreparedColumn.liveCount] at h ⊢
  linarith only [h,q]
end Severe

namespace PreparedColumn
def liveReserve (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) (K : ℝ) :=
  K * step a.M * √(a.M:ℝ) * p.liveCount U x

theorem frame_with_reserve (hR : 10^15 ≤ R) (hK : 0 ≤ K) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R,
      ∀ U : Fields a R, ∀ x : Circles a, let g := p.safe.widths.geom U
      pack a x ∈ g.coreᶜ →
      p.frameCost U x - (p.distant U x:ℝ)*a.M/(112589990684262400*N a) - p.liveGain U x ≤
        -(10^9)*Iterated.price (a:=a) (g.deleted x) - p.liveGain U x/2 - p.liveReserve U x K := by
  obtain ⟨m,H⟩ := Severe.live_physical hR hK
  refine ⟨m,?_⟩
  intro b hm f hf reg p U x g he
  have h := g.exterior_price x he
  rw [Severe.price_split] at h ⊢
  have hn : 0 < (N b:ℝ) := by
    have hn := (Saddle.first_room b.h b.S.toSampling).1
    exact_mod_cast (show 0 < Saddle.startBlock b.M by omega)
  have mp : 1 ≤ (b.M:ℝ) := by
    exact_mod_cast (show 1 ≤ b.M by have := big_M b.S.toSampling;omega)
  have k := band_scalar hR mp hn (Nat.cast_nonneg _) (by positivity)
    (by unfold Later.budget;exact sum_nonneg fun _ _ => by positivity) h (H b hm f hf reg p U x)
  unfold frameCost liveReserve
  dsimp only
  unfold g at *
  linarith only [k]

#print axioms Severe.live_subenergy
#print axioms frame_with_reserve
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
