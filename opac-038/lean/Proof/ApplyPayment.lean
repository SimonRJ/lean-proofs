import FittedConstruction
import PhysicalTrace
/-! The regularity test for angular comparison, instantiated at the
actual depth. Changing the trace at powers with zero multiplicity
leaves the exact deficit unchanged, including the singleton. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Arc Comparison Chord
variable {a : Sample} {f : ℕ → ℕ} {t b : ℝ}

theorem band_one (i : Fin a.tail.length) (ht : laterDepth a i ≤ 2*t)
    (hu : t ≤ 3*laterDepth a i/2) {k : ℕ}
    (hk : k ∈ Finset.Ico (2*bandIndex t) (4*bandIndex t)) :
    1 ≤ (k:ℝ) * laterDepth a i := by
  have d := later_pos a i
  have tp : 0 < t := by linarith
  have low : (2:ℝ)*bandIndex t ≤ (k:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
  have h : 1 < ((bandIndex t:ℝ)+1)*t := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one _)
  have dp := (laterDepth_bounds a i).2
  have k1 := mul_le_mul_of_nonneg_right low tp.le
  have k2 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [dp,hu,h,k1,k2]

theorem pay_later (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (i : Fin a.tail.length) (z : Arc.C)
    (ht : laterDepth a i ≤ 2*t) (hu : t ≤ 3*laterDepth a i/2)
    (hsep : 999*t ≤ 1000*b) (hb : b ≤ 2*laterDepth a i)
    (S : ℕ → ℂ) (hr : reference S (standard a.M) (WindowLaw.rank a.row))
    (band : bandTrace S (bandIndex t) (laterBefore a i)) :
    weylLog z (exp (-b)) + surplus z (laterDepth a i) a.M (laterBefore a i) ≤
      deficit z (exp (-t)) f S (standard a.M) := by
  let e := -(2:ℝ)/3 + ((i.val+1:ℕ):ℝ)/(3*((a.tail.length:ℝ)+1))
  have hrange : -(2:ℝ)/3 ≤ e ∧ e ≤ -(1:ℝ)/3 := by
    have d : ((i.val+1:ℕ):ℝ) ≤ a.tail.length := by exact_mod_cast i.isLt
    have g : ((i.val+1:ℕ):ℝ)/(3*((a.tail.length:ℝ)+1)) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [d]
    exact ⟨le_add_of_nonneg_right (by positivity), by unfold e; linarith only [g]⟩
  have de : laterDepth a i = (a.M:ℝ)^e := by
    rw [laterDepth,Saddle.delta,if_neg (by omega : i.val+1 ≠ 0)]
  have hpos : (0:ℝ) < laterBefore a i := by
    exact_mod_cast (laterRank a i).1
  rw [de]
  exact reg.paid _ a.rank_pos bd e t b _ z S hrange.1 hrange.2
    (by rw [← de]; exact ht)
    (by rw [← de]; linarith only [hu,later_pos a i]) hsep
    (by rw [← de]; exact hb) hpos hr band

def atActive (a : Sample) (f : ℕ → ℕ) (S : ℕ → ℂ) (k : ℕ) :=
  if k ∈ powers a f then S k else 1

theorem deficit_atActive (reg : Sweep.Regular (index a.u) a.M f)
    (z : Arc.C) (q : ℝ) (S : ℕ → ℂ) (K : ℕ) :
    deficit z q f (atActive a f S) K = deficit z q f S K := by
  unfold Sweep.deficit
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (j+1) ∈ powers a f
  · simp only [term,atActive,if_pos hj]
  · have hz : Sweep.cycles f (j+1) = 0 := by
      rw [powers_iff reg] at hj
      omega
    simp [term,hz]

variable {R : ℝ}

def nodeSums (f : ℕ → ℕ) (U : Fields a R) (X : NodeList a) (k : ℕ) : ℂ :=
  ∑ i, ∑ v, (fittedNode f U i (X i v))^k

theorem physical_payment (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (p : PreparedColumn a f R) (U : Fields a R)
    (X : NodeList a) (hx : ∀ j v, ‖X j v‖ ≤ R)
    (i : Fin a.tail.length) (z : Arc.C)
    (ht : laterDepth a i ≤ 2*t) (hu : t ≤ 3*laterDepth a i/2)
    (hsep : 999*t ≤ 1000*b) (hb : b ≤ 2*laterDepth a i)
    (glob : ∀ k : ↥(powers a f), (fittedSource a f).aligned k ≤ (WindowLaw.rank a.row:ℝ))
    (localBand : ∀ k : ↥(powers a f), 1 ≤ (k.val:ℝ)*laterDepth a i →
       (fittedSource a f).aligned k ≤ 19/10 * (laterBefore a i:ℝ)) :
    weylLog z (exp (-b)) + surplus z (laterDepth a i) a.M (laterBefore a i) ≤
      Sweep.deficit z (exp (-t)) f (nodeSums f U X) (standard a.M) := by
  let S := nodeSums f U X
  have upper (k : ℕ) (hk : k ∈ powers a f) :
      ‖S k‖ ≤ 101/100*(fittedSource a f).aligned ⟨k,hk⟩ :=
    physical_trace_upper ⟨k,hk⟩ U X hx (p.cost _)
  rw [← deficit_atActive reg]
  apply pay_later reg bd i z ht hu hsep hb
  · intro k _ _
    unfold atActive
    split
    · rename_i hk
      exact ⟨norm_pos_iff.mpr (physical_trace_ne ⟨k,hk⟩ U X hx (p.cost _)),
        (upper k hk).trans (mul_le_mul_of_nonneg_left (glob _) (by norm_num))⟩
    · have hr : (1:ℝ) ≤ WindowLaw.rank a.row := by exact_mod_cast a.rank_pos
      rw [norm_one,ceiling]
      constructor <;> linarith
  · intro k hk
    have he : (1:ℝ) ≤ laterBefore a i := by exact_mod_cast (laterRank a i).1
    unfold atActive
    split
    · rename_i active_k
      have lk := localBand ⟨k,active_k⟩ (band_one i ht hu hk)
      exact (upper k active_k).trans (by linarith only [lk,he])
    · rw [norm_one]
      linarith only [he]

#print axioms physical_payment
#print axioms band_one
#print axioms pay_later
#print axioms deficit_atActive
end OPAC038.Torus.Iterated.Fitted.Outside

