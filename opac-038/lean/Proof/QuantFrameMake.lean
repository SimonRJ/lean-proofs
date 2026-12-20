import QuantFrameBase

/-! Assemble the high-frequency frame using the actual fitted chart.
All top angles are taken relative to the chosen centre. In the transition
region the top perturbation still uses its original gated centre. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def topShift (i : Fin (N a)) :=
  p.shiftAt U x (first a) (Fin.cast (dim_top a).symm i)

def frameRad (i : Fin (N a)) := -(2*π) * (p.topShift U x i).im
def frameArg (i : Fin (N a)) := (2*π) * (p.topShift U x i).re

theorem frame_radius (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    (p.safe.widths.geom U).D.b = radius a.M (topFactor a f * R) :=
  topTurns_radius hf reg R

theorem frame_motion (hR : 10^15 ≤ R) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) :
    let g := p.safe.widths.geom U
    Moves (g.frameI x) (2*π*radius a.M (topFactor a f * R))
      (p.frameRad U x) (Outlier.replace (p.frameRad U x) (g.frameI x))
      (p.frameArg U x) (Outlier.replace (p.frameArg U x) (g.frameI x)) := by
  intro g
  let I := g.frameI x
  let q := 2*π*radius a.M (topFactor a f * R) / 1000000
  have cp : 0 < 2*π := by positivity
  have small (i : Fin (N a)) : 2*π * ‖p.topShift U x i‖ ≤ q := by
    have b : ‖p.topShift U x i‖ ≤ topTurns a f / 4 :=
      p.shiftAt_bound U x (first a) (Fin.cast (dim_top a).symm i)
    apply (mul_le_mul_of_nonneg_left b cp.le).trans
    unfold q
    rw [← topTurns_radius hf reg R]
    linarith only [mul_le_mul_of_nonneg_left hR (mul_pos cp p.safe.widths.ht).le,
      mul_pos cp p.safe.widths.ht]
  have radB (i) : |p.frameRad U x i| ≤ q := by
    rw [frameRad,abs_mul,abs_neg,abs_of_pos cp]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) cp.le).trans (small i)
  have argB (i) : |p.frameArg U x i| ≤ q := by
    rw [frameArg,abs_mul,abs_of_pos cp]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) cp.le).trans (small i)
  have rep (s : Fin (N a) → ℝ) (hs : ∀ i, |s i| ≤ q) (i) :
      |Outlier.replace s I i| ≤ q := by
    unfold Outlier.replace
    split
    · exact hs i
    · rw [abs_zero]; exact (abs_nonneg _).trans (hs i)
  refine ⟨radB,rep _ radB,argB,rep _ argB,?_,?_,?_⟩
  · intro i hi; rw [Outlier.replace,if_pos hi]
  · intro i hi; rw [Outlier.replace,if_pos hi]
  · intro i hi j hj
    rw [Outlier.replace,Outlier.replace,if_neg (mem_compl.mp hi),if_neg (mem_compl.mp hj)]

def frame (hR : 10^15 ≤ R) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (hx : (p.safe.widths.geom U).FrameRegular x)
    (A B : Fin (tail a) → ℂ)
    (dA : ∀ i, ‖A i‖ ≤ exp (-(3*(a.M:ℝ)^(-(2:ℝ)/3)/4)))
    (dB : ∀ i, ‖B i‖ ≤ exp (-(3*(a.M:ℝ)^(-(2:ℝ)/3)/4))) :
    Frame a.M (topFactor a f * R) (tail a) where
  X := (p.safe.widths.geom U).frameX x
  I := (p.safe.widths.geom U).frameI x
  s := p.frameRad U x
  t := Outlier.replace (p.frameRad U x) ((p.safe.widths.geom U).frameI x)
  a := p.frameArg U x
  b := Outlier.replace (p.frameArg U x) ((p.safe.widths.geom U).frameI x)
  A := A
  B := B
  hr := a.rest
  mv := p.frame_motion U x hR hf reg
  depthA := dA
  depthB := dB
  geometry := by
    let g := p.safe.widths.geom U
    rw [← p.frame_radius U hf reg]
    by_cases n : x (first a) ∈ g.D.narrow
    · exact .inl (g.frame_narrow x hx n)
    · obtain ⟨w,e⟩ := g.frame_wide x hx n
      right
      refine ⟨w,e,?_,?_⟩ <;> funext i <;> rw [e] <;> simp [Outlier.replace]

#print axioms frame_radius
#print axioms frame_motion
#print axioms frame
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

