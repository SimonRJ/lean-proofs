import AllScaleLadder
import AllScaleSpacing
import AllScaleCap

/-! Exact integer rows with Section 2's multiplicities and rounded
saddle heights, for every sufficiently large n and fixed 0 < γ < 1. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

theorem build (h : Ready γ n) :
    ∃ row, Constructed γ n row ∧ Valid n row ∧ row.getLast? = some 1 := by
  obtain ⟨t,g⟩ := finish h (show 0 < N n + B n by unfold N;positivity)
  have a := initial_step h
  obtain ⟨sorted,last⟩ := ladder h (spacing h g) a
    (l:=1) le_rfl (show 1+t.length ≤ t.length+1 by omega) g
  have hn : 1 < Hfirst n t := (rounded h a le_rfl (by omega : 1 ≤ t.length+1)).1
  obtain ⟨x,y,lo,hi,_,ok,_⟩ := Fit.layout (exponent n) (B n) n (Hfirst n t)
    (B_bounds h).1 (expand (rest n t)) sorted hn last (room h a g last)
  exact ⟨_,⟨h.start,t,g,x,y,lo,hi,rfl,ok.1⟩,ok,List.getLast?_concat⟩

theorem rows (γ : ℝ) (hγ : 0 < γ) (h1 : γ < 1) :
    ∃ row : ℕ → List ℕ,
      (∀ᶠ n in atTop, Constructed γ n (row n) ∧ Valid n (row n) ∧ (row n).getLast? = some 1) ∧
      Tendsto (fun n => (rank (row n):ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ/alpha)) := by
  classical
  let row (n : ℕ) := if h : Ready γ n then Classical.choose (build h) else []
  have q : ∀ᶠ n in atTop, Constructed γ n (row n) ∧ Valid n (row n) ∧ (row n).getLast? = some 1 := by
    filter_upwards [ready hγ h1] with n h
    rw [show row n = _ from dif_pos h]
    exact Classical.choose_spec (build h)
  exact ⟨row,q,rank_asymptotic hγ h1 (q.mono fun _ a => a.1)⟩

#print axioms build
#print axioms rows
end OPAC038.AllScale
