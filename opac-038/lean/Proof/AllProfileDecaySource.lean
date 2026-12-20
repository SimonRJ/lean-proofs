import AllProfileDecayRadius
import AllProfileDecay

/-! Equation (11) for the block radii used in the all-degree construction.
The second formulation sums over the actual finite source. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.AllScale
open Tilt.ExactDegree Coupled
variable {γ ξ : ℝ}

theorem radial_decay (hγ : 0 < γ) (h1 : γ < 1) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ f, Profile n f → rejected n f = false →
      ∀ i : Fin (B n :: t).length, ∀ j h : ℕ, 1 ≤ j → j ≤ 2 → h ≤ 2 →
      let a := depth n (t.length+1) (i.val+1)
      ∑ k ∈ Icc 1 (lowEnd n), (Tilt.Sweep.cycles f k:ℝ) * (k:ℝ)^j *
        exp (-(k:ℝ)*ξ*a) / (radialSum n t k)^h ≤
        decayConstant ξ * M n / ((before n t i:ℝ)^h * a^j) := by
  filter_upwards [ready hγ h1,radial_lower hγ h1 hξ,decay] with n h l m
  intro t p f hf ok i
  have s : 0 < (before n t i:ℝ) := by exact_mod_cast (valid h p i).1.R_pos
  have e : 1 ≤ i.val+1 := by omega
  exact m f hf ok _ ξ _ (depth_pos h e) (depth_upper h e i.isLt) hξ s (radialSum n t)
    (fun k _ _ => l t p i k)

theorem source_decay (hγ : 0 < γ) (h1 : γ < 1) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) f, Profile n f → rejected n f = false →
      ∀ i : Fin (B n :: t).length, ∀ j h : ℕ, 1 ≤ j → j ≤ 2 → h ≤ 2 →
      let s := source n t row f
      let a := s.depth i.succ
      ∑ k : ↥(active n f), (if s.frequency k ≤ lowEnd n then
        (s.multiplicity k:ℝ) * (s.frequency k:ℝ)^j *
          exp (-(s.frequency k:ℝ)*ξ*a) / (s.aligned k)^h else 0) ≤
        decayConstant ξ * M n / ((s.previous i.succ)^h * a^j) := by
  filter_upwards [radial_decay hγ h1 hξ] with n d
  intro t p row f hf ok i j h u v w s a
  have r : s.previous i.succ = (before n t i:ℝ) := prev n t row f i
  let g := fun k : ℕ => (Tilt.Sweep.cycles f k:ℝ) * (k:ℝ)^j *
    exp (-(k:ℝ)*ξ*a) / (radialSum n t k)^h
  rw [r]
  refine le_trans ?_ (d t p f hf ok i j h u v w)
  change (∑ k : ↥(active n f), if k.val ≤ lowEnd n then g k.val else 0) ≤
    ∑ k ∈ Icc 1 (lowEnd n), g k
  rw [sum_coe_sort (active n f) (fun k => if k ≤ lowEnd n then g k else 0),← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨mem,q⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp mem).1).1,q⟩
  · intro k _ _
    have nn : 0 ≤ radialSum n t k := Finset.sum_nonneg fun _ _ => by positivity
    unfold g
    positivity

#print axioms radial_decay
#print axioms source_decay
end OPAC038.AllScale

