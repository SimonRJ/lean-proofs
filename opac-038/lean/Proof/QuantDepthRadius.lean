import QuantDepthFaces

/-! A small positive threshold for the minimal enclosing arc forces
an exact distance between two labels. This only uses the defining
infimum, without needing a measurable minimizer. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset UnitAddTorus Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace Faces
variable {n : ℕ}

theorem translated {c x : UnitAddCircle} {z y : ℝ}
    (hz : (z:UnitAddCircle) = x-c) (hy : |z-y| ≤ 1/2000) :
    dist x (c + (y:UnitAddCircle)) = |z-y| := by
  have e : x - (c + (y:UnitAddCircle)) = ((z-y:ℝ):UnitAddCircle) := by
    rw [AddCircle.coe_sub,hz]; abel
  rw [dist_eq_norm,e,← abs_rel,fixed_rel_small hy]

theorem radius_witness (hn : 0 < n) (U : T n) {v : ℝ} (h : v ∈ radii U)
    (hv : v ≤ 1/4000) :
    ∃ i j, 2*rad U ≤ dist (U i) (U j) ∧ dist (U i) (U j) ≤ 2*v := by
  obtain ⟨_,c,S,hS,hc⟩ := h
  have ne : S.Nonempty := card_pos.mp (by omega)
  let f := fun i => rel (U i - c)
  have hf (i) (hi : i ∈ S) : |f i| ≤ v := by
    rw [show f i = rel (U i - c) by rfl,abs_rel,← dist_eq_norm]
    exact hc i hi
  obtain ⟨i,hi,low⟩ := Finset.exists_min_image S f ne
  obtain ⟨j,hj,high⟩ := Finset.exists_max_image S f ne
  have w : 0 ≤ f j - f i := sub_nonneg.mpr (low j hj)
  have b : f j - f i ≤ 2*v := by
    linarith only [(abs_le.mp (hf i hi)).1,(abs_le.mp (hf j hj)).2]
  have eq : dist (U j) (U i) = f j - f i := by
    have t := translated (z:=f j) (y:=f i) (x:=U j) (c:=c) (cast_rel _)
      (by rw [abs_of_nonneg w];linarith only [hv,b])
    rw [show (f i : UnitAddCircle) = U i-c from cast_rel _,show c + (U i-c) = U i by abel,
      abs_of_nonneg w] at t
    exact t
  let y := (f i + f j)/2
  have hrad : (f j-f i)/2 ∈ radii U := by
    refine ⟨by positivity,c+(y:UnitAddCircle),S,hS,?_⟩
    intro k hk
    have e : |f k-y| ≤ (f j-f i)/2 := by
      unfold y; rw [abs_le]; constructor <;> linarith only [low k hk,high k hk]
    rw [translated (z:=f k) (cast_rel _) (by linarith only [e,b,hv])]
    exact e
  refine ⟨j,i,?_⟩
  rw [eq]
  exact ⟨by linarith only [show rad U ≤ _ from csInf_le (below U) hrad],b⟩

theorem radius_eq_pair (hn : 0 < n) (U : T n) (hp : 0 < rad U) (ht : rad U ≤ 1/8000) :
    ∃ i j, i ≠ j ∧ dist (U i) (U j) = 2*rad U := by
  let F := fun p : Fin n × Fin n => |dist (U p.1) (U p.2) - 2*rad U|
  let z : Fin n := ⟨0,hn⟩
  obtain ⟨p,_,best⟩ := Finset.exists_min_image univ F ⟨(z,z),mem_univ _⟩
  have h : F p = 0 := by
    by_contra bad
    have hfp := lt_of_le_of_ne (show 0 ≤ F p from abs_nonneg _) (Ne.symm bad)
    have hlt : rad U < min (1/4000) (rad U + F p/4) := by
      rw [lt_min_iff]; constructor <;> linarith only [ht,hfp]
    obtain ⟨v,hv,lv⟩ := exists_lt_of_csInf_lt (exists_radius U) hlt
    obtain ⟨i,j,l,r⟩ := radius_witness hn U hv (lt_min_iff.mp lv).1.le
    have smaller : F (i,j) < F p := by
      change |dist (U i) (U j) - 2*rad U| < F p
      rw [abs_of_nonneg (sub_nonneg.mpr l)]
      linarith only [r,(lt_min_iff.mp lv).2,hfp]
    exact (not_lt_of_ge (best (i,j) (mem_univ _))) smaller
  have e : dist (U p.1) (U p.2) = 2*rad U := sub_eq_zero.mp (abs_eq_zero.mp h)
  refine ⟨p.1,p.2,?_,e⟩
  intro he
  rw [he,dist_self] at e
  linarith only [e,hp]

theorem ae_radius (hn : 0 < n) {b : ℝ} (hp : 0 < b) (ht : b ≤ 1/8000) :
    ∀ᵐ U : T n, rad U ≠ b := by
  have h : ∀ᵐ U : T n, ∀ i j, i ≠ j → dist (U i) (U j) ≠ 2*b := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases ij : i=j
    · exact ae_of_all _ (fun _ he => False.elim (he ij))
    exact (ae_pair_ne i j ij (2*b)).mono fun _ h _ => h
  filter_upwards [h] with U hU
  intro he
  obtain ⟨i,j,ij,eq⟩ := radius_eq_pair hn U (by rw [he]; exact hp) (by rw [he]; exact ht)
  exact hU i j ij (by rw [eq,he])

#print axioms radius_eq_pair
#print axioms ae_radius
end Faces
end OPAC038.Torus.Iterated.Fitted.Outside

