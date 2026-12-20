import ScaledCore

/-!
# Unpacking the compact block product with unit volume factor
The retained first block has one fewer variable. All later labels are
enumerated once, with no change of volume and no extra factorial.
-/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted
open Compact.Slice Shift WindowLaw

section Flat
variable {m j : ℕ} (k : Fin m → ℕ)
abbrev Points := (i : Fin m) → Fin (k i) → ℝ
abbrev Key := Σ i : Fin m, Fin (k i)

def flatten (e : Fin j ≃ Key k) : Points k ≃ᵐ (Fin j → ℝ) where
  toFun x b := x (e b).1 (e b).2
  invFun y i h := y (e.symm ⟨i,h⟩)
  left_inv x := by
    funext i h
    change (fun b : Key k => x b.1 b.2) (e (e.symm ⟨i,h⟩)) = _
    rw [e.apply_symm_apply]
  right_inv y := by funext b; simp
  measurable_toFun := by
    change Measurable (fun x : Points k => fun b : Fin j => x (e b).1 (e b).2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun y : Fin j → ℝ => fun (i : Fin m) (h : Fin (k i)) => y (e.symm ⟨i,h⟩))
    fun_prop

theorem flatten_volume (e : Fin j ≃ Key k) : MeasurePreserving (flatten k e) := by
  refine ⟨(flatten k e).measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  let v := fun (i : Fin m) (a : Fin (k i)) => s (e.symm ⟨i,a⟩)
  have h : (flatten k e) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (v i)) := by
    ext x
    constructor
    · intro u i _ a _
      have p := u (e.symm ⟨i,a⟩) (Set.mem_univ _)
      change (fun b : Key k => x b.1 b.2) (e (e.symm ⟨i,a⟩)) ∈ s (e.symm ⟨i,a⟩) at p
      rw [e.apply_symm_apply] at p
      exact p
    · intro u b _
      have p := u (e b).1 (Set.mem_univ _) (e b).2 (Set.mem_univ _)
      change x (e b).1 (e b).2 ∈ s (e.symm (e b)) at p
      rw [e.symm_apply_apply] at p
      exact p
  rw [Measure.map_apply (flatten k e).measurable (MeasurableSet.univ_pi hs),h,volume_pi_pi]
  simp_rw [volume_pi_pi]
  have p := e.symm.prod_comp (fun b => volume (s b))
  rw [Fintype.prod_sigma] at p
  exact p

theorem flatten_box (e : Fin j ≃ Key k) (L : ℝ) (x : Points k) :
    flatten k e x ∈ cube j L ↔ ∀ i, x i ∈ cube (k i) L := by
  simp only [cube_iff]
  constructor
  · intro h i a
    have p := h (e.symm ⟨i,a⟩)
    change |(fun b : Key k => x b.1 b.2) (e (e.symm ⟨i,a⟩))| ≤ L at p
    rw [e.apply_symm_apply] at p
    exact p
  · intro h b
    exact h (e b).1 (e b).2

end Flat

variable (a : Sample)
abbrev laterDim (i : Fin a.tail.length) := dim a i.succ
theorem later_count : Fintype.card (Key (laterDim a)) = tail a := by
  have e (i : Fin a.tail.length) : laterDim a i = a.tail.get i := by
    have ne : i.succ ≠ first a := Fin.succ_ne_zero _
    rw [laterDim,dim,if_neg ne,Nat.sub_zero]
    rfl
  simp only [Key,Fintype.card_sigma,Fintype.card_fin,e]
  rw [← List.sum_ofFn,List.ofFn_get]
  have l : N a + a.tail.sum = rank a.row := a.len
  unfold tail
  omega

def ordering := (Fintype.equivFinOfCardEq (later_count a)).symm

def splitBlocks : Product a ≃ᵐ (Coord a (first a) × Points (laterDim a)) :=
  MeasurableEquiv.piFinSuccAbove (fun i : Fin (a.tail.length+1) => Coord a i) 0

theorem splitBlocks_volume : MeasurePreserving (splitBlocks a) :=
  volume_preserving_piFinSuccAbove (fun i : Fin (a.tail.length+1) => Coord a i) 0

theorem splitBlocks_apply (x : Product a) :
    splitBlocks a x = (x (first a),fun i : Fin a.tail.length => x i.succ) := by
  simp [splitBlocks,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Fin.zero_succAbove]
  rfl

def coords (e : Fin (tail a) ≃ Key (laterDim a)) :=
  (splitBlocks a).trans ((MeasurableEquiv.refl _).prodCongr (flatten (laterDim a) e))

theorem coords_volume (e : Fin (tail a) ≃ Key (laterDim a)) :
    MeasurePreserving (coords a e) :=
  ((MeasurePreserving.id (volume : Measure (Coord a (first a)))).prod
    (flatten_volume (laterDim a) e)).comp (splitBlocks_volume a)

theorem coords_region (e : Fin (tail a) ≃ Key (laterDim a))
    (A : Set (Coord a (first a))) (L : ℝ) :
    coords a e ⁻¹' (A ×ˢ cube (tail a) L) = region a A L := by
  ext x
  change ((splitBlocks a x).1 ∈ A ∧
    flatten (laterDim a) e (splitBlocks a x).2 ∈ cube (tail a) L) ↔ _
  rw [splitBlocks_apply,flatten_box]
  have h0 : blockRegion a A L (first a) = A := by simp [blockRegion]
  have h1 (i : Fin a.tail.length) : blockRegion a A L i.succ = cube (laterDim a i) L :=
    dif_neg (Fin.succ_ne_zero i)
  constructor
  · intro h
    intro i _
    induction i using Fin.cases with
    | zero =>
      change x (first a) ∈ blockRegion a A L (first a)
      rw [h0]
      exact h.1
    | succ i => rw [h1]; exact h.2 i
  · intro h
    constructor
    · rw [← h0]; exact h _ (Set.mem_univ _)
    · intro i; rw [← h1]; exact h _ (Set.mem_univ _)

theorem coords_integral (e : Fin (tail a) ≃ Key (laterDim a))
    (A : Set (Coord a (first a))) (L : ℝ)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : Product a → G) (hg : IntegrableOn g (region a A L)) :
    (∫ y in cube (tail a) L, ∫ x in A, g ((coords a e).symm (x,y))) =
      ∫ z in region a A L, g z := by
  let p := coords a e
  let f := g ∘ p.symm
  have ef : f ∘ p = g := by funext z; simp [f]
  have h := coords_volume a e
  have hi : IntegrableOn f (A ×ˢ cube (tail a) L) := by
    apply (h.integrableOn_comp_preimage p.measurableEmbedding).mp
    rw [ef,coords_region]
    exact hg
  have eq := h.setIntegral_preimage_emb p.measurableEmbedding f (A ×ˢ cube (tail a) L)
  rw [coords_region] at eq
  change (∫ z in region a A L, (f ∘ p) z) = _ at eq
  rw [ef] at eq
  rw [eq]
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm f hi]
  <;> rfl

#print axioms coords_integral
#print axioms flatten_volume
#print axioms later_count
#print axioms coords_volume
#print axioms coords_region
end OPAC038.Torus.Iterated.Fitted
