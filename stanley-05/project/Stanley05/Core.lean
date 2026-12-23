import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Stanley's Problem 5: general theory

Simplicial complexes on vertices `0,…,N-1` are given by lists of facets.
Faces are finite sets of vertices; the empty face is a face, so the chain
complex below is the augmented one and "acyclic" means vanishing reduced
homology. Coefficients lie in an arbitrary commutative ring.
-/

namespace Stanley05
open Finset

abbrev Face := Finset ℕ

/-- `F` is a face of the complex with these facets. -/
def IsFace (facets : List Face) (F : Face) : Prop := ∃ G ∈ facets, F ⊆ G

/-- Facets of the link of a vertex `v`. -/
def link (facets : List Face) (v : ℕ) : List Face :=
  (facets.filter (fun G => v ∈ G)).map (fun G => G.erase v)

/-- The sign of the face `F` in the boundary of `F ∪ {v}`. -/
def sgn (F : Face) (v : ℕ) : ℤ := (-1) ^ (F.filter (· < v)).card

section Chains
variable {K : Type*} [CommRing K]

/-- The simplicial boundary of the chain `c`, read at the face `F`:
the coefficient of `F` in `∂ (∑ c(G) G)`. -/
def bd (N : ℕ) (c : Face → K) (F : Face) : K :=
  ∑ v ∈ (range N).filter (· ∉ F), (sgn F v : K) * c (insert v F)

/-- `c` is a chain of the complex: it vanishes off the faces. -/
def Supp (P : Face → Prop) (c : Face → K) : Prop := ∀ F, ¬ P F → c F = 0

end Chains

/-- Every cycle of the augmented chain complex with coefficients in `K` is a
boundary, i.e. all reduced homology groups vanish. -/
def Acyclic (K : Type*) [CommRing K] (N : ℕ) (P : Face → Prop) : Prop :=
  ∀ z : Face → K, Supp P z → (∀ F, P F → bd N z F = 0) →
    ∃ w : Face → K, Supp P w ∧ ∀ F, P F → bd N w F = z F

/-- 2-fold acyclic: the complex and the link of every vertex are acyclic. -/
def TwoFoldAcyclic (K : Type*) [CommRing K] (N : ℕ) (facets : List Face) : Prop :=
  Acyclic K N (IsFace facets) ∧ ∀ v, IsFace facets {v} → Acyclic K N (IsFace (link facets v))

/-- A partition of the faces into Boolean intervals `[F, G]` of rank two. -/
def RankTwoPartition (facets : List Face) (P : List (Face × Face)) : Prop :=
  (∀ I ∈ P, I.1 ⊆ I.2 ∧ I.2.card = I.1.card + 2 ∧ IsFace facets I.2) ∧
  ∀ H, IsFace facets H → P.countP (fun I => decide (I.1 ⊆ H ∧ H ⊆ I.2)) = 1

/-- Stanley's Problem 5 for `k = 2` (Kalai's conjecture): every 2-fold acyclic
complex has a partition into rank-two Boolean intervals whose lower ends form
a subcomplex. -/
def Problem5 (K : Type*) [CommRing K] : Prop :=
  ∀ (N : ℕ) (facets : List Face), (∀ G ∈ facets, G ⊆ range N) →
    TwoFoldAcyclic K N facets →
    ∃ P, RankTwoPartition facets P ∧ ∀ I ∈ P, ∀ F ⊆ I.1, ∃ J ∈ P, J.1 = F

/-! ## ∂∂ = 0 -/

section Algebra
variable {K : Type*} [CommRing K]

theorem sgn_sq (F : Face) (v : ℕ) : (sgn F v : K) * sgn F v = 1 := by
  simp only [sgn]; push_cast; rw [← mul_pow]; norm_num

theorem sgn_insert {F : Face} {v w : ℕ} (hv : v ∉ F) (_hvw : v ≠ w) :
    sgn (insert v F) w = sgn F w * (if v < w then -1 else 1) := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [card_insert_of_not_mem (by simp [hv]), pow_succ]
  · rw [mul_one]

theorem bd_bd (N : ℕ) (c : Face → K) (F : Face) : bd N (bd N c) F = 0 := by
  classical
  set A := (range N).filter (· ∉ F)
  have hA : ∀ v ∈ A, (range N).filter (· ∉ insert v F) = A.erase v := by
    intro v _; ext w; simp [A]; tauto
  let f : ℕ × ℕ → K := fun p =>
    (sgn F p.1 : K) * (sgn F p.2 * (if p.1 < p.2 then -1 else 1)) *
      c (insert p.2 (insert p.1 F))
  have e0 : ∑ p ∈ A.offDiag, f p = ∑ v ∈ A, ∑ w ∈ A.erase v, f (v, w) := by
    rw [Finset.offDiag, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.filter_ne]
  have e1 : bd N (bd N c) F = ∑ p ∈ A.offDiag, f p := by
    rw [e0]
    unfold bd
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hA v hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hvF : v ∉ F := (Finset.mem_filter.mp hv).2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    simp only [f]
    rw [sgn_insert hvF (Ne.symm hwv)]
    push_cast; ring
  rw [e1]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    simp only [f, Prod.fst_swap, Prod.snd_swap, Finset.insert_comm p.1 p.2]
    rcases lt_or_gt_of_ne h3 with h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
  · intro p hp _ hs
    exact (Finset.mem_offDiag.mp hp).2.2 (by
      have := congrArg Prod.fst hs; simp at this; exact this.symm)
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr ⟨h2, h1, Ne.symm h3⟩
  · intro p _; simp

theorem bd_sub_smul (N : ℕ) (c e : Face → K) (a : K) (F : Face) :
    bd N (fun G => c G - a * e G) F = bd N c F - a * bd N e F := by
  simp only [bd, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun _ _ => by ring

theorem bd_add_smul (N : ℕ) (c e : Face → K) (a : K) (F : Face) :
    bd N (fun G => c G + a * e G) F = bd N c F + a * bd N e F := by
  simp only [bd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun _ _ => by ring

/-! ## One elementary collapse preserves acyclicity -/

theorem acyclic_step {N : ℕ} {S : Face → Prop} {σ : Face} {v : ℕ}
    (hv : v < N) (hvσ : v ∉ σ) (hσ : S σ) (hτ : S (insert v σ))
    (hfree : ∀ G, S G → σ ⊆ G → G = σ ∨ G = insert v σ)
    (hmax : ∀ G, S G → insert v σ ⊆ G → G = insert v σ)
    (hbdry : ∀ u ∈ insert v σ, S ((insert v σ).erase u))
    (h : Acyclic K N (fun F => S F ∧ F ≠ σ ∧ F ≠ insert v σ)) :
    Acyclic K N S := by
  classical
  set τ := insert v σ with hτdef
  have hστ : σ ≠ τ := by
    intro e; exact hvσ (e ▸ Finset.mem_insert_self v σ)
  -- the elementary chain of τ
  let eτ : Face → K := fun G => if G = τ then 1 else 0
  set ε : K := (sgn σ v : K)
  -- boundary of a chain supported on S, read at σ, only sees τ
  have at_sigma : ∀ c : Face → K, Supp S c → bd N c σ = ε * c τ := by
    intro c hc
    unfold bd
    rw [Finset.sum_eq_single v]
    · intro u hu huv
      have hu' := Finset.mem_filter.mp hu
      by_cases hs : S (insert u σ)
      · rcases hfree _ hs (Finset.subset_insert _ _) with e | e
        · exact absurd (e ▸ Finset.mem_insert_self u σ) hu'.2
        · have : u ∈ τ := e ▸ Finset.mem_insert_self u σ
          rcases Finset.mem_insert.mp this with h1 | h1
          · exact absurd h1 huv
          · exact absurd h1 hu'.2
      · rw [hc _ hs, mul_zero]
    · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hvσ⟩) hn
  -- boundary of a chain supported on S, read at τ, vanishes
  have at_tau : ∀ c : Face → K, Supp S c → bd N c τ = 0 := by
    intro c hc
    unfold bd
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu' := Finset.mem_filter.mp hu
    have : ¬ S (insert u τ) := by
      intro hs
      have := hmax _ hs (Finset.subset_insert _ _)
      exact hu'.2 (this ▸ Finset.mem_insert_self u τ)
    rw [hc _ this, mul_zero]
  have eτ_supp : Supp S eτ := by
    intro G hG; simp only [eτ]; rw [if_neg]; rintro rfl; exact hG hτ
  -- where ∂ eτ can be nonzero
  have bdeτ_supp : ∀ G, bd N eτ G ≠ 0 → S G ∧ G ≠ τ := by
    intro G hG
    unfold bd at hG
    obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG
    have hu' := Finset.mem_filter.mp hu
    have hins : insert u G = τ := by
      by_contra hc; simp [eτ, hc] at hne
    have hGe : G = τ.erase u := by
      rw [← hins, Finset.erase_insert hu'.2]
    refine ⟨hGe ▸ hbdry u (hins ▸ Finset.mem_insert_self u G), ?_⟩
    intro e; rw [e] at hins
    exact hu'.2 (e ▸ hins ▸ Finset.mem_insert_self u τ)
  have bdeτ_sigma : bd N eτ σ = ε := by
    rw [at_sigma eτ eτ_supp]; simp [eτ]
  have bdeτ_tau : bd N eτ τ = 0 := at_tau eτ eτ_supp
  intro z hz hcyc
  -- the τ-coefficient of a cycle vanishes
  have zτ : z τ = 0 := by
    have := hcyc σ hσ
    rw [at_sigma z hz] at this
    have h2 := congrArg (fun x => ε * x) this
    simp only [mul_zero, ← mul_assoc] at h2
    rwa [sgn_sq, one_mul] at h2
  set a : K := ε * z σ
  let u : Face → K := fun G => z G - a * bd N eτ G
  have hu_supp : Supp (fun F => S F ∧ F ≠ σ ∧ F ≠ τ) u := by
    intro G hG
    simp only [u]
    by_cases hS : S G
    · have : G = σ ∨ G = τ := by
        by_contra hc; push_neg at hc; exact hG ⟨hS, hc⟩
      rcases this with rfl | rfl
      · rw [bdeτ_sigma]; simp only [a]
        rw [mul_assoc, mul_comm (z G), ← mul_assoc, sgn_sq, one_mul, sub_self]
      · rw [zτ, bdeτ_tau, mul_zero, sub_zero]
    · have h1 := hz G hS
      have h2 : bd N eτ G = 0 := by
        by_contra hc; exact hS (bdeτ_supp G hc).1
      rw [h1, h2, mul_zero, sub_zero]
  have hu_cyc : ∀ F, (S F ∧ F ≠ σ ∧ F ≠ τ) → bd N u F = 0 := by
    intro F hF
    simp only [u]
    rw [bd_sub_smul, hcyc F hF.1, bd_bd, mul_zero, sub_zero]
  obtain ⟨w', hw'supp, hw'⟩ := h u hu_supp hu_cyc
  have hw'S : Supp S w' := fun G hG => hw'supp G (fun h => hG h.1)
  have w'τ : w' τ = 0 := hw'supp τ (fun h => h.2.2 rfl)
  refine ⟨fun G => w' G + a * eτ G, ?_, ?_⟩
  · intro G hG; simp only; rw [hw'S G hG, eτ_supp G hG, mul_zero, add_zero]
  · intro F hF
    rw [bd_add_smul]
    by_cases h1 : F = σ
    · subst h1
      have : bd N w' F = 0 := by
        rw [at_sigma w' hw'S, w'τ, mul_zero]
      rw [this, bdeτ_sigma, zero_add]; simp only [a]
      rw [mul_comm, ← mul_assoc, sgn_sq, one_mul]
    · by_cases h2 : F = τ
      · subst h2
        rw [at_tau w' hw'S, bdeτ_tau, zτ]; ring
      · rw [hw' F ⟨hF, h1, h2⟩]; simp only [u]; ring

end Algebra

/-- Acyclicity only depends on the set of faces. -/
theorem acyclic_congr {K : Type*} [CommRing K] {N : ℕ} {P Q : Face → Prop}
    (h : ∀ F, P F ↔ Q F) (hP : Acyclic K N P) : Acyclic K N Q := by
  have : P = Q := funext fun F => propext (h F)
  exact this ▸ hP

/-! ## Faces as sorted lists, for fast checking -/

abbrev LFace := List ℕ

/-- The complex with no faces at all is acyclic. -/
theorem acyclic_nil (K : Type*) [CommRing K] (N : ℕ) :
    Acyclic K N (fun F => ∃ l ∈ ([] : List LFace), l.toFinset = F) := by
  intro z _ _
  exact ⟨0, fun _ _ => rfl, fun F ⟨l, hl, _⟩ => absurd hl List.not_mem_nil⟩


section Lists

theorem toFinset_inj_of_sorted {l₁ l₂ : LFace} (h₁ : l₁.Sorted (· < ·))
    (h₂ : l₂.Sorted (· < ·)) (h : l₁.toFinset = l₂.toFinset) : l₁ = l₂ :=
  List.eq_of_perm_of_sorted
    (List.perm_of_nodup_nodup_toFinset_eq h₁.nodup h₂.nodup h) h₁ h₂

theorem toFinset_subset_iff {l₁ l₂ : LFace} : l₁.toFinset ⊆ l₂.toFinset ↔ l₁ ⊆ l₂ := by
  simp [Finset.subset_iff, List.subset_def]

theorem toFinset_filter_ne (l : LFace) (u : ℕ) :
    (l.filter (fun x => x != u)).toFinset = l.toFinset.erase u := by
  ext x; simp [List.mem_filter, and_comm]

theorem toFinset_ins (v : ℕ) (l : LFace) :
    (l.orderedInsert (· ≤ ·) v).toFinset = insert v l.toFinset := by
  rw [List.toFinset_eq_of_perm _ _ (List.perm_orderedInsert _ v l), List.toFinset_cons]

end Lists

/-- `fs` lists every face exactly as a strictly increasing list. -/
def sortedAll (fs : List LFace) : Bool := fs.all (fun l => decide (l.Sorted (· < ·)))

/-- `l` lies in some facet. -/
def inSomeFacet (gs : List LFace) (l : LFace) : Bool := gs.any (fun g => l.all (g.contains ·))

/-- Every subset of `g` is listed in `fs`. -/
def subsIn (fs : List LFace) (g : LFace) : Bool := g.sublists.all (fs.contains ·)

/-- The face list `fs` agrees with the facet list `gs`. -/
def facesCheck (gs fs : List LFace) : Bool := fs.all (inSomeFacet gs) && gs.all (subsIn fs)

/-- Checking `List.all` in two pieces. -/
theorem all_split {α : Type*} (p : α → Bool) (n : ℕ) (l : List α)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

theorem facesCheck_sound {gs fs : List LFace} (h : facesCheck gs fs = true) :
    ∀ F, (∃ l ∈ fs, l.toFinset = F) ↔ IsFace (gs.map List.toFinset) F := by
  simp only [facesCheck, inSomeFacet, subsIn, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro F
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨g, hg, hsub⟩ := h1 l hl
    refine ⟨g.toFinset, List.mem_map_of_mem hg, toFinset_subset_iff.mpr ?_⟩
    intro x hx; exact hsub x hx
  · rintro ⟨G, hG, hFG⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hG
    refine ⟨g.filter (fun x => decide (x ∈ F)), h2 g hg _ ?_, ?_⟩
    · exact List.mem_sublists.mpr List.filter_sublist
    · ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hx; exact ⟨List.mem_toFinset.mp (hFG hx), hx⟩

/-! ## Checkable collapse sequences -/

/-- A step `(σ, v)` collapses `σ` into `τ = σ ∪ {v}`. `validTo` checks that every
step is an elementary collapse and that exactly `target` is left at the end. -/
def validTo (N : ℕ) (target : List LFace) : List LFace → List (LFace × ℕ) → Bool
  | fs, [] => fs == target
  | fs, (σ, v) :: rest =>
      let τ := σ.orderedInsert (· ≤ ·) v
      decide (v < N) && !(σ.contains v) && fs.contains σ && fs.contains τ &&
      fs.all (fun g => !(σ.all (g.contains ·)) || g == σ || g == τ) &&
      fs.all (fun g => !(τ.all (g.contains ·)) || g == τ) &&
      τ.all (fun u => fs.contains (τ.filter (fun x => x != u))) &&
      validTo N target (fs.filter (fun g => g != σ && g != τ)) rest

theorem acyclic_of_validTo (K : Type*) [CommRing K] (N : ℕ) (target : List LFace)
    (ht : Acyclic K N (fun F => ∃ l ∈ target, l.toFinset = F)) :
    ∀ (steps : List (LFace × ℕ)) (fs : List LFace), sortedAll fs = true →
      validTo N target fs steps = true → Acyclic K N (fun F => ∃ l ∈ fs, l.toFinset = F) := by
  intro steps
  induction steps with
  | nil =>
    intro fs _ h
    simp only [validTo, beq_iff_eq] at h
    subst h; exact ht
  | cons st rest ih =>
    intro fs hsort h
    obtain ⟨σl, v⟩ := st
    have hs : ∀ l ∈ fs, l.Sorted (· < ·) := by
      simpa [sortedAll] using hsort
    simp only [validTo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, beq_iff_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hv, hvσ⟩, hσ⟩, hτ⟩, hfree⟩, hmax⟩, hbdry⟩, hrest⟩ := h
    set τl := σl.orderedInsert (· ≤ ·) v
    have hvσ' : v ∉ σl.toFinset := by
      rw [List.mem_toFinset]; intro hm
      exact absurd (List.elem_iff.mpr hm) (by simpa using hvσ)
    have eτ : insert v σl.toFinset = τl.toFinset := (toFinset_ins v σl).symm
    have hsort' : sortedAll (fs.filter (fun g => g != σl && g != τl)) = true := by
      simp only [sortedAll, List.all_eq_true, decide_eq_true_eq]
      intro l hl; exact hs l (List.mem_of_mem_filter hl)
    have ih' := ih _ hsort' hrest
    refine acyclic_step hv hvσ' ⟨σl, hσ, rfl⟩ ⟨τl, hτ, eτ.symm⟩ ?_ ?_ ?_ ?_
    · rintro G ⟨g, hg, rfl⟩ hsub
      rcases hfree g hg with (h1 | h1) | h1
      · have : (σl.all fun x => g.contains x) = true :=
          List.all_eq_true.mpr fun x hx => by simpa using toFinset_subset_iff.mp hsub hx
        rw [this] at h1; exact absurd h1 (by decide)
      · exact Or.inl (by rw [h1])
      · exact Or.inr (by rw [h1, eτ])
    · rintro G ⟨g, hg, rfl⟩ hsub
      rw [eτ] at hsub ⊢
      rcases hmax g hg with h1 | h1
      · have : (τl.all fun x => g.contains x) = true :=
          List.all_eq_true.mpr fun x hx => by simpa using toFinset_subset_iff.mp hsub hx
        rw [this] at h1; exact absurd h1 (by decide)
      · rw [h1]
    · intro u hu
      rw [eτ] at hu ⊢
      exact ⟨_, hbdry u (List.mem_toFinset.mp hu), toFinset_filter_ne τl u⟩
    · refine acyclic_congr (fun F => ?_) ih'
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨hlf, hne⟩ := List.mem_filter.mp hl
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
        refine ⟨⟨l, hlf, rfl⟩, fun e => hne.1 ?_, fun e => hne.2 ?_⟩
        · exact toFinset_inj_of_sorted (hs l hlf) (hs σl hσ) e
        · exact toFinset_inj_of_sorted (hs l hlf) (hs τl hτ) (e.trans eτ)
      · rintro ⟨⟨l, hl, rfl⟩, h1, h2⟩
        refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e, eτ])⟩


/-! ## Weights that rule out rank-two partitions -/

theorem sum_countP_ite {α : Type*} (P : List α) (p : α → Bool) (a : ℤ) :
    (P.map fun I => if p I then a else 0).sum = (P.countP p) * a := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    split_ifs <;> push_cast <;> ring

theorem sum_list_comm {α β : Type*} (s : Finset α) (P : List β) (g : α → β → ℤ) :
    ∑ H ∈ s, (P.map (g H)).sum = (P.map fun I => ∑ H ∈ s, g H I).sum := by
  induction P with
  | nil => simp
  | cons x xs ih => simp [Finset.sum_add_distrib, ih]

/-- The faces between `F` and `G` when `G` has exactly two more vertices. -/
theorem interval_four {F G : Face} (h1 : F ⊆ G) (h2 : G.card = F.card + 2) :
    ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ F = (G.erase a).erase b ∧
      ∀ H, (H ⊆ G ∧ F ⊆ H) ↔
        (H = (G.erase a).erase b ∨ H = G.erase b ∨ H = G.erase a ∨ H = G) := by
  classical
  have hc : (G \ F).card = 2 := by rw [Finset.card_sdiff h1, h2]; omega
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ G \ F := he ▸ by simp
  have hb : b ∈ G \ F := he ▸ by simp
  rw [Finset.mem_sdiff] at ha hb
  have memG : ∀ x, x ∈ G ↔ x ∈ F ∨ x = a ∨ x = b := by
    intro x; constructor
    · intro hx; by_cases hF : x ∈ F
      · exact Or.inl hF
      · have : x ∈ G \ F := Finset.mem_sdiff.mpr ⟨hx, hF⟩
        rw [he] at this; simpa using Or.inr this
    · rintro (h | rfl | rfl)
      · exact h1 h
      · exact ha.1
      · exact hb.1
  have hF : F = (G.erase a).erase b := by
    ext x; simp only [Finset.mem_erase, memG]
    constructor
    · intro hx; exact ⟨fun e => hb.2 (e ▸ hx), fun e => ha.2 (e ▸ hx), Or.inl hx⟩
    · rintro ⟨h1, h2, h3 | h3 | h3⟩
      · exact h3
      · exact absurd h3 h2
      · exact absurd h3 h1
  refine ⟨a, ha.1, b, hb.1, hab, hF, fun H => ?_⟩
  constructor
  · rintro ⟨hHG, hFH⟩
    by_cases hA : a ∈ H <;> by_cases hB : b ∈ H
    · right; right; right
      exact Finset.Subset.antisymm hHG fun x hx => by
        rcases (memG x).mp hx with h | rfl | rfl
        exacts [hFH h, hA, hB]
    · right; left
      ext x; simp only [Finset.mem_erase]
      constructor
      · intro hx; exact ⟨fun e => hB (e ▸ hx), hHG hx⟩
      · rintro ⟨hxb, hx⟩
        rcases (memG x).mp hx with h | rfl | rfl
        exacts [hFH h, hA, absurd rfl hxb]
    · right; right; left
      ext x; simp only [Finset.mem_erase]
      constructor
      · intro hx; exact ⟨fun e => hA (e ▸ hx), hHG hx⟩
      · rintro ⟨hxa, hx⟩
        rcases (memG x).mp hx with h | rfl | rfl
        exacts [hFH h, absurd rfl hxa, hB]
    · left; rw [← hF]
      exact Finset.Subset.antisymm (fun x hx => by
        rcases (memG x).mp (hHG hx) with h | rfl | rfl
        exacts [h, absurd hx hA, absurd hx hB]) hFH
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), hF.le⟩
    · exact ⟨Finset.erase_subset _ _, hF ▸ fun x hx => by
        simp only [Finset.mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.2⟩⟩
    · exact ⟨Finset.erase_subset _ _, hF ▸ fun x hx => by
        simp only [Finset.mem_erase] at hx ⊢; exact ⟨hx.2.1, hx.2.2⟩⟩
    · exact ⟨Finset.Subset.refl _, h1⟩

/-- If every rank-two interval of faces has nonnegative weight but the total
weight is negative, there is no partition into rank-two intervals. -/
theorem no_partition (facets : List Face) (fs : Finset Face)
    (hfs : ∀ H, H ∈ fs ↔ IsFace facets H) (y : Face → ℤ)
    (hint : ∀ G ∈ fs, ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
      0 ≤ y ((G.erase a).erase b) + y (G.erase b) + y (G.erase a) + y G)
    (htot : ∑ H ∈ fs, y H < 0) :
    ∀ P, ¬ RankTwoPartition facets P := by
  classical
  rintro P ⟨hI, hcov⟩
  have e1 : ∑ H ∈ fs, y H =
      ∑ H ∈ fs, (P.map fun I => if decide (I.1 ⊆ H ∧ H ⊆ I.2) then y H else 0).sum := by
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [sum_countP_ite, hcov H ((hfs H).mp hH)]; ring
  rw [e1, sum_list_comm] at htot
  refine absurd htot (not_lt.mpr (List.sum_nonneg ?_))
  intro x hx
  obtain ⟨I, hIP, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, h2, h3⟩ := hI I hIP
  have hG : I.2 ∈ fs := (hfs _).mpr h3
  obtain ⟨a, ha, b, hb, hab, hF, hmem⟩ := interval_four h1 h2
  have hface : ∀ H, H ⊆ I.2 → H ∈ fs := by
    intro H hH; obtain ⟨G, hGf, hG2⟩ := (hfs _).mp hG
    exact (hfs H).mpr ⟨G, hGf, hH.trans hG2⟩
  have e2 : ∑ H ∈ fs, (if decide (I.1 ⊆ H ∧ H ⊆ I.2) then y H else 0) =
      ∑ H ∈ ({(I.2.erase a).erase b, I.2.erase b, I.2.erase a, I.2} : Finset Face), y H := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← hmem H]
    constructor
    · rintro ⟨_, a1, a2⟩; exact ⟨a2, a1⟩
    · rintro ⟨a2, a1⟩; exact ⟨hface H a2, a1, a2⟩
  rw [e2]
  have hbG : b ∈ I.2.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have n1 : (I.2.erase a).erase b ≠ I.2.erase b := fun e => by
    have : a ∈ I.2.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    rw [← e] at this; simp at this
  have n2 : (I.2.erase a).erase b ≠ I.2.erase a := fun e => by
    rw [← e] at hbG; simp at hbG
  have n3 : (I.2.erase a).erase b ≠ I.2 := fun e => by
    have := e ▸ hb; simp at this
  have n4 : I.2.erase b ≠ I.2.erase a := fun e => by
    have : a ∈ I.2.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    rw [e] at this; simp at this
  have n5 : I.2.erase b ≠ I.2 := fun e => by have := e ▸ hb; simp at this
  have n6 : I.2.erase a ≠ I.2 := fun e => by have := e ▸ ha; simp at this
  rw [Finset.sum_insert (by simp [n1, n2, n3]), Finset.sum_insert (by simp [n4, n5]),
    Finset.sum_insert (by simp [n6]), Finset.sum_singleton]
  have := hint _ hG a ha b hb hab
  linarith

/-- Link facets computed on lists. -/
def linkL (gs : List LFace) (v : ℕ) : List LFace :=
  (gs.filter (fun g => g.contains v)).map (fun g => g.filter (fun x => x != v))

theorem link_map (gs : List LFace) (v : ℕ) :
    link (gs.map List.toFinset) v = (linkL gs v).map List.toFinset := by
  simp only [link, linkL, List.filter_map, List.map_map]
  congr 1
  · funext g; simp only [Function.comp]; rw [toFinset_filter_ne]
  · congr 1; funext g; simp

end Stanley05
