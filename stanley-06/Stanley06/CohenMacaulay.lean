module

public import Stanley06.Certificate
public import Stanley06.Mask
public import Stanley06.Homology

@[expose] public section

/-!
# `C3` is Cohen–Macaulay

Assembly of the matching certificate (`Stanley06.Certificate`) with the
generic homology-vanishing criterion (`Stanley06.Homology`): for every
face `σ` of `C3` with `|σ| ≤ 3`, the certificate gives a matching
`move` and rank function on `link σ` satisfying `MoveOK` and `RankOK`
with `K = 3 - |σ|`, and ranks are `< 16`.  Reisner's bound
`n < dim (link σ) + 1` forces `|σ| ≤ 3` and `n ≤ K`, so
`homologyVanishes_of_matching` applies.
-/

namespace Stanley06

/-! ## Mask bridge lemmas -/

theorem bit_mask (σ : Finset (Fin 16)) (v : Fin 16) :
    bit (mask σ) v.val = decide (v ∈ σ) := by
  have h : bit (mask σ) v.val = (mask σ).testBit v.val := by
    simp [bit, Nat.testBit]
  rw [h, testBit_mask]

theorem testBit_mask_of_ge (σ : Finset (Fin 16)) {i : ℕ} (hi : 16 ≤ i) :
    (mask σ).testBit i = false := by
  simp [mask, Nat.testBit_ofBits_ge _ _ hi]

theorem mask_lt (σ : Finset (Fin 16)) : mask σ < 65536 := by
  unfold mask
  exact Nat.ofBits_lt_two_pow _

theorem mask_union (σ τ : Finset (Fin 16)) :
    mask (σ ∪ τ) = mask σ ||| mask τ := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 16
  · have h1 := testBit_mask (σ ∪ τ) ⟨i, hi⟩
    have h2 := testBit_mask σ ⟨i, hi⟩
    have h3 := testBit_mask τ ⟨i, hi⟩
    rw [h1, h2, h3]
    simp [Finset.mem_union]
  · rw [testBit_mask_of_ge _ (by omega), testBit_mask_of_ge _ (by omega),
      testBit_mask_of_ge _ (by omega)]
    rfl

theorem mask_and_eq_zero_of_disjoint {σ τ : Finset (Fin 16)}
    (h : Disjoint σ τ) : mask σ &&& mask τ = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 16
  · have h2 := testBit_mask σ ⟨i, hi⟩
    have h3 := testBit_mask τ ⟨i, hi⟩
    rw [h2, h3]
    by_cases hv : (⟨i, hi⟩ : Fin 16) ∈ σ
    · simp [hv, Finset.disjoint_left.mp h hv]
    · simp [hv]
  · rw [testBit_mask_of_ge _ (by omega), Bool.false_and]
    simp

theorem disjoint_of_mask_and_eq_zero {σ τ : Finset (Fin 16)}
    (h : mask σ &&& mask τ = 0) : Disjoint σ τ := by
  rw [Finset.disjoint_left]
  intro v hvσ hvτ
  have h2 := congrArg (fun m => m.testBit v.val) h
  simp [Nat.testBit_and, testBit_mask, hvσ, hvτ] at h2

theorem subset_of_mask_or_eq {σ τ : Finset (Fin 16)}
    (h : mask σ ||| mask τ = mask τ) : σ ⊆ τ := by
  intro v hv
  have h2 := congrArg (fun m => m.testBit v.val) h
  simpa [Nat.testBit_or, testBit_mask, hv] using h2

theorem mask_or_eq_of_subset {σ τ : Finset (Fin 16)} (h : σ ⊆ τ) :
    mask σ ||| mask τ = mask τ := by
  rw [← mask_union, Finset.union_eq_right.mpr h]

theorem mask_singleton (u : Fin 16) : mask {u} = 1 <<< u.val := by
  rw [show ({u} : Finset (Fin 16)) = insert u ∅ from rfl,
    mask_insert_xor (by simp), mask_empty, Nat.zero_xor, Nat.one_shiftLeft]

theorem mask_insert_or {u : Fin 16} {τ : Finset (Fin 16)} :
    mask (insert u τ) = mask τ ||| (1 <<< u.val) := by
  rw [Finset.insert_eq, mask_union, mask_singleton, Nat.or_comm]

theorem mask_partner (move : Finset (Fin 16) → Fin 16) (τ : Finset (Fin 16)) :
    mask (partner move τ) = mask τ ^^^ (1 <<< (move τ).val) := by
  by_cases h : move τ ∈ τ
  · rw [partner_of_mem h, Nat.one_shiftLeft, ← mask_xor_erase h]
  · rw [partner_of_notMem h, mask_insert_xor h, Nat.one_shiftLeft]

/-- Number of set bits among the low 16 bits. -/
def cardOfMask (m : ℕ) : ℕ :=
  ((List.range 16).filter (fun u => m.testBit u)).length

theorem cardOfMask_mask (σ : Finset (Fin 16)) : cardOfMask (mask σ) = σ.card := by
  unfold cardOfMask
  have h1 : ((List.range 16).filter (fun u => (mask σ).testBit u)).length
      = ((Finset.range 16).filter (fun u => (mask σ).testBit u)).card := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
      List.toFinset_filter, List.toFinset_range]
  rw [h1]
  have h2 : (Finset.range 16).filter (fun u => (mask σ).testBit u)
      = σ.image Fin.val := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hbit⟩
      refine ⟨⟨u, hu⟩, ?_, rfl⟩
      have h3 := testBit_mask σ ⟨u, hu⟩
      rw [h3] at hbit
      exact of_decide_eq_true hbit
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.isLt, ?_⟩
      rw [testBit_mask]
      simp [hv]
  rw [h2, Finset.card_image_of_injective _ Fin.val_injective]

/-! ## Certificate data: elementary consequences of the three checks -/

theorem facetMasks_eq : facetMasks = facets.map mask := by decide +kernel

theorem facesUpTo1_eq : facesUpTo1 = faceMasks.filter (fun m => pc m ≤ 1) := by
  decide +kernel

theorem facesUpTo2_eq : facesUpTo2 = faceMasks.filter (fun m => pc m ≤ 2) := by
  decide +kernel

theorem facesUpTo3_eq : facesUpTo3 = faceMasks.filter (fun m => pc m ≤ 3) := by
  decide +kernel

theorem pc_eq_cardOfMask : ∀ m ∈ faceMasks, pc m = cardOfMask m := by
  decide +kernel

theorem two_mul_or_one (k : ℕ) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit]
  | succ i =>
    rw [Nat.testBit_or]
    have e1 : (2 * k).testBit (i + 1) = k.testBit i := by
      rw [show i + 1 = i.succ from rfl, Nat.testBit_succ]
      congr 2
      omega
    have e2 : (1 : ℕ).testBit (i + 1) = false := by
      rw [show i + 1 = i.succ from rfl, Nat.testBit_succ]
      simp
    have e3 : (2 * k + 1).testBit (i + 1) = k.testBit i := by
      rw [show i + 1 = i.succ from rfl, Nat.testBit_succ]
      congr 2
      omega
    rw [e1, e2, e3, Bool.or_false]

/-- Every submask of `F` with fewer than `2 ^ fuel` values occurs in
`submasks fuel F`. -/
theorem mem_submasks : ∀ (fuel : ℕ) {F m : ℕ},
    m ||| F = F → m < 2 ^ fuel → m ∈ submasks fuel F
  | 0, _, m, _, hm => by
      simp only [submasks, List.mem_singleton]
      omega
  | fuel + 1, F, m, h, hm => by
      have hshift : (m >>> 1) ||| (F >>> 1) = F >>> 1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        have h2 := congrArg (fun x => x.testBit (1 + i)) h
        rwa [Nat.testBit_or] at h2
      have hlt : m >>> 1 < 2 ^ fuel := by
        rw [pow_succ] at hm
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        omega
      have ih := mem_submasks fuel hshift hlt
      show m ∈ (submasks fuel (F >>> 1)).map (· <<< 1) ++
        (if F &&& 1 == 1 then (submasks fuel (F >>> 1)).map (fun s => s <<< 1 ||| 1)
         else [])
      by_cases hodd : m % 2 = 1
      · have hFodd : (F &&& 1 == 1) = true := by
          have hm0 : m.testBit 0 = true := by
            simp [Nat.testBit, hodd]
          have hb : F.testBit 0 = true := by
            have h2 := congrArg (fun x => x.testBit 0) h
            rw [Nat.testBit_or, hm0, Bool.true_or] at h2
            exact h2.symm
          have hF2 : F % 2 = 1 := by
            simpa [Nat.testBit, Nat.and_one_is_mod] using hb
          simp [Nat.and_one_is_mod, hF2]
        rw [ite_eq_left hFodd]
        apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨m >>> 1, ih, ?_⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
        have h1 : ((2 * k + 1) >>> 1) <<< 1 = 2 * k := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
          simp only [pow_one]
          omega
        rw [h1, two_mul_or_one]
      · have heven : m % 2 = 0 := by omega
        apply List.mem_append_left
        apply List.mem_map.mpr
        refine ⟨m >>> 1, ih, ?_⟩
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        simp only [pow_one]
        omega

/-- The mask of every face of `C3` is a listed face mask, and is
recognised by `memFace`.  This is `checkComplete` plus submask
enumeration. -/
theorem face_mask_mem {σ : Finset (Fin 16)} (hσ : σ ∈ C3.faces) :
    memFace (mask σ) = true ∧ mask σ ∈ faceMasks := by
  obtain ⟨G, hG, hσG⟩ := mem_C3.mp hσ
  have hGmask : mask G ∈ facetMasks := by
    rw [facetMasks_eq]
    exact List.mem_map.mpr ⟨G, hG, rfl⟩
  have hsub : mask σ ∈ submasks 16 (mask G) :=
    mem_submasks 16 (mask_or_eq_of_subset hσG) (mask_lt σ)
  have hcheck := List.all_eq_true.mp checkComplete_eq_true (mask G) hGmask
  have h2 := List.all_eq_true.mp hcheck (mask σ) hsub
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h2
  exact h2

theorem pc_mask_card {σ : Finset (Fin 16)} (hσ : σ ∈ C3.faces) :
    pc (mask σ) = σ.card := by
  rw [pc_eq_cardOfMask (mask σ) (face_mask_mem hσ).2, cardOfMask_mask]

theorem BTree.lookup_mem_entries {t : BTree} {x : ℕ} (h : t.lookup x ≠ 256) :
    (x, t.lookup x) ∈ t.entries := by
  induction t with
  | leaf => exact absurd rfl h
  | node k v l r ihl ihr =>
    by_cases hx : x < k
    · have h2 : (BTree.node k v l r).lookup x = l.lookup x := by
        simp [BTree.lookup, hx]
      rw [h2] at h ⊢
      exact List.mem_append_left _ (ihl h)
    · by_cases hxk : x = k
      · subst hxk
        have h2 : (BTree.node x v l r).lookup x = v := by
          simp [BTree.lookup]
        rw [h2]
        exact List.mem_append_right _ List.mem_cons_self
      · have h2 : (BTree.node k v l r).lookup x = r.lookup x := by
          simp [BTree.lookup, hx, hxk]
        rw [h2] at h ⊢
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))

theorem memFace_sound {m : ℕ} (h : memFace m = true) : isFaceMask m = true := by
  have hlookup : faceTree.lookup m = 1 := by
    simpa [memFace] using h
  have hmem := BTree.lookup_mem_entries (t := faceTree) (x := m) (by rw [hlookup]; norm_num)
  have h2 := List.all_eq_true.mp checkFaceTreeSound_eq_true _ hmem
  rw [hlookup] at h2
  simpa using h2

theorem isFaceMask_exists {m : ℕ} (h : isFaceMask m = true) :
    ∃ G ∈ facets, m ||| mask G = mask G := by
  obtain ⟨F, hF, hFm⟩ := List.any_eq_true.mp h
  rw [facetMasks_eq] at hF
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
  exact ⟨G, hG, by simpa using hFm⟩

theorem inLink_of_mem_link {σ τ : Finset (Fin 16)} (hσ : σ ∈ C3.faces)
    (hτ : τ ∈ (C3.link σ hσ).faces) : inLink (mask σ) (mask τ) = true := by
  obtain ⟨-, hdisj, hunion⟩ := (Complex.mem_link C3 hσ).mp hτ
  simp only [inLink, Bool.and_eq_true, beq_iff_eq]
  refine ⟨mask_and_eq_zero_of_disjoint hdisj, ?_⟩
  rw [← mask_union]
  exact (face_mask_mem hunion).1

theorem mem_link_of_inLink {σ τ : Finset (Fin 16)} (hσ : σ ∈ C3.faces)
    (h : inLink (mask σ) (mask τ) = true) : τ ∈ (C3.link σ hσ).faces := by
  simp only [inLink, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hand, hmem⟩ := h
  have hdisj : Disjoint τ σ := disjoint_of_mask_and_eq_zero hand
  rw [← mask_union] at hmem
  obtain ⟨G, hG, hsub⟩ := isFaceMask_exists (memFace_sound hmem)
  have hunion : τ ∪ σ ∈ C3.faces :=
    mem_C3.mpr ⟨G, hG, subset_of_mask_or_eq hsub⟩
  exact (Complex.mem_link C3 hσ).mpr
    ⟨C3.downward hunion Finset.subset_union_left, hdisj, hunion⟩

/-! ## Extracting `checkFace` for faces of a link -/

theorem checkFace_of_mem {σ : Finset (Fin 16)} (hσ : σ ∈ C3.faces)
    (hcard : σ.card ≤ 3) {m : ℕ} (hm : m ∈ faceMasks)
    (hpc : pc m ≤ (3 - σ.card) + 1) (hlink : inLink (mask σ) m = true) :
    checkFace (3 - σ.card) (mask σ) m = true := by
  have hall := List.all_eq_true.mp checkAll_eq_true (mask σ) (face_mask_mem hσ).2
  rw [pc_mask_card hσ] at hall
  have key : ∀ {K : ℕ} {ms : List ℕ}, checkLink K ms (mask σ) = true →
      m ∈ ms → checkFace K (mask σ) m = true := by
    intro K ms hlink' hm'
    have h2 := List.all_eq_true.mp hlink' m hm'
    rw [hlink] at h2
    simpa using h2
  rcases (by omega : σ.card = 0 ∨ σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3)
    with h | h | h | h <;> rw [h] at hall hpc ⊢
  · simp only [↓reduceIte] at hall
    exact key hall hm
  · simp only [↓reduceIte] at hall
    apply key hall
    rw [facesUpTo3_eq]
    exact List.mem_filter.mpr ⟨hm, by simp only [decide_eq_true_eq]; omega⟩
  · simp only [↓reduceIte] at hall
    apply key hall
    rw [facesUpTo2_eq]
    exact List.mem_filter.mpr ⟨hm, by simp only [decide_eq_true_eq]; omega⟩
  · simp only [↓reduceIte] at hall
    apply key hall
    rw [facesUpTo1_eq]
    exact List.mem_filter.mpr ⟨hm, by simp only [decide_eq_true_eq]; omega⟩

theorem checkFace_of_mem_link {σ τ : Finset (Fin 16)} (hσ : σ ∈ C3.faces)
    (hcard : σ.card ≤ 3) (hτ : τ ∈ (C3.link σ hσ).faces)
    (hτcard : τ.card ≤ (3 - σ.card) + 1) :
    checkFace (3 - σ.card) (mask σ) (mask τ) = true := by
  have hτface : τ ∈ C3.faces := ((Complex.mem_link C3 hσ).mp hτ).1
  apply checkFace_of_mem hσ hcard (face_mask_mem hτface).2 _ (inLink_of_mem_link hσ hτ)
  rw [pc_mask_card hτface]
  exact hτcard

/-- The matching vertex read from the certificate table. -/
def moveOf (a m : ℕ) : Fin 16 := ⟨(certVal a m / 16) % 16, Nat.mod_lt _ (by norm_num)⟩

/-- The rank read from the certificate table. -/
def rankOf (a m : ℕ) : ℕ := certVal a m % 16

theorem checkFace_mv_lt {K a m : ℕ} (h : checkFace K a m = true) :
    certVal a m / 16 < 16 := by
  unfold checkFace at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The contents of a passed `checkFace`, in usable form.  Here
`a = mask σ`, `m = mask τ`, `cv = certVal a m`, `mv = cv / 16`. -/
theorem checkFace_spec {K a m : ℕ} (h : checkFace K a m = true)
    (hpc : ¬ pc m > K) :
    certVal a m / 16 < 16 ∧
    inLink a (m ^^^ (1 <<< (certVal a m / 16))) = true ∧
    certVal a (m ^^^ (1 <<< (certVal a m / 16))) / 16 = certVal a m / 16 ∧
    ∀ u : Fin 16,
      (bit m u.val = true ∨ bit a u.val = true ∨
        certVal a (m ||| (1 <<< u.val)) ≥ 256 ∨
        bit (m ||| (1 <<< u.val)) (certVal a (m ||| (1 <<< u.val)) / 16) = false ∨
        (if (m ||| (1 <<< u.val)) ^^^
              (1 <<< (certVal a (m ||| (1 <<< u.val)) / 16)) = m
         then certVal a m / 16 = u.val
         else certVal a m % 16 <
           certVal a ((m ||| (1 <<< u.val)) ^^^
             (1 <<< (certVal a (m ||| (1 <<< u.val)) / 16))) % 16)) ∧
      (bit m (certVal a m / 16) = false ∨ u.val = certVal a m / 16 ∨
        bit (m ^^^ (1 <<< (certVal a m / 16))) u.val = true ∨
        bit a u.val = true ∨
        certVal a ((m ^^^ (1 <<< (certVal a m / 16))) ||| (1 <<< u.val)) ≥ 256 ∨
        certVal a m % 16 <
          certVal a ((m ^^^ (1 <<< (certVal a m / 16))) ||| (1 <<< u.val)) % 16) := by
  unfold checkFace at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hmv, h2⟩ := h
  rcases h2 with hpc' | h2
  · exact absurd hpc' hpc
  obtain ⟨⟨hlink, hpmv⟩, hverts⟩ := h2
  refine ⟨hmv, hlink, hpmv, fun u => ?_⟩
  have hu : u.val ∈ verts16 := by
    simp only [verts16, List.mem_cons, List.not_mem_nil, or_false]
    have := u.isLt
    omega
  have hu' := List.all_eq_true.mp hverts u.val hu
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hu'
  obtain ⟨hc1, hc2⟩ := hu'
  simp only [show ∀ b : Bool, (!b) = true ↔ b = false from
    fun b => by cases b <;> simp] at hc1 hc2
  by_cases hsp : (m ||| (1 <<< u.val)) ^^^
      (1 <<< (certVal a (m ||| (1 <<< u.val)) / 16)) = m
  · rw [ite_eq_left hsp] at hc1 ⊢
    simp only [beq_iff_eq] at hc1
    constructor <;> tauto
  · rw [ite_eq_right hsp] at hc1 ⊢
    simp only [decide_eq_true_eq] at hc1
    constructor <;> tauto

/-! ## `MoveOK` and `RankOK` for each link -/

theorem moveOK_rankOK_link {σ : Finset (Fin 16)} (hσ : σ ∈ C3.faces)
    (hcard : σ.card ≤ 3) :
    MoveOK (C3.link σ hσ) (fun τ => moveOf (mask σ) (mask τ)) (3 - σ.card) ∧
    RankOK (C3.link σ hσ) (fun τ => moveOf (mask σ) (mask τ))
      (fun τ => rankOf (mask σ) (mask τ)) (3 - σ.card) := by
  -- Specification of `checkFace` at a face `τ` of the link, `|τ| ≤ K`.
  have spec : ∀ τ ∈ (C3.link σ hσ).faces, τ.card ≤ 3 - σ.card →
      certVal (mask σ) (mask τ) / 16 < 16 ∧
      inLink (mask σ)
        (mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))) = true ∧
      certVal (mask σ)
          (mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))) / 16
        = certVal (mask σ) (mask τ) / 16 ∧
      ∀ u : Fin 16,
        (bit (mask τ) u.val = true ∨ bit (mask σ) u.val = true ∨
          certVal (mask σ) (mask τ ||| (1 <<< u.val)) ≥ 256 ∨
          bit (mask τ ||| (1 <<< u.val))
            (certVal (mask σ) (mask τ ||| (1 <<< u.val)) / 16) = false ∨
          (if (mask τ ||| (1 <<< u.val)) ^^^
                (1 <<< (certVal (mask σ) (mask τ ||| (1 <<< u.val)) / 16))
              = mask τ
           then certVal (mask σ) (mask τ) / 16 = u.val
           else certVal (mask σ) (mask τ) % 16 <
             certVal (mask σ) ((mask τ ||| (1 <<< u.val)) ^^^
               (1 <<< (certVal (mask σ) (mask τ ||| (1 <<< u.val)) / 16))) % 16)) ∧
        (bit (mask τ) (certVal (mask σ) (mask τ) / 16) = false ∨
          u.val = certVal (mask σ) (mask τ) / 16 ∨
          bit (mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))) u.val = true ∨
          bit (mask σ) u.val = true ∨
          certVal (mask σ)
            ((mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))) |||
              (1 <<< u.val)) ≥ 256 ∨
          certVal (mask σ) (mask τ) % 16 <
            certVal (mask σ)
              ((mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))) |||
                (1 <<< u.val)) % 16) := by
    intro τ hτ hτcard
    have hτface : τ ∈ C3.faces := ((Complex.mem_link C3 hσ).mp hτ).1
    apply checkFace_spec
      (checkFace_of_mem_link hσ hcard hτ (by omega))
    rw [pc_mask_card hτface]
    omega
  -- The move vertex of `τ`, as a natural number, when `|τ| ≤ K`.
  have move_val : ∀ τ ∈ (C3.link σ hσ).faces, τ.card ≤ 3 - σ.card →
      (moveOf (mask σ) (mask τ)).val = certVal (mask σ) (mask τ) / 16 := by
    intro τ hτ hτcard
    exact Nat.mod_eq_of_lt (spec τ hτ hτcard).1
  constructor
  · -- MoveOK
    intro τ hτ hτcard
    obtain ⟨hmv, hlink, hpmv, -⟩ := spec τ hτ hτcard
    have hpartner_mask :
        mask (partner (fun τ => moveOf (mask σ) (mask τ)) τ)
          = mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16)) := by
      rw [mask_partner, move_val τ hτ hτcard]
    constructor
    · rw [← hpartner_mask] at hlink
      exact mem_link_of_inLink hσ hlink
    · apply Fin.ext
      show (moveOf (mask σ)
          (mask (partner (fun τ => moveOf (mask σ) (mask τ)) τ))).val
        = (moveOf (mask σ) (mask τ)).val
      rw [hpartner_mask, move_val τ hτ hτcard]
      show (certVal (mask σ)
          (mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))) / 16) % 16
        = certVal (mask σ) (mask τ) / 16
      rw [hpmv, Nat.mod_eq_of_lt hmv]
  · -- RankOK
    intro τ hτ hτcard
    obtain ⟨hmv, -, -, hverts⟩ := spec τ hτ hτcard
    have hτdisj : Disjoint τ σ := ((Complex.mem_link C3 hσ).mp hτ).2.1
    -- Common analysis of the first certificate clause at `insert u τ`,
    -- under the hypothesis that the move vertex of `insert u τ` lies in
    -- `insert u τ` (given in the first `RankOK` clause, and forced by
    -- `partner (insert u τ) = τ` in the second).
    have clause1 : ∀ u : Fin 16, u ∉ τ → insert u τ ∈ (C3.link σ hσ).faces →
        moveOf (mask σ) (mask (insert u τ)) ∈ insert u τ →
        (if mask (partner (fun τ => moveOf (mask σ) (mask τ)) (insert u τ))
            = mask τ
         then certVal (mask σ) (mask τ) / 16 = u.val
         else rankOf (mask σ) (mask τ) <
           rankOf (mask σ)
             (mask (partner (fun τ => moveOf (mask σ) (mask τ)) (insert u τ)))) := by
      intro u huτ hu hmem
      have hucard : (insert u τ).card ≤ (3 - σ.card) + 1 := by
        rw [Finset.card_insert_of_notMem huτ]
        omega
      have hmv' : certVal (mask σ) (mask (insert u τ)) / 16 < 16 :=
        checkFace_mv_lt (checkFace_of_mem_link hσ hcard hu hucard)
      have hmove' : (moveOf (mask σ) (mask (insert u τ))).val
          = certVal (mask σ) (mask (insert u τ)) / 16 :=
        Nat.mod_eq_of_lt hmv'
      have huσ : u ∉ σ := by
        have hdisj := ((Complex.mem_link C3 hσ).mp hu).2.1
        exact fun huσ =>
          Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u τ) huσ
      obtain ⟨hc1, -⟩ := hverts u
      rw [mask_insert_or] at hmv' hmove'
      rcases hc1 with h | h | h | h | h
      · rw [bit_mask] at h
        simp [huτ] at h
      · rw [bit_mask] at h
        simp [huσ] at h
      · omega
      · exfalso
        have hbit : bit (mask (insert u τ))
            (moveOf (mask σ) (mask (insert u τ))).val = true := by
          rw [bit_mask]
          simp [hmem]
        rw [mask_insert_or, hmove'] at hbit
        rw [hbit] at h
        simp at h
      · have hpartner_mask :
            mask (partner (fun τ => moveOf (mask σ) (mask τ)) (insert u τ))
              = (mask τ ||| (1 <<< u.val)) ^^^
                (1 <<< (certVal (mask σ) (mask τ ||| (1 <<< u.val)) / 16)) := by
          rw [mask_partner, mask_insert_or, hmove']
        rw [hpartner_mask]
        exact h
    refine ⟨?_, ?_, ?_⟩
    · -- First clause: off-diagonal `d h₀` steps increase rank.
      intro u huτ hu hmem hpartner_ne
      have h2 := clause1 u huτ hu hmem
      rw [ite_eq_right (fun hmask => hpartner_ne (mask_injective hmask))] at h2
      exact h2
    · -- Second clause: the diagonal identification.
      intro u huτ hu hpartner_eq
      have hmem : moveOf (mask σ) (mask (insert u τ)) ∈ insert u τ := by
        by_contra hmem
        have hcard2 := congrArg Finset.card hpartner_eq
        rw [partner_of_notMem hmem, Finset.card_insert_of_notMem hmem,
          Finset.card_insert_of_notMem huτ] at hcard2
        omega
      have h2 := clause1 u huτ hu hmem
      rw [ite_eq_left (by rw [hpartner_eq])] at h2
      apply Fin.ext
      rw [move_val τ hτ hτcard]
      exact h2
    · -- Third clause: off-diagonal `h₀ d` steps increase rank.
      intro hmoveτ u hu_erase hu_ne hu
      have huσ : u ∉ σ := by
        have hdisj := ((Complex.mem_link C3 hσ).mp hu).2.1
        exact fun huσ =>
          Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u _) huσ
      have herase_mask :
          mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))
            = mask (τ.erase (moveOf (mask σ) (mask τ))) := by
        have h2 := mask_partner (fun τ => moveOf (mask σ) (mask τ)) τ
        rw [partner_of_mem hmoveτ] at h2
        rw [← move_val τ hτ hτcard]
        exact h2.symm
      have harg_mask :
          (mask τ ^^^ (1 <<< (certVal (mask σ) (mask τ) / 16))) |||
              (1 <<< u.val)
            = mask (insert u (τ.erase (moveOf (mask σ) (mask τ)))) := by
        rw [herase_mask, mask_insert_or]
      obtain ⟨-, hc2⟩ := hverts u
      rcases hc2 with h | h | h | h | h | h
      · exfalso
        rw [← move_val τ hτ hτcard, bit_mask] at h
        simp [hmoveτ] at h
      · exfalso
        apply hu_ne
        apply Fin.ext
        rw [move_val τ hτ hτcard]
        exact h
      · exfalso
        rw [herase_mask, bit_mask] at h
        simp [hu_erase] at h
      · exfalso
        rw [bit_mask] at h
        simp [huσ] at h
      · exfalso
        have hcard2 : (insert u (τ.erase (moveOf (mask σ) (mask τ)))).card
            ≤ (3 - σ.card) + 1 := by
          rw [Finset.card_insert_of_notMem hu_erase,
            Finset.card_erase_of_mem hmoveτ]
          omega
        have hmv' := checkFace_mv_lt (checkFace_of_mem_link hσ hcard hu hcard2)
        change certVal (mask σ)
            (mask (insert u (τ.erase (moveOf (mask σ) (mask τ))))) / 16 < 16
          at hmv'
        rw [harg_mask] at h
        omega
      · rw [harg_mask] at h
        exact h

/-! ## Assembly: Reisner's criterion -/

/-- Every face of `C3` has cardinality at most `4`. -/
theorem card_le_four_of_mem_C3 {σ : Finset (Fin 16)} (hσ : σ ∈ C3.faces) :
    σ.card ≤ 4 := by
  obtain ⟨F, hF, hσF⟩ := mem_C3.mp hσ
  exact (Finset.card_le_card hσF).trans_eq (facet_card hF)

/-- `dim (link σ) ≤ 3 - |σ|`. -/
theorem dim_link_le {σ : Finset (Fin 16)} (hσ : σ ∈ C3.faces) :
    (C3.link σ hσ).dim ≤ 3 - σ.card := by
  have hσcard : σ.card ≤ 4 := card_le_four_of_mem_C3 hσ
  have hsup : (C3.link σ hσ).faces.sup Finset.card ≤ 4 - σ.card := by
    apply Finset.sup_le
    intro τ hτ
    obtain ⟨-, hdisj, hunion⟩ := (Complex.mem_link C3 hσ).mp hτ
    have h1 : (τ ∪ σ).card ≤ 4 := card_le_four_of_mem_C3 hunion
    rw [Finset.card_union_of_disjoint hdisj] at h1
    omega
  unfold Complex.dim
  have h2 : (((C3.link σ hσ).faces.sup Finset.card : ℕ) : ℤ)
      ≤ ((4 - σ.card : ℕ) : ℤ) := by exact_mod_cast hsup
  rw [Nat.cast_sub hσcard] at h2
  simp only [Nat.cast_ofNat] at h2
  omega

/-- **`C3` is Cohen–Macaulay** (Reisner's criterion), via the matching
certificate for every link. -/
theorem C3_cohenMacaulay : CohenMacaulay C3 := by
  intro σ hσ n hn
  have hdim := dim_link_le hσ
  have hσcard : σ.card ≤ 3 := by
    have hn' : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    omega
  have hnK : n ≤ 3 - σ.card := by omega
  obtain ⟨hmove, hrank⟩ := moveOK_rankOK_link hσ hσcard
  exact homologyVanishes_of_matching hmove hrank
    (fun τ _ _ => Nat.mod_lt _ (by norm_num)) hnK

end Stanley06
