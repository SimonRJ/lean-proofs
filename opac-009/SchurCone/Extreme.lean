module

public import SchurCone.Necessity

@[expose] public section

/-!
# OPAC-009: extreme rays versus White-extremality

`WhiteExtreme → ExtremeRay` unconditionally (using positivity of the
functional `L` from `SchurCone.Necessity` to force the coefficient of `s_A`
below `1`), and `ExtremeRay → WhiteExtreme` assuming non-proportionality
of distinct generators, which the main assembly supplies separately.
-/

namespace SchurCone

open MvPolynomial Finset

/-! ### Cone membership helpers -/

theorem zero_mem_cone (N : ℕ) : (0 : MvPolynomial ℕ ℝ) ∈ cone N :=
  ⟨∅, 0, by simp, by simp, by simp⟩

theorem prodPoly_mem_cone {N : ℕ} {A : Multiset Factor}
    (hA : totalDegree A = N) : prodPoly A ∈ cone N :=
  ⟨{A}, fun _ => 1, by simp [hA], by simp, by simp⟩

theorem smul_prodPoly_mem_cone {N : ℕ} {A : Multiset Factor} {t : ℝ}
    (ht : 0 ≤ t) (hA : totalDegree A = N) : t • prodPoly A ∈ cone N :=
  ⟨{A}, fun _ => t, by simp [hA], by simp [ht], by simp⟩

theorem sum_prodPoly_mem_cone {N : ℕ} {S : Finset (Multiset Factor)}
    {c : Multiset Factor → ℝ}
    (hdeg : ∀ B ∈ S, totalDegree B = N) (hc : ∀ B ∈ S, 0 ≤ c B) :
    (∑ B ∈ S, c B • prodPoly B) ∈ cone N :=
  ⟨S, c, hdeg, hc, rfl⟩

theorem cone_smul_mem {N : ℕ} {x : MvPolynomial ℕ ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hx : x ∈ cone N) : t • x ∈ cone N := by
  obtain ⟨S, c, hdeg, hc, rfl⟩ := hx
  refine ⟨S, fun B => t * c B, hdeg, fun B hB => mul_nonneg ht (hc B hB), ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [smul_smul]

/-- Merging two cone representations into one over the union of the index
sets, with coefficients the sum of the two (zero-extended) coefficients. -/
private theorem merge_cone_repr {N : ℕ}
    {S T : Finset (Multiset Factor)} {c d : Multiset Factor → ℝ}
    (hSdeg : ∀ B ∈ S, totalDegree B = N) (hc : ∀ B ∈ S, 0 ≤ c B)
    (hTdeg : ∀ B ∈ T, totalDegree B = N) (hd : ∀ B ∈ T, 0 ≤ d B) :
    ∃ U : Finset (Multiset Factor), ∃ e : Multiset Factor → ℝ,
      U = S ∪ T ∧
      (∀ B ∈ U, totalDegree B = N) ∧ (∀ B ∈ U, 0 ≤ e B) ∧
      (∀ B, e B = (if B ∈ S then c B else 0) + (if B ∈ T then d B else 0)) ∧
      (∑ B ∈ U, e B • prodPoly B)
        = (∑ B ∈ S, c B • prodPoly B) + ∑ B ∈ T, d B • prodPoly B := by
  classical
  refine ⟨S ∪ T,
    fun B => (if B ∈ S then c B else 0) + (if B ∈ T then d B else 0),
    rfl, ?_, ?_, fun _ => rfl, ?_⟩
  · intro B hB
    simp only [Finset.mem_union] at hB
    rcases hB with hB | hB
    · exact hSdeg B hB
    · exact hTdeg B hB
  · intro B hB
    apply add_nonneg <;> split_ifs with h
    · exact hc B h
    · exact le_rfl
    · exact hd B h
    · exact le_rfl
  · have h1 : (∑ B ∈ S, c B • prodPoly B)
        = ∑ B ∈ S ∪ T, (if B ∈ S then c B else 0) • prodPoly B := by
      have hsub := Finset.sum_subset (s₁ := S) (s₂ := S ∪ T)
        (f := fun B => (if B ∈ S then c B else 0) • prodPoly B)
        Finset.subset_union_left
        (by intro B _ hB; simp [hB])
      rw [← hsub]
      apply Finset.sum_congr rfl
      intro B hB
      simp [hB]
    have h2 : (∑ B ∈ T, d B • prodPoly B)
        = ∑ B ∈ S ∪ T, (if B ∈ T then d B else 0) • prodPoly B := by
      have hsub := Finset.sum_subset (s₁ := T) (s₂ := S ∪ T)
        (f := fun B => (if B ∈ T then d B else 0) • prodPoly B)
        (Finset.subset_union_right (s₁ := S) (s₂ := T))
        (by intro B _ hB; simp [hB])
      rw [← hsub]
      apply Finset.sum_congr rfl
      intro B hB
      simp [hB]
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    rw [add_smul]

theorem cone_add_mem {N : ℕ} {x y : MvPolynomial ℕ ℝ}
    (hx : x ∈ cone N) (hy : y ∈ cone N) : x + y ∈ cone N := by
  obtain ⟨S, c, hSdeg, hc, rfl⟩ := hx
  obtain ⟨T, d, hTdeg, hd, rfl⟩ := hy
  obtain ⟨U, e, -, hUdeg, he, -, hsum⟩ := merge_cone_repr hSdeg hc hTdeg hd
  exact ⟨U, e, hUdeg, he, hsum.symm⟩

/-! ### White-extreme implies extreme ray -/

/-- **White-extreme ⇒ extreme ray** with no non-proportionality input.
Given `s_A = x + y` with `x, y` in the cone, merge the two representations
into `s_A = ∑_{B ∈ U} e_B s_B` with `e_B ≥ 0`.  If some `B ≠ A` has
`e_B > 0`, applying `L` (strictly positive on every generator) to the
split-off equation forces `e_A < 1`, and dividing through exhibits `s_A`
as a positive combination of `s_B`, `B ≠ A` — contradicting
White-extremality.  Otherwise every `B ≠ A` in `x`'s representation has
coefficient `0`, so `x` is a nonnegative multiple of `s_A`. -/
theorem extremeRay_of_whiteExtreme {N : ℕ} {A : Multiset Factor}
    (hA : totalDegree A = N) (hW : WhiteExtreme N A) :
    ExtremeRay N A := by
  classical
  refine ⟨prodPoly_ne_zero A, prodPoly_mem_cone hA, ?_⟩
  intro x hx y hy hxy
  obtain ⟨S, c, hSdeg, hc, hxeq⟩ := hx
  obtain ⟨T, d, hTdeg, hd, hyeq⟩ := hy
  obtain ⟨U, e, hU, hUdeg, he, hedef, hsum⟩ := merge_cone_repr hSdeg hc hTdeg hd
  have hdecomp : prodPoly A = ∑ B ∈ U, e B • prodPoly B := by
    rw [hxy, hxeq, hyeq, ← hsum]
  by_cases hcase : ∃ B ∈ U, B ≠ A ∧ 0 < e B
  · exfalso
    obtain ⟨B₀, hB₀U, hB₀A, hB₀pos⟩ := hcase
    -- Split off the `A` term (which may be absent, with coefficient `0`).
    have hsplit : prodPoly A
        = e A • prodPoly A + ∑ B ∈ U.erase A, e B • prodPoly B := by
      by_cases hAU : A ∈ U
      · calc prodPoly A = ∑ B ∈ U, e B • prodPoly B := hdecomp
          _ = e A • prodPoly A + ∑ B ∈ U.erase A, e B • prodPoly B :=
            (Finset.add_sum_erase U (fun B => e B • prodPoly B) hAU).symm
      · have heA : e A = 0 := by
          rw [hedef A]
          have hAS : A ∉ S := fun h => hAU (by rw [hU]; exact Finset.mem_union_left T h)
          have hAT : A ∉ T := fun h => hAU (by rw [hU]; exact Finset.mem_union_right S h)
          simp [hAS, hAT]
        rw [heA, zero_smul, zero_add, Finset.erase_eq_of_notMem hAU, hdecomp]
    -- Apply `L`: the rest is strictly positive, forcing `e A < 1`.
    have hLA : 0 < L (prodPoly A) := L_prodPoly_pos A
    have hrest_pos : 0 < ∑ B ∈ U.erase A, e B * L (prodPoly B) := by
      apply Finset.sum_pos'
      · intro B hB
        exact mul_nonneg (he B (Finset.mem_of_mem_erase hB))
          (L_prodPoly_pos B).le
      · exact ⟨B₀, Finset.mem_erase.mpr ⟨hB₀A, hB₀U⟩,
          mul_pos hB₀pos (L_prodPoly_pos B₀)⟩
    have hLeq : L (prodPoly A)
        = e A * L (prodPoly A) + ∑ B ∈ U.erase A, e B * L (prodPoly B) := by
      have h := congrArg L hsplit
      rw [map_add, map_sum] at h
      simpa only [map_smul, smul_eq_mul] using h
    have heAlt : e A < 1 := by
      have h1 : e A * L (prodPoly A) < 1 * L (prodPoly A) := by
        linarith [hLeq, hrest_pos]
      exact lt_of_mul_lt_mul_right h1 hLA.le
    -- Divide through: a positive combination of `s_B`, `B ≠ A`.
    apply hW
    refine ⟨(U.erase A).filter (fun B => 0 < e B),
      fun B => e B / (1 - e A), ?_, ?_⟩
    · intro B hB
      rw [Finset.mem_filter] at hB
      obtain ⟨hBerase, hBpos⟩ := hB
      rw [Finset.mem_erase] at hBerase
      exact ⟨hUdeg B hBerase.2, hBerase.1, div_pos hBpos (by linarith)⟩
    · have hsum_erase : (∑ B ∈ U.erase A, e B • prodPoly B)
          = (1 - e A) • prodPoly A := by
        rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
        exact hsplit.symm
      have hfilter : (∑ B ∈ (U.erase A).filter (fun B => 0 < e B),
            (e B / (1 - e A)) • prodPoly B)
          = ∑ B ∈ U.erase A, (e B / (1 - e A)) • prodPoly B := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro B hBerase hBnot
        have hnotpos : ¬ 0 < e B := by
          intro hp
          exact hBnot (Finset.mem_filter.mpr ⟨hBerase, hp⟩)
        have heB : e B = 0 :=
          le_antisymm (le_of_not_gt hnotpos)
            (he B (Finset.mem_of_mem_erase hBerase))
        simp [heB]
      have hfactor : (∑ B ∈ U.erase A, (e B / (1 - e A)) • prodPoly B)
          = (1 - e A)⁻¹ • ∑ B ∈ U.erase A, e B • prodPoly B := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro B _
        rw [smul_smul, div_eq_mul_inv, mul_comm (e B)]
      rw [hfilter, hfactor, hsum_erase, smul_smul,
        inv_mul_cancel₀ (by linarith : (1 - e A) ≠ 0), one_smul]
  · -- No `B ≠ A` occurs with positive coefficient: `x` is a multiple of `s_A`.
    push Not at hcase
    have hc_zero : ∀ B ∈ S, B ≠ A → c B = 0 := by
      intro B hBS hBA
      have hBU : B ∈ U := by rw [hU]; exact Finset.mem_union_left T hBS
      have heB : e B = 0 :=
        le_antisymm (hcase B hBU hBA) (he B hBU)
      rw [hedef B] at heB
      simp only [hBS, ite_true] at heB
      have h2 : 0 ≤ (if B ∈ T then d B else 0) := by
        split_ifs with h
        · exact hd B h
        · exact le_rfl
      linarith [heB, hc B hBS, h2]
    refine ⟨(if A ∈ S then c A else 0 : ℝ), ?_, ?_⟩
    · split_ifs with h
      · exact hc A h
      · exact le_rfl
    · rw [hxeq]
      split_ifs with hAS
      · exact Finset.sum_eq_single A
          (fun B hBS hBA => by rw [hc_zero B hBS hBA, zero_smul])
          (fun h => absurd hAS h)
      · rw [zero_smul]
        apply Finset.sum_eq_zero
        intro B hBS
        rw [hc_zero B hBS (fun h => hAS (h ▸ hBS)), zero_smul]

/-! ### Extreme ray implies White-extreme, assuming non-proportionality -/

/-- **Extreme ray ⇒ White-extreme**, assuming non-proportionality of
distinct generators of total degree `N` (to be supplied by the main
assembly, e.g. from the interval-count / Lemma 2.1 route; note the
hypothesis as stated follows from `eq_and_eq_one_of_prodPoly_eq_smul`
in `SchurCone.Nonprop` if that module is imported).
Given a positive combination `s_A = ∑_{B ∈ S} c_B s_B` with `B ≠ A`,
split off one term `c_{B₀} s_{B₀}`; extremality makes it a multiple of
`s_A`, hence `s_{B₀}` is proportional to `s_A`, contradicting the
hypothesis.  (The empty combination is excluded since `s_A ≠ 0`.) -/
theorem whiteExtreme_of_extremeRay {N : ℕ} {A : Multiset Factor}
    (hnonprop : ∀ B, totalDegree B = N → B ≠ A →
      ∀ t : ℝ, prodPoly B ≠ t • prodPoly A)
    (hE : ExtremeRay N A) : WhiteExtreme N A := by
  rintro ⟨S, c, hS, hdecomp⟩
  obtain ⟨B₀, hB₀⟩ : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp at hdecomp
      exact absurd hdecomp hE.1
    · exact h
  obtain ⟨hdeg, hne, hpos⟩ := hS B₀ hB₀
  have hxmem : c B₀ • prodPoly B₀ ∈ cone N :=
    smul_prodPoly_mem_cone hpos.le hdeg
  have hymem : (∑ B ∈ S.erase B₀, c B • prodPoly B) ∈ cone N :=
    sum_prodPoly_mem_cone
      (fun B hB => (hS B (Finset.mem_of_mem_erase hB)).1)
      (fun B hB => (hS B (Finset.mem_of_mem_erase hB)).2.2.le)
  have hsum : prodPoly A
      = c B₀ • prodPoly B₀ + ∑ B ∈ S.erase B₀, c B • prodPoly B := by
    rw [hdecomp]
    exact (Finset.add_sum_erase S (fun B => c B • prodPoly B) hB₀).symm
  obtain ⟨α, -, hx⟩ := hE.2.2 _ hxmem _ hymem hsum
  apply hnonprop B₀ hdeg hne (α / c B₀)
  have hc0 : c B₀ ≠ 0 := ne_of_gt hpos
  calc prodPoly B₀ = (c B₀)⁻¹ • (c B₀ • prodPoly B₀) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = (α / c B₀) • prodPoly A := by
        rw [hx, smul_smul, div_eq_mul_inv, mul_comm α]

/-- Extreme ray iff White-extreme, assuming
non-proportionality of distinct generators of total degree `N`. -/
theorem extremeRay_iff_whiteExtreme {N : ℕ} {A : Multiset Factor}
    (hA : totalDegree A = N)
    (hnonprop : ∀ B, totalDegree B = N → B ≠ A →
      ∀ t : ℝ, prodPoly B ≠ t • prodPoly A) :
    ExtremeRay N A ↔ WhiteExtreme N A :=
  ⟨whiteExtreme_of_extremeRay hnonprop,
    extremeRay_of_whiteExtreme hA⟩

/-! ### Necessity corollary -/

/-- A non-nested `B` is not White-extreme: the replacement decomposition
`s_B = s_{B'} + s_{B''}` is a positive combination of generators
different from `B` (coefficient `2` if `B' = B''`). -/
theorem not_whiteExtreme_of_not_nested {N : ℕ} {B : Multiset Factor}
    (hdeg : totalDegree B = N) (hB : ¬ Nested B) :
    ¬ WhiteExtreme N B := by
  obtain ⟨B', B'', hdeg', hdeg'', hprod, -, -, hne', hne''⟩ :=
    exists_replacement_of_not_nested hB
  intro hW
  apply hW
  classical
  refine ⟨{B', B''},
    fun X => (if X = B' then 1 else 0) + (if X = B'' then 1 else 0), ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · refine ⟨by rw [hdeg', hdeg], hne', ?_⟩
      dsimp only
      simp only [ite_true]
      split_ifs <;> norm_num
    · refine ⟨by rw [hdeg'', hdeg], hne'', ?_⟩
      dsimp only
      simp only [ite_true]
      split_ifs <;> norm_num
  · by_cases h : B' = B''
    · subst h
      rw [hprod]
      simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        Finset.sum_singleton]
      simp only [ite_true]
      module
    · rw [Finset.sum_pair h]
      simp [h, Ne.symm h, hprod]

/-- A non-nested `B` does not span an extreme ray, assuming
non-proportionality of distinct generators of total degree `N`. -/
theorem not_extremeRay_of_not_nested {N : ℕ} {B : Multiset Factor}
    (hdeg : totalDegree B = N)
    (hnonprop : ∀ C, totalDegree C = N → C ≠ B →
      ∀ t : ℝ, prodPoly C ≠ t • prodPoly B)
    (hB : ¬ Nested B) : ¬ ExtremeRay N B :=
  fun hE => not_whiteExtreme_of_not_nested hdeg hB
    (whiteExtreme_of_extremeRay hnonprop hE)

end SchurCone
