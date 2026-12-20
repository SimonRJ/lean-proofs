module

public import Stanley06.Basic

@[expose] public section

/-!
# Homology vanishing from a matching certificate

A *matching* on a complex `Δ` is given by a function `move` assigning to
each face `σ` a vertex `move σ`; the partner of `σ` is `σ` with `move σ`
toggled.  If the matching pairs up all faces of cardinality `≤ K` with a
face of cardinality `≤ K + 1` (`MoveOK`), and the associated gradient
steps strictly decrease a rank function (`RankOK`), then the augmented
chain complex has a contraction in degrees `≤ K`: with `h₀` the usual
discrete-Morse homotopy (send a lower face to its partner, kill upper
faces) and `A = id - d h₀ - h₀ d`, the operator `A` lowers rank, so
`s = h₀ (id + A + ⋯ + A^{N-1})` satisfies `d s + s d = id` in degrees
`≤ K`, and reduced homology vanishes there.

This reduces Cohen–Macaulayness of a concrete complex to finite
certificate data (`move`, `rank` tables for each link) checked by a
Boolean checker; see the design report.  The generic argument here is
independent of the concrete complex.
-/

namespace Stanley06

variable {V : Type*} [DecidableEq V] {Δ : Complex V}

/-- Extend a chain by zero to all finsets. -/
def chainExt {n : ℕ} (z : Chain Δ n) : Finset V → ℤ :=
  fun σ => if h : σ ∈ Δ.facesOfCard n then z ⟨σ, h⟩ else 0

theorem chainExt_apply {n : ℕ} (z : Chain Δ n) {σ : Finset V}
    (h : σ ∈ Δ.facesOfCard n) : chainExt z σ = z ⟨σ, h⟩ := by
  simp [chainExt, h]

theorem chainExt_eq_zero {n : ℕ} (z : Chain Δ n) {σ : Finset V}
    (h : σ ∉ Δ.facesOfCard n) : chainExt z σ = 0 := by
  simp [chainExt, h]

theorem chainExt_zero {n : ℕ} (σ : Finset V) : chainExt (0 : Chain Δ n) σ = 0 := by
  by_cases h : σ ∈ Δ.facesOfCard n <;> simp [chainExt, h]

theorem chainExt_add {n : ℕ} (z w : Chain Δ n) (σ : Finset V) :
    chainExt (z + w) σ = chainExt z σ + chainExt w σ := by
  by_cases h : σ ∈ Δ.facesOfCard n <;> simp [chainExt, h, Pi.add_apply]

theorem chainExt_sub {n : ℕ} (z w : Chain Δ n) (σ : Finset V) :
    chainExt (z - w) σ = chainExt z σ - chainExt w σ := by
  by_cases h : σ ∈ Δ.facesOfCard n <;> simp [chainExt, h, Pi.sub_apply]

theorem chainExt_sum {ι : Type*} {n : ℕ} (s : Finset ι) (w : ι → Chain Δ n)
    (σ : Finset V) : chainExt (∑ k ∈ s, w k) σ = ∑ k ∈ s, chainExt (w k) σ := by
  by_cases h : σ ∈ Δ.facesOfCard n <;>
    simp [chainExt, h, Finset.sum_apply]

variable [LinearOrder V] [Fintype V]

/-- The boundary map, written as a sum over all vertices using `chainExt`. -/
theorem boundary_apply_ext (n : ℕ) (z : Chain Δ (n + 1))
    (τ : {σ // σ ∈ Δ.facesOfCard n}) :
    boundary Δ n z τ =
      ∑ u : V, if u ∉ τ.1 then sign τ.1 u * chainExt z (insert u τ.1) else 0 := by
  have hτcard : τ.1.card = n := ((Complex.mem_facesOfCard Δ).mp τ.2).2
  unfold boundary
  trans ∑ v ∈ (Finset.univ.filter
      (fun v => v ∉ τ.1 ∧ insert v τ.1 ∈ Δ.faces)).attach,
      (if v.1 ∉ τ.1 then sign τ.1 v.1 * chainExt z (insert v.1 τ.1) else 0)
  · apply Finset.sum_congr rfl
    intro v _
    obtain ⟨hu, hface⟩ := (Finset.mem_filter.mp v.2).2
    have hmem : insert v.1 τ.1 ∈ Δ.facesOfCard (n + 1) := by
      rw [Complex.mem_facesOfCard]
      exact ⟨hface, by rw [Finset.card_insert_of_notMem hu, hτcard]⟩
    rw [ite_eq_left hu, chainExt_apply z hmem]
  · rw [Finset.sum_attach _ (fun u => if u ∉ τ.1 then sign τ.1 u * chainExt z (insert u τ.1) else 0),
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∉ τ.1
    · by_cases hface : insert u τ.1 ∈ Δ.faces
      · simp [hu, hface]
      · have hmem : insert u τ.1 ∉ Δ.facesOfCard (n + 1) := by
          rw [Complex.mem_facesOfCard]
          exact fun h => hface h.1
        simp [hu, hface, chainExt_eq_zero z hmem]
    · simp [hu]

omit [Fintype V] in
theorem sign_insert {τ : Finset V} {u w : V} (hu : u ∉ τ) (_huw : u ≠ w) :
    sign (insert u τ) w = if u < w then -sign τ w else sign τ w := by
  unfold sign
  rw [Finset.filter_insert]
  by_cases h : u < w
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_filter, not_and]
      exact fun huτ _ => hu huτ), pow_succ]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

omit [Fintype V] in
theorem sign_antisymm {τ : Finset V} {u w : V} (hu : u ∉ τ) (hw : w ∉ τ)
    (huw : u ≠ w) :
    sign τ u * sign (insert u τ) w + sign τ w * sign (insert w τ) u = 0 := by
  rw [sign_insert hu huw, sign_insert hw (Ne.symm huw)]
  rcases lt_or_gt_of_ne huw with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
    ring
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
    ring

/-- The boundary of a boundary is zero. -/
theorem boundary_boundary (n : ℕ) (z : Chain Δ (n + 2))
    (τ : {σ // σ ∈ Δ.facesOfCard n}) :
    boundary Δ n (boundary Δ (n + 1) z) τ = 0 := by
  have hτcard : τ.1.card = n := ((Complex.mem_facesOfCard Δ).mp τ.2).2
  have hτface : τ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp τ.2).1
  -- Expand as a double sum over ordered pairs of distinct added vertices.
  have hexpand : boundary Δ n (boundary Δ (n + 1) z) τ =
      ∑ u : V, ∑ w : V,
        if u ∉ τ.1 ∧ w ∉ insert u τ.1 then
          sign τ.1 u * (sign (insert u τ.1) w * chainExt z (insert w (insert u τ.1)))
        else 0 := by
    rw [boundary_apply_ext]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∉ τ.1
    · rw [ite_eq_left hu]
      by_cases hface : insert u τ.1 ∈ Δ.facesOfCard (n + 1)
      · rw [chainExt_apply _ hface, boundary_apply_ext, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w ∉ insert u τ.1
        · rw [ite_eq_left hw, ite_eq_left ⟨hu, hw⟩]
        · rw [ite_eq_right hw, ite_eq_right (fun h => hw h.2), mul_zero]
      · rw [chainExt_eq_zero _ hface, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro w _
        by_cases hw : w ∉ insert u τ.1
        · rw [ite_eq_left ⟨hu, hw⟩]
          have hnot : insert w (insert u τ.1) ∉ Δ.facesOfCard (n + 2) := by
            intro hmem
            apply hface
            rw [Complex.mem_facesOfCard] at hmem ⊢
            refine ⟨Δ.downward hmem.1 ?_, by
              rw [Finset.card_insert_of_notMem hu, hτcard]⟩
            exact Finset.subset_insert w _
          rw [chainExt_eq_zero _ hnot, mul_zero, mul_zero]
        · rw [ite_eq_right (fun h => hw h.2)]
    · rw [ite_eq_right hu]
      symm
      apply Finset.sum_eq_zero
      intro w _
      rw [ite_eq_right (fun h => hu h.1)]
  rw [hexpand]
  -- The double sum equals its own negation, by swapping the two vertices.
  set F : V → V → ℤ := fun u w =>
    if u ∉ τ.1 ∧ w ∉ insert u τ.1 then
      sign τ.1 u * (sign (insert u τ.1) w * chainExt z (insert w (insert u τ.1)))
    else 0 with hF
  have hneg : ∀ u w : V, F w u = -F u w := by
    intro u w
    by_cases h1 : u ∉ τ.1 ∧ w ∉ insert u τ.1
    · have hw : w ∉ τ.1 := fun h => h1.2 (Finset.mem_insert_of_mem h)
      have huw : u ≠ w := fun h => h1.2 (h ▸ Finset.mem_insert_self u τ.1)
      have h2 : w ∉ τ.1 ∧ u ∉ insert w τ.1 := by
        refine ⟨hw, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨huw, h1.1⟩
      simp only [hF, ite_eq_left h1, ite_eq_left h2]
      rw [Finset.insert_comm w u τ.1]
      have hsign := sign_antisymm h1.1 hw huw
      have : sign τ.1 w * (sign (insert w τ.1) u * chainExt z (insert u (insert w τ.1)))
          = (sign τ.1 w * sign (insert w τ.1) u) * chainExt z (insert u (insert w τ.1)) := by
        ring
      rw [this]
      have h2' : sign τ.1 u * (sign (insert u τ.1) w * chainExt z (insert u (insert w τ.1)))
          = (sign τ.1 u * sign (insert u τ.1) w) * chainExt z (insert u (insert w τ.1)) := by
        ring
      rw [h2']
      have := congrArg (· * chainExt z (insert u (insert w τ.1))) hsign
      simp only [zero_mul, add_mul] at this
      linarith
    · have h2 : ¬ (w ∉ τ.1 ∧ u ∉ insert w τ.1) := by
        intro h2
        apply h1
        have hu : u ∉ τ.1 := fun h => h2.2 (Finset.mem_insert_of_mem h)
        refine ⟨hu, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => h2.2 (h ▸ Finset.mem_insert_self w τ.1), h2.1⟩
      simp only [hF, ite_eq_right h2, ite_eq_right h1, neg_zero]
  have hswap : (∑ u : V, ∑ w : V, F u w) = ∑ u : V, ∑ w : V, F w u :=
    Finset.sum_comm
  have hself : (∑ u : V, ∑ w : V, F u w) = -(∑ u : V, ∑ w : V, F u w) := by
    calc (∑ u : V, ∑ w : V, F u w) = ∑ u : V, ∑ w : V, F w u := hswap
      _ = ∑ u : V, ∑ w : V, (-F u w) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => hneg u w
      _ = -(∑ u : V, ∑ w : V, F u w) := by simp [Finset.sum_neg_distrib]
  linarith

theorem boundary_zero (n : ℕ) (τ : {σ // σ ∈ Δ.facesOfCard n}) :
    boundary Δ n (0 : Chain Δ (n + 1)) τ = 0 := by
  rw [boundary_apply_ext]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : u ∉ τ.1 <;> simp [hu, chainExt_zero]

theorem boundary_add (n : ℕ) (z w : Chain Δ (n + 1))
    (τ : {σ // σ ∈ Δ.facesOfCard n}) :
    boundary Δ n (z + w) τ = boundary Δ n z τ + boundary Δ n w τ := by
  rw [boundary_apply_ext, boundary_apply_ext, boundary_apply_ext,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∉ τ.1 <;> simp [hu, chainExt_add, mul_add]

theorem boundary_sub (n : ℕ) (z w : Chain Δ (n + 1))
    (τ : {σ // σ ∈ Δ.facesOfCard n}) :
    boundary Δ n (z - w) τ = boundary Δ n z τ - boundary Δ n w τ := by
  rw [boundary_apply_ext, boundary_apply_ext, boundary_apply_ext,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∉ τ.1 <;> simp [hu, chainExt_sub, mul_sub]

theorem boundary_sum {ι : Type*} (n : ℕ) (s : Finset ι) (w : ι → Chain Δ (n + 1))
    (τ : {σ // σ ∈ Δ.facesOfCard n}) :
    boundary Δ n (∑ k ∈ s, w k) τ = ∑ k ∈ s, boundary Δ n (w k) τ := by
  rw [boundary_apply_ext]
  have hterm : ∀ u : V,
      (if u ∉ τ.1 then sign τ.1 u * chainExt (∑ k ∈ s, w k) (insert u τ.1) else 0) =
        ∑ k ∈ s, if u ∉ τ.1 then sign τ.1 u * chainExt (w k) (insert u τ.1) else 0 := by
    intro u
    by_cases hu : u ∉ τ.1 <;> simp [hu, chainExt_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [boundary_apply_ext]

/-! ## Matchings and the discrete-Morse homotopy `h₀` -/

/-- The partner of a face under a matching given by `move`: toggle `move σ`. -/
def partner (move : Finset V → V) (σ : Finset V) : Finset V :=
  if move σ ∈ σ then σ.erase (move σ) else insert (move σ) σ

/-- The matching pairs every face of cardinality `≤ K` with another face,
with the same `move` vertex. -/
def MoveOK (Δ : Complex V) (move : Finset V → V) (K : ℕ) : Prop :=
  ∀ σ ∈ Δ.faces, σ.card ≤ K →
    partner move σ ∈ Δ.faces ∧ move (partner move σ) = move σ

/-- Every gradient step from a face of cardinality `≤ K` strictly
increases rank when read from output to input (equivalently, `A` lowers
the rank of the support).  The three clauses are the `d h₀` off-diagonal
steps, the `d h₀` diagonal identification, and the `h₀ d` off-diagonal
steps. -/
def RankOK (Δ : Complex V) (move : Finset V → V) (rank : Finset V → ℕ)
    (K : ℕ) : Prop :=
  ∀ τ ∈ Δ.faces, τ.card ≤ K →
    (∀ u ∉ τ, insert u τ ∈ Δ.faces → move (insert u τ) ∈ insert u τ →
      partner move (insert u τ) ≠ τ →
      rank τ < rank (partner move (insert u τ))) ∧
    (∀ u ∉ τ, insert u τ ∈ Δ.faces → partner move (insert u τ) = τ →
      move τ = u) ∧
    (move τ ∈ τ → ∀ u ∉ τ.erase (move τ), u ≠ move τ →
      insert u (τ.erase (move τ)) ∈ Δ.faces →
      rank τ < rank (insert u (τ.erase (move τ))))

/-- Ranks of faces of cardinality `≤ K` are bounded by `N`. -/
def RankBound (Δ : Complex V) (rank : Finset V → ℕ) (K N : ℕ) : Prop :=
  ∀ σ ∈ Δ.faces, σ.card ≤ K → rank σ < N

/-- The discrete-Morse homotopy: a lower face `σ` (with `move σ ∉ σ`)
is sent to its partner with the boundary sign; upper faces are killed. -/
def h0 (move : Finset V → V) (n : ℕ) (z : Chain Δ n) : Chain Δ (n + 1) :=
  fun ρ => ∑ σ : {σ // σ ∈ Δ.facesOfCard n},
    if partner move σ.1 = ρ.1 ∧ move σ.1 ∉ σ.1 then
      sign σ.1 (move σ.1) * z σ
    else 0

omit [LinearOrder V] [Fintype V] in
theorem partner_of_mem {move : Finset V → V} {σ : Finset V} (h : move σ ∈ σ) :
    partner move σ = σ.erase (move σ) := by
  simp [partner, h]

omit [LinearOrder V] [Fintype V] in
theorem partner_of_notMem {move : Finset V → V} {σ : Finset V} (h : move σ ∉ σ) :
    partner move σ = insert (move σ) σ := by
  simp [partner, h]

omit [Fintype V] in
theorem h0_apply_of_upper {move : Finset V → V} {rank : Finset V → ℕ} {K n : ℕ}
    (hmove : MoveOK Δ move K) (hrank : RankOK Δ move rank K) (hn : n ≤ K)
    (z : Chain Δ n)
    (ρ : {σ // σ ∈ Δ.facesOfCard (n + 1)}) (hρ : move ρ.1 ∈ ρ.1) :
    h0 move n z ρ =
      sign (partner move ρ.1) (move ρ.1) *
        z ⟨partner move ρ.1, by
          rw [Complex.mem_facesOfCard, partner_of_mem hρ]
          have hρcard : ρ.1.card = n + 1 := ((Complex.mem_facesOfCard Δ).mp ρ.2).2
          have hρface : ρ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp ρ.2).1
          exact ⟨Δ.downward hρface (Finset.erase_subset _ _), by
            rw [Finset.card_erase_of_mem hρ, hρcard]
            omega⟩⟩ := by
  have hρcard : ρ.1.card = n + 1 := ((Complex.mem_facesOfCard Δ).mp ρ.2).2
  have hρface : ρ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp ρ.2).1
  have hτ0eq : partner move ρ.1 = ρ.1.erase (move ρ.1) := partner_of_mem hρ
  have hτ0face : partner move ρ.1 ∈ Δ.faces := by
    rw [hτ0eq]
    exact Δ.downward hρface (Finset.erase_subset _ _)
  have hτ0card : (partner move ρ.1).card = n := by
    rw [hτ0eq, Finset.card_erase_of_mem hρ, hρcard]
    omega
  have hτ0mem : partner move ρ.1 ∈ Δ.facesOfCard n := by
    rw [Complex.mem_facesOfCard]
    exact ⟨hτ0face, hτ0card⟩
  have hmoveτ0 : move (partner move ρ.1) = move ρ.1 := by
    apply (hrank (partner move ρ.1) hτ0face (by rw [hτ0card]; exact hn)).2.1
      (move ρ.1)
    · rw [hτ0eq]
      exact Finset.notMem_erase _ _
    · rw [hτ0eq, Finset.insert_erase hρ]
      exact hρface
    · rw [hτ0eq, Finset.insert_erase hρ]
      exact hτ0eq
  have hτ0lower : move (partner move ρ.1) ∉ partner move ρ.1 := by
    rw [hmoveτ0, hτ0eq]
    exact Finset.notMem_erase _ _
  have hpartnerτ0 : partner move (partner move ρ.1) = ρ.1 := by
    rw [partner_of_notMem hτ0lower, hmoveτ0, hτ0eq, Finset.insert_erase hρ]
  trans sign (partner move ρ.1) (move (partner move ρ.1)) *
      z ⟨partner move ρ.1, hτ0mem⟩
  · unfold h0
    have hterm : (if partner move (partner move ρ.1) = ρ.1 ∧
          move (partner move ρ.1) ∉ partner move ρ.1 then
          sign (partner move ρ.1) (move (partner move ρ.1)) *
            z ⟨partner move ρ.1, hτ0mem⟩
        else 0) =
        sign (partner move ρ.1) (move (partner move ρ.1)) *
          z ⟨partner move ρ.1, hτ0mem⟩ :=
      ite_eq_left ⟨hpartnerτ0, hτ0lower⟩
    rw [← hterm]
    apply Finset.sum_eq_single (⟨partner move ρ.1, hτ0mem⟩ :
      {σ // σ ∈ Δ.facesOfCard n})
    · intro σ _ hσne
      by_cases hcond : partner move σ.1 = ρ.1 ∧ move σ.1 ∉ σ.1
      · exfalso
        apply hσne
        apply Subtype.ext
        have hσface : σ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp σ.2).1
        have hσcard : σ.1.card = n := ((Complex.mem_facesOfCard Δ).mp σ.2).2
        have hmoveσ : move ρ.1 = move σ.1 := by
          have h := (hmove σ.1 hσface (by rw [hσcard]; exact hn)).2
          rw [hcond.1] at h
          exact h
        have hσeq : σ.1 = ρ.1.erase (move ρ.1) := by
          rw [hmoveσ, ← hcond.1, partner_of_notMem hcond.2,
            Finset.erase_insert hcond.2]
        rw [hσeq, ← hτ0eq]
      · rw [ite_eq_right hcond]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hmoveτ0]

omit [Fintype V] in
theorem h0_apply_of_lower {move : Finset V → V} {K n : ℕ}
    (hmove : MoveOK Δ move K) (hn : n ≤ K) (z : Chain Δ n)
    (ρ : {σ // σ ∈ Δ.facesOfCard (n + 1)}) (hρ : move ρ.1 ∉ ρ.1) :
    h0 move n z ρ = 0 := by
  unfold h0
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hcond : partner move σ.1 = ρ.1 ∧ move σ.1 ∉ σ.1
  · exfalso
    have hσface : σ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp σ.2).1
    have hσcard : σ.1.card = n := ((Complex.mem_facesOfCard Δ).mp σ.2).2
    have h := (hmove σ.1 hσface (by rw [hσcard]; exact hn)).2
    rw [hcond.1] at h
    apply hρ
    rw [h, ← hcond.1, partner_of_notMem hcond.2]
    exact Finset.mem_insert_self _ _
  · rw [ite_eq_right hcond]

omit [Fintype V] in
theorem h0_zero {move : Finset V → V} (n : ℕ) : h0 move n (0 : Chain Δ n) = 0 := by
  funext ρ
  simp [h0]

omit [Fintype V] in
theorem h0_add {move : Finset V → V} (n : ℕ) (z w : Chain Δ n) :
    h0 move n (z + w) = h0 move n z + h0 move n w := by
  funext ρ
  unfold h0
  rw [Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hcond : partner move σ.1 = ρ.1 ∧ move σ.1 ∉ σ.1 <;>
    simp [hcond, mul_add, Pi.add_apply]

omit [Fintype V] in
theorem h0_sub {move : Finset V → V} (n : ℕ) (z w : Chain Δ n) :
    h0 move n (z - w) = h0 move n z - h0 move n w := by
  funext ρ
  unfold h0
  rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hcond : partner move σ.1 = ρ.1 ∧ move σ.1 ∉ σ.1 <;>
    simp [hcond, mul_sub, Pi.sub_apply]


/-! ## The operator `A = id - d h₀ - h₀ d` and the contraction `s` -/

/-- `A = id - d h₀ - h₀ d` in degree `n` (no `h₀ d` term in degree `0`). -/
def Aop (move : Finset V → V) : (n : ℕ) → Chain Δ n → Chain Δ n
  | 0, z => z - boundary Δ 0 (h0 move 0 z)
  | n + 1, z => z - boundary Δ (n + 1) (h0 move (n + 1) z) -
      h0 move n (boundary Δ n z)

/-- The contraction `s = h₀ (id + A + ⋯ + A^{N-1})`. -/
def sop (move : Finset V → V) (N n : ℕ) (z : Chain Δ n) : Chain Δ (n + 1) :=
  ∑ k ∈ Finset.range N, h0 move n ((Aop move n)^[k] z)

/-- Evaluation of `d h₀` at a face `τ` whose rank is at least the support
bound of `w`: it is `w τ` if `τ` is lower (the diagonal term) and `0`
if `τ` is upper. -/
theorem boundary_h0_apply {move : Finset V → V} {rank : Finset V → ℕ} {K n : ℕ}
    (hmove : MoveOK Δ move K) (hrank : RankOK Δ move rank K) (hn : n ≤ K)
    (w : Chain Δ n) (M : ℕ)
    (hw : ∀ σ : {σ // σ ∈ Δ.facesOfCard n}, M < rank σ.1 → w σ = 0)
    (τ : {σ // σ ∈ Δ.facesOfCard n}) (hτ : M ≤ rank τ.1) :
    boundary Δ n (h0 move n w) τ = if move τ.1 ∈ τ.1 then 0 else w τ := by
  have hτface : τ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp τ.2).1
  have hτcard : τ.1.card = n := ((Complex.mem_facesOfCard Δ).mp τ.2).2
  have hterm : ∀ u : V, u ≠ move τ.1 →
      (if u ∉ τ.1 then sign τ.1 u * chainExt (h0 move n w) (insert u τ.1)
       else 0) = 0 := by
    intro u hu_ne
    by_cases hu : u ∉ τ.1
    · rw [ite_eq_left hu]
      by_cases hface : insert u τ.1 ∈ Δ.facesOfCard (n + 1)
      · rw [chainExt_apply _ hface]
        by_cases hρ : move (insert u τ.1) ∈ insert u τ.1
        · rw [h0_apply_of_upper hmove hrank hn w ⟨insert u τ.1, hface⟩ hρ]
          have hface' : insert u τ.1 ∈ Δ.faces :=
            ((Complex.mem_facesOfCard Δ).mp hface).1
          have hpartner_ne : partner move (insert u τ.1) ≠ τ.1 := by
            intro hp
            apply hu_ne
            exact ((hrank τ.1 hτface (by rw [hτcard]; exact hn)).2.1 u hu
              hface' hp).symm
          have hranklt : rank τ.1 < rank (partner move (insert u τ.1)) :=
            (hrank τ.1 hτface (by rw [hτcard]; exact hn)).1 u hu hface' hρ
              hpartner_ne
          rw [hw _ (lt_of_le_of_lt hτ hranklt)]
          simp
        · rw [h0_apply_of_lower hmove hn w ⟨insert u τ.1, hface⟩ hρ]
          simp
      · rw [chainExt_eq_zero _ hface]
        simp
    · rw [ite_eq_right hu]
  rw [boundary_apply_ext]
  by_cases hτu : move τ.1 ∈ τ.1
  · rw [ite_eq_left hτu]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu_eq : u = move τ.1
    · subst hu_eq
      rw [ite_eq_right (not_not_intro hτu)]
    · exact hterm u hu_eq
  · rw [ite_eq_right hτu]
    have hdiag : (if move τ.1 ∉ τ.1 then
          sign τ.1 (move τ.1) *
            chainExt (h0 move n w) (insert (move τ.1) τ.1)
        else 0) = w τ := by
      rw [ite_eq_left hτu]
      have hpartner_eq : insert (move τ.1) τ.1 = partner move τ.1 :=
        (partner_of_notMem hτu).symm
      have hface : insert (move τ.1) τ.1 ∈ Δ.facesOfCard (n + 1) := by
        rw [Complex.mem_facesOfCard, hpartner_eq]
        refine ⟨(hmove τ.1 hτface (by rw [hτcard]; exact hn)).1, ?_⟩
        rw [← hpartner_eq, Finset.card_insert_of_notMem hτu, hτcard]
      rw [chainExt_apply _ hface]
      have hmoveρ : move (insert (move τ.1) τ.1) = move τ.1 := by
        rw [hpartner_eq]
        exact (hmove τ.1 hτface (by rw [hτcard]; exact hn)).2
      have hρ : move (insert (move τ.1) τ.1) ∈ insert (move τ.1) τ.1 := by
        rw [hmoveρ]
        exact Finset.mem_insert_self _ _
      rw [h0_apply_of_upper hmove hrank hn w ⟨insert (move τ.1) τ.1, hface⟩ hρ]
      have hpartnerρ : partner move (insert (move τ.1) τ.1) = τ.1 := by
        rw [partner_of_mem hρ, hmoveρ, Finset.erase_insert hτu]
      show sign τ.1 (move τ.1) *
            (sign (partner move (insert (move τ.1) τ.1))
              (move (insert (move τ.1) τ.1)) *
              w ⟨partner move (insert (move τ.1) τ.1), by
                rw [hpartnerρ]
                exact τ.2⟩) = w τ
      simp only [hpartnerρ, hmoveρ, ← mul_assoc, sign_sq, one_mul]
    rw [← hdiag]
    apply Finset.sum_eq_single (move τ.1)
    · intro u _ hu_ne
      exact hterm u hu_ne
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Evaluation of `h₀ d` at a face `τ` of cardinality `n + 1` whose rank
is at least the support bound of `w`: it is `w τ` if `τ` is upper and
`0` if `τ` is lower. -/
theorem h0_boundary_apply {move : Finset V → V} {rank : Finset V → ℕ} {K n : ℕ}
    (hmove : MoveOK Δ move K) (hrank : RankOK Δ move rank K) (hn : n + 1 ≤ K)
    (w : Chain Δ (n + 1)) (M : ℕ)
    (hw : ∀ σ : {σ // σ ∈ Δ.facesOfCard (n + 1)}, M < rank σ.1 → w σ = 0)
    (τ : {σ // σ ∈ Δ.facesOfCard (n + 1)}) (hτ : M ≤ rank τ.1) :
    h0 move n (boundary Δ n w) τ = if move τ.1 ∈ τ.1 then w τ else 0 := by
  have hτface : τ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp τ.2).1
  have hτcard : τ.1.card = n + 1 := ((Complex.mem_facesOfCard Δ).mp τ.2).2
  by_cases hτu : move τ.1 ∈ τ.1
  · rw [ite_eq_left hτu,
      h0_apply_of_upper hmove hrank (Nat.le_of_succ_le hn) (boundary Δ n w) τ hτu,
      boundary_apply_ext, Finset.mul_sum]
    have hτ0eq : partner move τ.1 = τ.1.erase (move τ.1) := partner_of_mem hτu
    have hdiag : sign (partner move τ.1) (move τ.1) *
          (if move τ.1 ∉ partner move τ.1 then
            sign (partner move τ.1) (move τ.1) *
              chainExt w (insert (move τ.1) (partner move τ.1))
          else 0) = w τ := by
      have hv : move τ.1 ∉ partner move τ.1 := by
        rw [hτ0eq]
        exact Finset.notMem_erase _ _
      have hinsert : insert (move τ.1) (partner move τ.1) = τ.1 := by
        rw [hτ0eq, Finset.insert_erase hτu]
      rw [ite_eq_left hv, hinsert, chainExt_apply _ τ.2, ← mul_assoc, sign_sq,
        one_mul]
    rw [← hdiag]
    apply Finset.sum_eq_single (move τ.1)
    · intro u _ hu_ne
      by_cases hu : u ∉ partner move τ.1
      · rw [ite_eq_left hu]
        by_cases hface : insert u (partner move τ.1) ∈ Δ.facesOfCard (n + 1)
        · rw [chainExt_apply _ hface]
          have hface' : insert u (partner move τ.1) ∈ Δ.faces :=
            ((Complex.mem_facesOfCard Δ).mp hface).1
          have hranklt : rank τ.1 < rank (insert u (partner move τ.1)) := by
            rw [hτ0eq]
            refine (hrank τ.1 hτface (by rw [hτcard]; exact hn)).2.2 hτu u ?_
              hu_ne ?_
            · rw [hτ0eq] at hu
              exact hu
            · rw [hτ0eq] at hface'
              exact hface'
          rw [hw _ (lt_of_le_of_lt hτ hranklt)]
          simp
        · rw [chainExt_eq_zero _ hface]
          simp
      · rw [ite_eq_right hu, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hτu,
      h0_apply_of_lower hmove (Nat.le_of_succ_le hn) (boundary Δ n w) τ hτu]

/-- `A` lowers the rank of the support: if `w` is supported in rank
`≤ M`, then `A w` vanishes at faces of rank `≥ M`. -/
theorem Aop_apply_eq_zero {move : Finset V → V} {rank : Finset V → ℕ} {K n : ℕ}
    (hmove : MoveOK Δ move K) (hrank : RankOK Δ move rank K) (hn : n ≤ K)
    (w : Chain Δ n) (M : ℕ)
    (hw : ∀ σ : {σ // σ ∈ Δ.facesOfCard n}, M < rank σ.1 → w σ = 0)
    (τ : {σ // σ ∈ Δ.facesOfCard n}) (hτ : M ≤ rank τ.1) :
    Aop move n w τ = 0 := by
  cases n with
  | zero =>
    have hτcard : τ.1.card = 0 := ((Complex.mem_facesOfCard Δ).mp τ.2).2
    have hτu : move τ.1 ∉ τ.1 := by
      rw [Finset.card_eq_zero.mp hτcard]
      simp
    show (w - boundary Δ 0 (h0 move 0 w)) τ = 0
    rw [Pi.sub_apply, boundary_h0_apply hmove hrank hn w M hw τ hτ,
      ite_eq_right hτu, sub_self]
  | succ n =>
    show (w - boundary Δ (n + 1) (h0 move (n + 1) w) -
      h0 move n (boundary Δ n w)) τ = 0
    rw [Pi.sub_apply, Pi.sub_apply,
      boundary_h0_apply hmove hrank hn w M hw τ hτ,
      h0_boundary_apply hmove hrank hn w M hw τ hτ]
    by_cases hτu : move τ.1 ∈ τ.1 <;> simp [hτu]


/-- Iterating `A` enough times kills every chain, by the rank bound. -/
theorem Aop_iterate_apply_eq_zero {move : Finset V → V} {rank : Finset V → ℕ}
    {K N n : ℕ}
    (hmove : MoveOK Δ move K) (hrank : RankOK Δ move rank K)
    (hbound : RankBound Δ rank K N) (hn : n ≤ K) (z : Chain Δ n) :
    ∀ k : ℕ, ∀ τ : {σ // σ ∈ Δ.facesOfCard n},
      N ≤ rank τ.1 + k → ((Aop move n)^[k] z) τ = 0 := by
  intro k
  induction k with
  | zero =>
    intro τ h
    exfalso
    have hτface : τ.1 ∈ Δ.faces := ((Complex.mem_facesOfCard Δ).mp τ.2).1
    have hτcard : τ.1.card = n := ((Complex.mem_facesOfCard Δ).mp τ.2).2
    have hlt := hbound τ.1 hτface (by rw [hτcard]; exact hn)
    simp at h
    omega
  | succ k ih =>
    intro τ h
    rw [Function.iterate_succ_apply']
    apply Aop_apply_eq_zero hmove hrank hn _ (rank τ.1) _ τ le_rfl
    intro σ hσ
    apply ih σ
    omega

theorem Aop_iterate_N_eq_zero {move : Finset V → V} {rank : Finset V → ℕ}
    {K N n : ℕ}
    (hmove : MoveOK Δ move K) (hrank : RankOK Δ move rank K)
    (hbound : RankBound Δ rank K N) (hn : n ≤ K) (z : Chain Δ n) :
    (Aop move n)^[N] z = 0 := by
  funext τ
  apply Aop_iterate_apply_eq_zero hmove hrank hbound hn z N τ
  omega

/-- `A` preserves cycles. -/
theorem boundary_Aop_iterate_eq_zero (move : Finset V → V) {n : ℕ}
    (z : Chain Δ (n + 1)) (hz : boundary Δ n z = 0) :
    ∀ k : ℕ, boundary Δ n ((Aop move (n + 1))^[k] z) = 0 := by
  intro k
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show boundary Δ n ((Aop move (n + 1))^[k] z -
        boundary Δ (n + 1) (h0 move (n + 1) ((Aop move (n + 1))^[k] z)) -
        h0 move n (boundary Δ n ((Aop move (n + 1))^[k] z))) = 0
    funext τ
    rw [boundary_sub, boundary_sub, boundary_boundary, ih, h0_zero]
    simp [boundary_zero]

theorem sum_range_sub_succ (f : ℕ → ℤ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (f k - f (k + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Homology vanishing from a matching certificate.**  If `move`/`rank`
satisfy `MoveOK`, `RankOK` and `RankBound` up to cardinality `K`, then
reduced homology of `Δ` vanishes in degree `n - 1` for `n ≤ K`, with
contraction `sop`. -/
theorem homologyVanishes_of_matching {move : Finset V → V} {rank : Finset V → ℕ}
    {K N n : ℕ}
    (hmove : MoveOK Δ move K) (hrank : RankOK Δ move rank K)
    (hbound : RankBound Δ rank K N) (hn : n ≤ K) :
    HomologyVanishes Δ n := by
  cases n with
  | zero =>
    intro z
    refine ⟨sop move N 0 z, ?_⟩
    funext τ
    unfold sop
    rw [boundary_sum]
    have hterm : ∀ k : ℕ,
        boundary Δ 0 (h0 move 0 ((Aop move 0)^[k] z)) τ =
          ((Aop move 0)^[k] z) τ - ((Aop move 0)^[k + 1] z) τ := by
      intro k
      rw [Function.iterate_succ_apply']
      show boundary Δ 0 (h0 move 0 ((Aop move 0)^[k] z)) τ =
        ((Aop move 0)^[k] z) τ -
          (((Aop move 0)^[k] z) - boundary Δ 0 (h0 move 0 ((Aop move 0)^[k] z))) τ
      rw [Pi.sub_apply]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), sum_range_sub_succ]
    simp [Aop_iterate_N_eq_zero hmove hrank hbound hn z]
  | succ n =>
    intro z hz
    refine ⟨sop move N (n + 1) z, ?_⟩
    funext τ
    unfold sop
    rw [boundary_sum]
    have hterm : ∀ k : ℕ,
        boundary Δ (n + 1) (h0 move (n + 1) ((Aop move (n + 1))^[k] z)) τ =
          ((Aop move (n + 1))^[k] z) τ - ((Aop move (n + 1))^[k + 1] z) τ := by
      intro k
      rw [Function.iterate_succ_apply']
      have hcycle := boundary_Aop_iterate_eq_zero move z hz k
      show boundary Δ (n + 1) (h0 move (n + 1) ((Aop move (n + 1))^[k] z)) τ =
        ((Aop move (n + 1))^[k] z) τ -
          (((Aop move (n + 1))^[k] z) -
            boundary Δ (n + 1) (h0 move (n + 1) ((Aop move (n + 1))^[k] z)) -
            h0 move n (boundary Δ n ((Aop move (n + 1))^[k] z))) τ
      rw [hcycle, h0_zero, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), sum_range_sub_succ]
    simp [Aop_iterate_N_eq_zero hmove hrank hbound hn z]


end Stanley06
