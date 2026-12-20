import TwoStage

/-!
# A finite first-failure estimate for the later levels

The first block has N labels. Later blocks are numbered from 0 in this file.
Earlier endpoints carry global natural-number labels. A pair is indexed by
the level and global label of its later endpoint and the earlier label.
Here E can be the contribution of a selected pair, extended by zero.
-/
noncomputable section
open Finset
namespace OPAC038.Torus.Iterated.Later

abbrev Labels := ℕ → Finset ℕ
abbrev Weights := ℕ → ℕ → ℕ → ℝ

def prior (N : ℕ) (n : ℕ → ℕ) (l : ℕ) : ℕ :=
  N + ∑ k ∈ range l, n k

def count (s : Labels) (l : ℕ) : ℕ :=
  ∑ k ∈ range l, (s k).card

def anchors (N : ℕ) (n : ℕ → ℕ) (far : Finset ℕ) (s : Labels) (l : ℕ) : Finset ℕ :=
  range (prior N n l) \ (far ∪ (range l).biUnion s)

def cost (N : ℕ) (n : ℕ → ℕ) (E : Weights) (l i : ℕ) : ℝ :=
  ∑ j ∈ range (prior N n l), E l i j

def total (N : ℕ) (n : ℕ → ℕ) (E : Weights) (b : Labels) (L : ℕ) : ℝ :=
  ∑ l ∈ range L, ∑ i ∈ b l, cost N n E l i

def budget (n : ℕ → ℕ) (b : Labels) (L : ℕ) : ℝ :=
  ∑ l ∈ range L, (n l : ℝ) * (b l).card

variable {N L : ℕ} {n : ℕ → ℕ} {far : Finset ℕ} {s b : Labels} {E : Weights}

/-- R_l is nondecreasing and at least N. -/
theorem prior_mono {l k : ℕ} (h : l ≤ k) : prior N n l ≤ prior N n k := by
  apply Nat.add_le_add_left
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

theorem top_le_prior (N : ℕ) (n : ℕ → ℕ) (l : ℕ) : N ≤ prior N n l := by
  unfold prior
  omega

/-- Even without disjointness the excluded endpoints cannot cover more
than the sum of the counts. -/
theorem many_anchors {l : ℕ} (hfar : 10 * far.card ≤ N)
    (hok : 4 * count s l ≤ prior N n l) :
    prior N n l ≤ 2 * (anchors N n far s l).card := by
  have htop := top_le_prior N n l
  have h : ((range l).biUnion s).card ≤ count s l := card_biUnion_le
  have u := card_union_le far ((range l).biUnion s)
  have v := le_card_sdiff (far ∪ (range l).biUnion s) (range (prior N n l))
  rw [card_range] at v
  unfold anchors
  omega

/-- One exceptional coordinate has enough safe neighbours for its
per-neighbour lower bound to survive summation. -/
theorem charge {l i : ℕ} {D : ℝ} (hN : 0 < N) (hfar : 10 * far.card ≤ N)
    (hok : 4 * count s l ≤ prior N n l) (hd : 0 ≤ D)
    (ep : ∀ j, 0 ≤ E l i j)
    (per : ∀ j ∈ anchors N n far s l, 2*D ≤ (prior N n l : ℝ)*E l i j) :
    D ≤ cost N n E l i := by
  have hpos : (0:ℝ) < prior N n l := by exact_mod_cast hN.trans_le (top_le_prior N n l)
  have hmany : (prior N n l : ℝ) ≤ 2 * (anchors N n far s l).card := by
    exact_mod_cast many_anchors hfar hok
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ 2 * (anchors N n far s l).card * D := mul_le_mul_of_nonneg_right hmany hd
    _ = ∑ _j ∈ anchors N n far s l, 2*D := by simp; ring
    _ ≤ ∑ j ∈ anchors N n far s l, (prior N n l : ℝ)*E l i j :=
      sum_le_sum per
    _ ≤ ∑ j ∈ range (prior N n l), (prior N n l : ℝ)*E l i j :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun j _ _ => mul_nonneg hpos.le (ep j))
    _ = _ := by rw [← mul_sum]; rfl

theorem cost_nonneg (ep : ∀ l i j, 0 ≤ E l i j) (N : ℕ)
    (n : ℕ → ℕ) (l i : ℕ) : 0 ≤ cost N n E l i :=
  sum_nonneg (fun j _ => ep l i j)

theorem total_nonneg (ep : ∀ l i j, 0 ≤ E l i j) (N : ℕ)
    (n : ℕ → ℕ) (b : Labels) (L : ℕ) : 0 ≤ total N n E b L :=
  sum_nonneg (fun l _ => sum_nonneg (fun i _ => cost_nonneg ep N n l i))

variable {A W : ℝ}

/-- When every earlier level is good, each exceptional endpoint is
paid on its own. The quantity budget is D_* in the paper. -/
theorem good_budget (hN : 0 < N) (hfar : 10 * far.card ≤ N)
    (good : ∀ l < L, 4 * count s l ≤ prior N n l)
    (ha : 0 ≤ A) (ep : ∀ l i j, 0 ≤ E l i j)
    (per : ∀ l < L, ∀ i ∈ b l, ∀ j ∈ anchors N n far s l,
      2*(A*n l) ≤ (prior N n l : ℝ)*E l i j) :
    A * budget n b L ≤ total N n E b L := by
  unfold budget total
  rw [mul_sum]
  refine sum_le_sum (fun l hl => ?_)
  have h := mem_range.mp hl
  calc
    _ = ∑ _i ∈ b l, A*n l := by simp; ring
    _ ≤ _ := sum_le_sum (fun i hi =>
      charge hN hfar (good l h) (mul_nonneg ha (Nat.cast_nonneg _)) (ep l i)
        (per l h i hi))

/-- At a cutoff k, every preceding severe endpoint contributes at
least W/R_k, without counting any pair twice. -/
theorem prefix_severe {k : ℕ} (hN : 0 < N) (hfar : 10 * far.card ≤ N)
    (hk : k ≤ L) (good : ∀ l < k, 4 * count s l ≤ prior N n l)
    (hw : 0 ≤ W) (ep : ∀ l i j, 0 ≤ E l i j)
    (sub : ∀ l < L, s l ⊆ b l)
    (sev : ∀ l < L, ∀ i ∈ s l, ∀ j ∈ anchors N n far s l,
      2*W ≤ (prior N n l : ℝ)^2*E l i j) :
    W / prior N n k * count s k ≤ total N n E b L := by
  have hp : (0:ℝ) < prior N n k := by exact_mod_cast hN.trans_le (top_le_prior N n k)
  unfold count total
  rw [Nat.cast_sum,mul_sum]
  calc
    _ ≤ ∑ l ∈ range k, ∑ i ∈ b l, cost N n E l i := by
      refine sum_le_sum (fun l hl => ?_)
      have h := mem_range.mp hl
      have hL := h.trans_le hk
      have le : (prior N n l : ℝ) ≤ prior N n k := by exact_mod_cast prior_mono h.le
      calc
        _ = ∑ _i ∈ s l, W / prior N n k := by simp [mul_comm]
        _ ≤ ∑ i ∈ s l, cost N n E l i := by
          refine sum_le_sum (fun i hi => ?_)
          apply charge hN hfar (good l h) (div_nonneg hw hp.le) (ep l i)
          intro j hj
          rw [← mul_div_assoc,div_le_iff₀ hp]
          have H := mul_le_mul_of_nonneg_left le
            (mul_nonneg (Nat.cast_nonneg (prior N n l)) (ep l i j))
          apply (sev l hL i hi j hj).trans
          simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using H
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sub l hL)
          (fun i _ _ => cost_nonneg ep N n l i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun l _ _ => sum_nonneg (fun i _ => cost_nonneg ep N n l i))

/-- Dichotomy for an arbitrary list of blocks. At the first failure
of the quarter threshold the earlier severe points already pay W/4.
Otherwise the two lower bounds are averaged. -/
theorem first_failure (hN : 0 < N) (hfar : 10 * far.card ≤ N)
    (ha : 0 ≤ A) (hw : 0 ≤ W) (ep : ∀ l i j, 0 ≤ E l i j)
    (sub : ∀ l < L, s l ⊆ b l)
    (per : ∀ l < L, ∀ i ∈ b l, ∀ j ∈ anchors N n far s l,
      2*(A*n l) ≤ (prior N n l : ℝ)*E l i j)
    (sev : ∀ l < L, ∀ i ∈ s l, ∀ j ∈ anchors N n far s l,
      2*W ≤ (prior N n l : ℝ)^2*E l i j) :
    W/4 ≤ total N n E b L ∨
    (A*budget n b L + W/prior N n L * count s L)/2 ≤ total N n E b L := by
  by_cases fail : ∃ l, l < L ∧ prior N n l < 4 * count s l
  · left
    let k := Nat.find fail
    have kbad : k < L ∧ prior N n k < 4 * count s k := Nat.find_spec fail
    have good : ∀ l < k, 4 * count s l ≤ prior N n l := by
      intro l hl
      exact le_of_not_gt (fun hf => Nat.find_min fail hl ⟨hl.trans kbad.1,hf⟩)
    apply le_trans _ (prefix_severe hN hfar kbad.1.le good hw ep sub sev)
    have hp : (0:ℝ) < prior N n k := by exact_mod_cast hN.trans_le (top_le_prior N n k)
    have hcnt : (prior N n k : ℝ) ≤ 4 * (count s k : ℝ) := by exact_mod_cast kbad.2.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hcnt hw]
  · right
    have good : ∀ l < L, 4 * count s l ≤ prior N n l :=
      fun l hl => le_of_not_gt (fun hf => fail ⟨l,hl,hf⟩)
    have a := good_budget hN hfar good ha ep per
    have w := prefix_severe hN hfar le_rfl good hw ep sub sev
    linarith only [a,w]

/-- The angular surplus and the reserved far-top contribution dominate
the smaller of a macroscopic bound and a bound linear in all counts. -/
theorem capped (hN : 0 < N) (ha : 0 ≤ A) (hw : 0 ≤ W)
    (ep : ∀ l i j, 0 ≤ E l i j)
    (sub : ∀ l < L, s l ⊆ b l)
    (per : ∀ l < L, ∀ i ∈ b l, ∀ j ∈ anchors N n far s l,
      2*(A*n l) ≤ (prior N n l : ℝ)*E l i j)
    (sev : ∀ l < L, ∀ i ∈ s l, ∀ j ∈ anchors N n far s l,
      2*W ≤ (prior N n l : ℝ)^2*E l i j) :
    min (W/10) ((A*budget n b L + W/prior N n L * count s L)/2 + W/N * far.card) ≤
      total N n E b L + W/N * far.card := by
  have hpay : 0 ≤ W/N * far.card :=
    mul_nonneg (div_nonneg hw (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  by_cases hfar : 10 * far.card ≤ N
  · rcases first_failure hN hfar ha hw ep sub per sev with h | h
    · apply (min_le_left _ _).trans
      linarith only [h,hpay,hw]
    · exact (min_le_right _ _).trans (add_le_add_right h _)
  · have nh : (0:ℝ) < N := by exact_mod_cast hN
    have f : (N : ℝ) ≤ 10 * (far.card : ℝ) := by exact_mod_cast (lt_of_not_ge hfar).le
    have bnd : W/10 ≤ W/N * far.card := by
      rw [div_mul_eq_mul_div,le_div_iff₀ nh]
      linarith only [mul_le_mul_of_nonneg_left f hw]
    exact (min_le_left _ _).trans (bnd.trans (le_add_of_nonneg_left (total_nonneg ep N n b L)))

/-- D_* never exceeds the sum of the later block squares. -/
theorem budget_cap (hb : ∀ l < L, (b l).card ≤ n l) :
    budget n b L ≤ ∑ l ∈ range L, (n l : ℝ)^2 := by
  refine sum_le_sum (fun l hl => ?_)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb l (mem_range.mp hl)))
    (Nat.cast_nonneg _)

theorem count_cap (hf : far.card ≤ N) (hb : ∀ l < L, (b l).card ≤ n l)
    (sub : ∀ l < L, s l ⊆ b l) :
    far.card + count s L ≤ prior N n L := by
  apply Nat.add_le_add hf
  exact sum_le_sum (fun l hl =>
    (card_le_card (sub l (mem_range.mp hl))).trans (hb l (mem_range.mp hl)))

/-- A finite version of the final absorption step. Set A to a fixed
multiple of the square of the box radius, W to a fixed multiple of M,
and B to the error coefficient C_R v sqrt(M). The only size conditions
beyond the pair estimates depend on the block sizes, not the outliers. -/
theorem absorb {B : ℝ} (hN : 0 < N) (ha : 0 ≤ A) (hw : 0 ≤ W) (he : 0 ≤ B)
    (small : A * (∑ l ∈ range L, (n l : ℝ)^2) ≤ W/10)
    (error : 20 * B * prior N n L ≤ W)
    (hf : far.card ≤ N) (hb : ∀ l < L, (b l).card ≤ n l)
    (ep : ∀ l i j, 0 ≤ E l i j)
    (sub : ∀ l < L, s l ⊆ b l)
    (per : ∀ l < L, ∀ i ∈ b l, ∀ j ∈ anchors N n far s l,
      2*(A*n l) ≤ (prior N n l : ℝ)*E l i j)
    (sev : ∀ l < L, ∀ i ∈ s l, ∀ j ∈ anchors N n far s l,
      2*W ≤ (prior N n l : ℝ)^2*E l i j) :
    A * budget n b L / 2 + B * ((far.card : ℝ) + count s L) ≤
      total N n E b L + W/N * far.card := by
  apply le_trans _ (capped hN ha hw ep sub per sev)
  have hp : (0:ℝ) < prior N n L := by exact_mod_cast hN.trans_le (top_le_prior N n L)
  have br : 0 ≤ B * prior N n L := mul_nonneg he hp.le
  apply le_min
  · have hcnt : (far.card : ℝ) + count s L ≤ prior N n L :=
      by exact_mod_cast count_cap hf hb sub
    have c := mul_le_mul_of_nonneg_left hcnt he
    have a := (mul_le_mul_of_nonneg_left (budget_cap hb) ha).trans small
    linarith only [a,c,error]
  · have w : 2 * B ≤ W / prior N n L := by
      rw [le_div_iff₀ hp]
      linarith only [br,error]
    have f : B ≤ W/N := by
      rw [le_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)]
      have le : (N : ℝ) ≤ prior N n L := by exact_mod_cast top_le_prior N n L
      linarith only [br,error,mul_le_mul_of_nonneg_left le he]
    have u := mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (count s L))
    have v := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg far.card)
    linarith only [u,v]

/-- The usable part of the real angular deficit is monotone in chord
distance from an earlier endpoint. This version uses the actual complex nodes
and the reverse triangle inequality. -/
theorem chord_lower {z y P : ℂ} {a d M r t : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hm : 0 ≤ M)
    (ha : 0 ≤ a) (ha' : a ≤ d) (hz : 2*a ≤ ‖z - P‖) (hy : ‖y - P‖ ≤ a)
    (pay : M / r^2 * min 1 ((‖z-y‖ / d)^2) ≤ t) :
    M * (a/d)^2 ≤ r^2*t := by
  have tri : ‖z - P‖ ≤ ‖z-y‖ + ‖y-P‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z-y) (y-P)
  have dist : a ≤ ‖z-y‖ := by linarith only [hz,hy,tri]
  have h0 := div_nonneg ha hd.le
  have h1 : a/d ≤ 1 := (div_le_one hd).mpr ha'
  have h2 : a/d ≤ ‖z-y‖/d := div_le_div_of_nonneg_right dist hd.le
  have h3 : (a/d)^2 ≤ min 1 ((‖z-y‖/d)^2) := by
    refine le_min ?_ (pow_le_pow_left₀ h0 h2 2)
    simpa only [one_pow] using pow_le_pow_left₀ h0 h1 2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < r^2),mul_comm t] at pay
  exact (mul_le_mul_of_nonneg_left h3 hm).trans pay

/-- A version of the estimate using just the clipped quadratic part
of the selected pair weight. Here z contains the unit phases in global
label order. The threshold a_l can be chosen as c times R times τ_l.
The only analytic inputs involving particular positions are upper bounds
for anchor distances, lower bounds for exceptional distances, and the
formula (or lower bound) for the selected weight. -/
theorem absorb_chords {B M : ℝ} (z : ℕ → ℂ) (P : ℂ) (a d : ℕ → ℝ)
    (hN : 0 < N) (ha : 0 ≤ A) (hm : 0 ≤ M) (he : 0 ≤ B)
    (small : A * (∑ l ∈ range L, (n l : ℝ)^2) ≤ M/80)
    (error : 160 * B * prior N n L ≤ M)
    (hf : far.card ≤ N) (hb : ∀ l < L, (b l).card ≤ n l)
    (ep : ∀ l i j, 0 ≤ E l i j)
    (sub : ∀ l < L, s l ⊆ b l)
    (depth : ∀ l < L, 0 < d l)
    (scale : ∀ l < L, 0 ≤ a l ∧ 2*a l ≤ d l)
    (fit : ∀ l < L, 2*(A*n l)*prior N n l ≤ M * (a l/d l)^2)
    (near : ∀ l < L, ∀ j ∈ anchors N n far s l, ‖z j - P‖ ≤ a l)
    (out : ∀ l < L, ∀ i ∈ b l, 2*a l ≤ ‖z i - P‖)
    (severe : ∀ l < L, ∀ i ∈ s l, d l ≤ ‖z i - P‖)
    (selected : ∀ l < L, ∀ i ∈ b l, ∀ j ∈ anchors N n far s l,
      M / (prior N n l : ℝ)^2 * min 1 ((‖z i - z j‖ / d l)^2) ≤ E l i j) :
    A * budget n b L / 2 + B * ((far.card : ℝ) + count s L) ≤
      total N n E b L + (M/8)/N * far.card := by
  have hp (l : ℕ) : (0:ℝ) < prior N n l := by
    exact_mod_cast hN.trans_le (top_le_prior N n l)
  apply absorb hN ha (by positivity) he (by linarith only [small])
    (by linarith only [error]) hf hb ep sub
  · intro l hl i hi j hj
    obtain ⟨a0,ad⟩ := scale l hl
    have h := chord_lower (depth l hl) (hp l) hm a0 (by linarith only [a0,ad])
      (out l hl i hi) (near l hl j hj) (selected l hl i hi j hj)
    apply le_of_mul_le_mul_right _ (hp l)
    exact ((fit l hl).trans h).trans_eq (by ring)
  · intro l hl i hi j hj
    have hd := depth l hl
    have h := chord_lower (z := z i) (y := z j) (P := P) (a := d l/2) hd (hp l) hm (by positivity)
      (by linarith only [hd]) (by linarith only [severe l hl i hi])
      (by linarith only [near l hl j hj,(scale l hl).2])
      (selected l hl i (sub l hl hi) j hj)
    rw [div_right_comm (d l) 2 (d l), div_self hd.ne'] at h
    linarith only [h]

/-- With n_l ≤ v R_l and r² ≤ M the cost of deleting all later
coordinates is at most v M before multiplication by the box scale. -/
theorem squares {v M : ℝ} (hv : 0 ≤ v)
    (sizes : ∀ l < L, (n l : ℝ) ≤ v * prior N n l)
    (rank : (prior N n L : ℝ)^2 ≤ M) :
    (∑ l ∈ range L, (n l : ℝ)^2) ≤ v * M := by
  let r : ℝ := prior N n L
  have ht : (∑ l ∈ range L, (n l : ℝ)) ≤ r := by
    unfold r prior
    rw [Nat.cast_add,Nat.cast_sum]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ l ∈ range L, (v*r) * (n l : ℝ) := by
      refine sum_le_sum (fun l hl => ?_)
      have h := mem_range.mp hl
      have le : (prior N n l : ℝ) ≤ r := by unfold r; exact_mod_cast prior_mono h.le
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        ((sizes l h).trans (mul_le_mul_of_nonneg_left le hv)) (Nat.cast_nonneg _)
    _ = (v*r) * ∑ l ∈ range L, (n l : ℝ) := by rw [mul_sum]
    _ ≤ (v*r) * r := mul_le_mul_of_nonneg_left ht (mul_nonneg hv (Nat.cast_nonneg _))
    _ = v * r^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rank hv

/-- For R_l = p, N_l = m, K = s J_l - p m, the width identity
and the two denominator bounds give both scale inequalities. The box
parameter here is D, with the ordinary gain A = D²/2. -/
theorem fitted_width {p m K σ D v M : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hv : 0 ≤ v) (rank : p^2 ≤ M) (size : m ≤ v*p)
    (width : K*σ^2 = m^2)
    (denlo : 4*D^2*v*M*m ≤ K*p) (denhi : K*p ≤ M*m) :
    2*D*σ ≤ 1 ∧ m*p ≤ M*σ^2 := by
  have large : 4 * D^2 * m^2 ≤ K := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = 4*D^2*m*(m*p) := by ring
      _ ≤ 4*D^2*m*(v*p*p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right size hp.le) (by positivity)
      _ = 4*D^2*v*m*p^2 := by ring
      _ ≤ 4*D^2*v*m*M := mul_le_mul_of_nonneg_left rank (by positivity)
      _ = 4*D^2*v*M*m := by ring
      _ ≤ _ := denlo
  constructor
  · have h : (2*D*σ)^2 ≤ 1 := by
      apply le_of_mul_le_mul_right _ (pow_pos hm 2)
      calc
        _ = 4*D^2*m^2*σ^2 := by ring
        _ ≤ K*σ^2 := mul_le_mul_of_nonneg_right large (sq_nonneg _)
        _ = _ := by rw [width,one_mul]
    nlinarith only [h,sq_nonneg (2*D*σ-1)]
  · apply le_of_mul_le_mul_right _ hm
    calc
      _ = m^2*p := by ring
      _ = K*p*σ^2 := by rw [← width]; ring
      _ ≤ M*m*σ^2 := mul_le_mul_of_nonneg_right denhi (sq_nonneg _)
      _ = _ := by ring

/-- Substitution a_l = D τ_l in the two lower bounds required by
the chord comparison. No mean or count estimate is used here. -/
theorem fitted_threshold {p m K σ D v M d : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hv : 0 ≤ v) (rank : p^2 ≤ M) (size : m ≤ v*p)
    (width : K*σ^2 = m^2) (denlo : 4*D^2*v*M*m ≤ K*p) (denhi : K*p ≤ M*m)
    (hd : 0 < d) (hD : 0 ≤ D) (hs : 0 ≤ σ) :
    (0 ≤ D*(d*σ) ∧ 2*(D*(d*σ)) ≤ d) ∧
    2*(D^2/2*m)*p ≤ M*(D*(d*σ)/d)^2 := by
  obtain ⟨sml,big⟩ := fitted_width hp hm hv rank size width denlo denhi
  constructor
  · refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right sml hd.le]
  · have cancel : D*(d*σ)/d = D*σ := by
      apply (div_eq_iff hd.ne').mpr
      ring
    rw [cancel]
    linarith only [mul_le_mul_of_nonneg_left big (sq_nonneg D)]

/-- Replace the width denominator bounds by a gap for the final rank
and one lower and one upper estimate on J. The latter are direct
consequences of p_l/(1+p_l) ≤ J_l ≤ p_l and p_l ≤ v where p_l = m/p. -/
theorem denominator {p m t J D v M : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (htop : t ≤ M)
    (gap : p^2 + (1+4*D^2)*v*M ≤ t)
    (Jlo : (1-v)*m ≤ p*J) (Jhi : p*J ≤ m) :
    4*D^2*v*M*m ≤ (t*J-p*m)*p ∧ (t*J-p*m)*p ≤ M*m := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right gap hm,
      mul_le_mul_of_nonneg_left Jlo ht, mul_le_mul_of_nonneg_right htop (mul_nonneg hv hm)]
  · linarith only [mul_le_mul_of_nonneg_left Jhi ht,
      mul_le_mul_of_nonneg_right htop hm,mul_nonneg (sq_nonneg p) hm]

/-- Final finite form at the prescribed later widths. Here t is the
geometric sampling scale and M is the large parameter in the paper.
The conclusion uses no assumption on the accumulated surplus. -/
theorem fitted_absorption {t B M v D : ℝ} (z : ℕ → ℂ) (P : ℂ)
    (d σ J : ℕ → ℝ) (hN : 0 < N) (hm : 0 ≤ M) (ht : 0 ≤ t) (htop : t ≤ M)
    (hv : 0 ≤ v) (hD : 0 ≤ D) (he : 0 ≤ B)
    (gap : (prior N n L : ℝ)^2 + (1+4*D^2)*v*M ≤ t)
    (small : 40*D^2*v ≤ 1) (error : 160*B*prior N n L ≤ M)
    (sizes : ∀ l < L, 0 < n l ∧ (n l : ℝ) ≤ v * prior N n l)
    (params : ∀ l < L, 0 < d l ∧ 0 ≤ σ l ∧
      (1-v)*(n l : ℝ) ≤ prior N n l * J l ∧ prior N n l * J l ≤ n l ∧
      (t*J l-(prior N n l : ℝ)*n l)*σ l^2 = (n l : ℝ)^2)
    (hf : far.card ≤ N) (hb : ∀ l < L, (b l).card ≤ n l)
    (ep : ∀ l i j, 0 ≤ E l i j) (sub : ∀ l < L, s l ⊆ b l)
    (near : ∀ l < L, ∀ j ∈ anchors N n far s l, ‖z j - P‖ ≤ D*(d l*σ l))
    (out : ∀ l < L, ∀ i ∈ b l, 2*(D*(d l*σ l)) ≤ ‖z i - P‖)
    (severe : ∀ l < L, ∀ i ∈ s l, d l ≤ ‖z i - P‖)
    (selected : ∀ l < L, ∀ i ∈ b l, ∀ j ∈ anchors N n far s l,
      M / (prior N n l : ℝ)^2 * min 1 ((‖z i - z j‖ / d l)^2) ≤ E l i j) :
    D^2/4 * budget n b L + B*((far.card : ℝ) + count s L) ≤
      total N n E b L + (M/8)/N * far.card := by
  have rank : (prior N n L : ℝ)^2 ≤ M := by
    have h : 0 ≤ (1+4*D^2)*v*M := by positivity
    linarith only [gap,htop,h]
  have cap := squares hv (fun l hl => (sizes l hl).2) rank
  have mac : D^2/2 * (∑ l ∈ range L, (n l : ℝ)^2) ≤ M/80 := by
    linarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg D),
      mul_le_mul_of_nonneg_right small hm]
  have model (l : ℕ) (hl : l < L) :
      (0 ≤ D*(d l*σ l) ∧ 2*(D*(d l*σ l)) ≤ d l) ∧
      2*(D^2/2*(n l : ℝ))*prior N n l ≤ M*(D*(d l*σ l)/d l)^2 := by
    obtain ⟨hd,hs,lo,hi,w⟩ := params l hl
    have hp : (0:ℝ) < prior N n l := by exact_mod_cast hN.trans_le (top_le_prior N n l)
    have hn : (0:ℝ) < n l := by exact_mod_cast (sizes l hl).1
    have hle : (prior N n l : ℝ) ≤ prior N n L := by exact_mod_cast prior_mono hl.le
    have h2 := pow_le_pow_left₀ hp.le hle 2
    have hgap : (prior N n l : ℝ)^2 + (1+4*D^2)*v*M ≤ t := by linarith only [h2,gap]
    obtain ⟨dl,du⟩ := denominator hn.le hv ht htop hgap lo hi
    exact fitted_threshold hp hn hv (h2.trans rank) (sizes l hl).2 w dl du hd hD hs
  have pay := absorb_chords z P (fun l => D*(d l*σ l)) d hN
    (by positivity : 0 ≤ D^2/2) hm he mac error hf hb ep sub
    (fun l hl => (params l hl).1) (fun l hl => (model l hl).1)
    (fun l hl => (model l hl).2) near out severe selected
  linarith only [pay]

/-- The ordinal of a label preceding level l either lies in the top
block or in one of the earlier later blocks. -/
theorem locate {l j : ℕ} (h : j < prior N n l) :
    j < N ∨ ∃ k < l, prior N n k ≤ j ∧ j < prior N n (k+1) := by
  induction l with
  | zero =>
    left
    simpa [prior] using h
  | succ l ih =>
    by_cases hj : j < prior N n l
    · rcases ih hj with ht | ⟨k, hk, hlo, hhi⟩
      · exact Or.inl ht
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hlo, hhi⟩
    · exact Or.inr ⟨l, Nat.lt_succ_self _, le_of_not_gt hj, h⟩

/-- Earlier non-severe labels are close merely by depth separation. -/
theorem anchor_bound {l j : ℕ} {z : ℕ → ℂ} {P : ℂ} {a : ℝ} {d : ℕ → ℝ}
    (hj : j ∈ anchors N n far s l)
    (top : ∀ i < N, i ∉ far → ‖z i - P‖ ≤ a)
    (earlier : ∀ k < l, d k ≤ a)
    (complete : ∀ k < l, ∀ i, prior N n k ≤ i → i < prior N n (k+1) →
      d k ≤ ‖z i - P‖ → i ∈ s k) :
    ‖z j - P‖ ≤ a := by
  obtain ⟨lt, hnot⟩ := mem_sdiff.mp hj
  rcases locate (mem_range.mp lt) with ht | ⟨k,hk,hlo,hhi⟩
  · exact top j ht (fun h => hnot (mem_union.mpr (Or.inl h)))
  · by_contra! h
    have bad := complete k hk j hlo hhi ((earlier k hk).trans h.le)
    exact hnot (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨k,mem_range.mpr hk,bad⟩)))

/-- V + M U/R_l² on each exceptional-to-earlier pair. -/
def angular (N : ℕ) (n : ℕ → ℕ) (M : ℝ) (d : ℕ → ℝ) (z : ℕ → ℂ) : Weights :=
  fun l i j => Real.log (1 + (‖z i - z j‖ / d l)^2) +
    M / (prior N n l : ℝ)^2 * min 1 ((‖z i - z j‖ / d l)^2)

/-- Concrete version of the first-failure bound. The sum includes
exactly the pairs with exceptional later endpoint and uses the angular
weight of the paper, with no additional saving assumed. -/
theorem canonical {t B M v D : ℝ} (z : ℕ → ℂ) (P : ℂ)
    (d σ J : ℕ → ℝ) (hN : 0 < N) (hm : 0 ≤ M) (ht : 0 ≤ t) (htop : t ≤ M)
    (hv : 0 ≤ v) (hD : 0 ≤ D) (he : 0 ≤ B)
    (gap : (prior N n L : ℝ)^2 + (1+4*D^2)*v*M ≤ t)
    (small : 40*D^2*v ≤ 1) (error : 160*B*prior N n L ≤ M)
    (sizes : ∀ l < L, 0 < n l ∧ (n l : ℝ) ≤ v * prior N n l)
    (params : ∀ l < L, 0 < d l ∧ 0 ≤ σ l ∧
      (1-v)*(n l : ℝ) ≤ prior N n l * J l ∧ prior N n l * J l ≤ n l ∧
      (t*J l-(prior N n l : ℝ)*n l)*σ l^2 = (n l : ℝ)^2)
    (hf : far.card ≤ N) (hb : ∀ l < L, (b l).card ≤ n l)
    (sub : ∀ l < L, s l ⊆ b l)
    (top : ∀ l < L, ∀ j < N, j ∉ far → ‖z j - P‖ ≤ D*(d l*σ l))
    (separation : ∀ l < L, ∀ k < l, d k ≤ D*(d l*σ l))
    (complete : ∀ k < L, ∀ i, prior N n k ≤ i → i < prior N n (k+1) →
      d k ≤ ‖z i - P‖ → i ∈ s k)
    (out : ∀ l < L, ∀ i ∈ b l, 2*(D*(d l*σ l)) ≤ ‖z i - P‖)
    (severe : ∀ l < L, ∀ i ∈ s l, d l ≤ ‖z i - P‖) :
    D^2/4 * budget n b L + B*((far.card : ℝ) + count s L) ≤
      total N n (angular N n M d z) b L + (M/8)/N * far.card := by
  have logpos (l i j : ℕ) : 0 ≤ Real.log (1 + (‖z i - z j‖ / d l)^2) :=
    Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  refine fitted_absorption z P d σ J hN hm ht htop hv hD he gap small error
    sizes params hf hb ?_ sub ?_ out severe ?_
  · intro l i j
    apply add_nonneg (logpos l i j)
    exact mul_nonneg (div_nonneg hm (sq_nonneg _)) (le_min zero_le_one (sq_nonneg _))
  · intro l hl j hj
    exact anchor_bound hj (top l hl) (separation l hl)
      (fun k hk => complete k (hk.trans hl))
  · intro l _ i _ j _
    exact le_add_of_nonneg_left (logpos l i j)

#print axioms many_anchors
#print axioms charge
#print axioms prefix_severe
#print axioms first_failure
#print axioms capped
#print axioms absorb

#print axioms chord_lower
#print axioms absorb_chords

#print axioms squares
#print axioms fitted_threshold

#print axioms denominator
#print axioms fitted_absorption

#print axioms anchor_bound
#print axioms canonical

end OPAC038.Torus.Iterated.Later
