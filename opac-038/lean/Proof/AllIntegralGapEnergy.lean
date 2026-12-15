import FirstFailure

/-! First-failure charging at a variable quadratic coefficient. The
ordinary label price stays fixed, even if the final fraction is close
to one.  The severe-label reserve uses the final gap. -/
noncomputable section
open Finset
namespace OPAC038.Gap
open Torus.Iterated.Later
variable {N L : ℕ} {n : ℕ → ℕ} {far : Finset ℕ} {s b : Labels} {E : Weights}

variable {A : ℝ}
theorem absorb_chords {B M : ℝ} (C : ℕ → ℝ) (hC : ∀ l < L, M ≤ C l) (z : ℕ → ℂ) (P : ℂ) (a d : ℕ → ℝ)
    (hN : 0 < N) (ha : 0 ≤ A) (hm : 0 ≤ M) (he : 0 ≤ B)
    (small : A * (∑ l ∈ range L, (n l : ℝ)^2) ≤ M/80)
    (error : 160 * B * prior N n L ≤ M)
    (hf : far.card ≤ N) (hb : ∀ l < L, (b l).card ≤ n l)
    (ep : ∀ l i j, 0 ≤ E l i j)
    (sub : ∀ l < L, s l ⊆ b l)
    (depth : ∀ l < L, 0 < d l)
    (scale : ∀ l < L, 0 ≤ a l ∧ 2*a l ≤ d l)
    (fit : ∀ l < L, 2*(A*n l)*prior N n l ≤ C l * (a l/d l)^2)
    (near : ∀ l < L, ∀ j ∈ anchors N n far s l, ‖z j - P‖ ≤ a l)
    (out : ∀ l < L, ∀ i ∈ b l, 2*a l ≤ ‖z i - P‖)
    (severe : ∀ l < L, ∀ i ∈ s l, d l ≤ ‖z i - P‖)
    (selected : ∀ l < L, ∀ i ∈ b l, ∀ j ∈ anchors N n far s l,
      C l / (prior N n l : ℝ)^2 * min 1 ((‖z i - z j‖ / d l)^2) ≤ E l i j) :
    A * budget n b L / 2 + B * ((far.card : ℝ) + count s L) ≤
      Torus.Iterated.Later.total N n E b L + (M/8)/N * far.card := by
  have hp (l : ℕ) : (0:ℝ) < prior N n l := by
    exact_mod_cast hN.trans_le (top_le_prior N n l)
  apply absorb hN ha (by positivity) he (by linarith only [small])
    (by linarith only [error]) hf hb ep sub
  · intro l hl i hi j hj
    obtain ⟨a0,ad⟩ := scale l hl
    have h := chord_lower (depth l hl) (hp l) (hm.trans (hC l hl)) a0 (by linarith only [a0,ad])
      (out l hl i hi) (near l hl j hj) (selected l hl i hi j hj)
    apply le_of_mul_le_mul_right _ (hp l)
    exact ((fit l hl).trans h).trans_eq (by ring)
  · intro l hl i hi j hj
    have hd := depth l hl
    have h := chord_lower (z := z i) (y := z j) (P := P) (a := d l/2) hd (hp l) (hm.trans (hC l hl)) (by positivity)
      (by linarith only [hd]) (by linarith only [severe l hl i hi])
      (by linarith only [near l hl j hj,(scale l hl).2])
      (selected l hl i (sub l hl hi) j hj)
    rw [div_right_comm (d l) 2 (d l), div_self hd.ne'] at h
    linarith only [h,hC l hl]

theorem fitted_absorption {t B M v D : ℝ} (z : ℕ → ℂ) (P : ℂ)
    (d σ J : ℕ → ℝ) (hN : 0 < N) (hm : 0 ≤ M) (ht : 0 ≤ t) (htop : t ≤ M)
    (hv : 0 ≤ v) (hD : 0 ≤ D) (he : 0 ≤ B)
    (gap : (prior N n L : ℝ)^2 + (1+4*D^2)*v*M ≤ t)
    (small : 40*D^2*v*M ≤ t-(prior N n L : ℝ)^2)
    (error : 160*B*prior N n L ≤ t-(prior N n L : ℝ)^2)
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
      (t-(prior N n l : ℝ)^2) / (prior N n l : ℝ)^2 * min 1 ((‖z i - z j‖ / d l)^2) ≤ E l i j) :
    D^2/4 * budget n b L + B*((far.card : ℝ) + count s L) ≤
      Torus.Iterated.Later.total N n E b L + (M/8)/N * far.card := by
  have rank : (prior N n L : ℝ)^2 ≤ M := by
    have h : 0 ≤ (1+4*D^2)*v*M := by positivity
    linarith only [gap,htop,h]
  have cap := squares hv (fun l hl => (sizes l hl).2) rank
  let C := fun l : ℕ => t-(prior N n l : ℝ)^2
  have hC (l : ℕ) (hl : l < L) : C L ≤ C l :=
    sub_le_sub_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (prior_mono hl.le : prior N n l ≤ prior N n L)) 2) _
  have Cpos : 0 ≤ C L := le_trans (by positivity) small
  have mac : D^2/2 * (∑ l ∈ range L, (n l : ℝ)^2) ≤ (t-(prior N n L : ℝ)^2)/80 := by
    linarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg D),
      small]
  have model (l : ℕ) (hl : l < L) :
      (0 ≤ D*(d l*σ l) ∧ 2*(D*(d l*σ l)) ≤ d l) ∧
      2*(D^2/2*(n l : ℝ))*prior N n l ≤ C l*(D*(d l*σ l)/d l)^2 := by
    obtain ⟨hd,hs,lo,hi,w⟩ := params l hl
    have hp : (0:ℝ) < prior N n l := by exact_mod_cast hN.trans_le (top_le_prior N n l)
    have hn : (0:ℝ) < n l := by exact_mod_cast (sizes l hl).1
    have hle : (prior N n l : ℝ) ≤ prior N n L := by exact_mod_cast prior_mono hl.le
    have h2 := pow_le_pow_left₀ hp.le hle 2
    have hgap : (prior N n l : ℝ)^2 + (1+4*D^2)*v*M ≤ t := by linarith only [h2,gap]
    obtain ⟨dl,du⟩ := denominator hn.le hv ht htop hgap lo hi
    refine ⟨(fitted_threshold hp hn hv (h2.trans rank) (sizes l hl).2 w dl du hd hD hs).1,?_⟩
    have high : (t*J l-(prior N n l : ℝ)*n l)*prior N n l ≤ C l*n l := by
      dsimp [C]
      linarith only [mul_le_mul_of_nonneg_left hi ht]
    have width : (n l : ℝ)*prior N n l ≤ C l * σ l ^ 2 := by
      apply le_of_mul_le_mul_right _ hn
      linarith only [mul_le_mul_of_nonneg_right high (sq_nonneg (σ l)),
        congrArg (fun x : ℝ => x*(prior N n l : ℝ)) w]
    rw [show D*(d l*σ l)/d l = D*σ l by field_simp;ring]
    convert mul_le_mul_of_nonneg_left width (sq_nonneg D) using 1 <;> ring
  have pay := absorb_chords C hC z P (fun l => D*(d l*σ l)) d hN
    (by positivity : 0 ≤ D^2/2) Cpos he mac error hf hb ep sub
    (fun l hl => (params l hl).1) (fun l hl => (model l hl).1)
    (fun l hl => (model l hl).2) near out severe selected
  have up : C L ≤ M := by unfold C; linarith only [htop,sq_nonneg (prior N n L:ℝ)]
  linarith only [pay,mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right up (by norm_num : (0:ℝ) ≤ 8))
      (Nat.cast_nonneg (α:=ℝ) N)) (Nat.cast_nonneg (α:=ℝ) far.card)]

#print axioms absorb_chords
#print axioms fitted_absorption
end OPAC038.Gap
