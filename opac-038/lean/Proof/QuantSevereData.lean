import FirstFailure
import QuantGap

/-! The scalar and combinatorial hypotheses for first failure,
instantiated on the original, ordered list of later blocks. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.Severe
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Later

variable (a : Sample)
def n (l : ℕ) := if h : l < a.tail.length then laterDim a ⟨l,h⟩ else 0
def d (l : ℕ) := if h : l < a.tail.length then laterDepth a ⟨l,h⟩ else 0
def σ (l : ℕ) := if h : l < a.tail.length then laterSigma a widthJ ⟨l,h⟩ else 0
def J (l : ℕ) := if h : l < a.tail.length then widthJ (laterRatio a ⟨l,h⟩) else 0

theorem sizes_eq (l : ℕ) (h : l ≤ a.tail.length) :
    ∑ k ∈ range l, n a k = (a.tail.take l).sum := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hl : l < a.tail.length := h
    rw [Finset.sum_range_succ,ih hl.le,n,dif_pos hl,suffix_size,
      List.take_succ_eq_append_getElem hl,List.sum_append,List.sum_singleton]
    rfl

theorem prior_eq (i : Fin a.tail.length) :
    prior (N a) (n a) i.val = laterBefore a i := by
  rw [prior,sizes_eq a i.val i.isLt.le]
  rfl

theorem final_eq :
    prior (N a) (n a) a.tail.length = rank a.row := by
  rw [prior,sizes_eq a a.tail.length le_rfl, List.take_length]
  exact a.len

theorem sizes :
    ∀ l < a.tail.length, 0 < n a l ∧ (n a l:ℝ) ≤
      (2*step a.M) * prior (N a) (n a) l := by
  intro l hl
  let i : Fin a.tail.length := ⟨l,hl⟩
  have p : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have e := prior_eq a i
  rw [show prior (N a) (n a) l = laterBefore a i from e,n,dif_pos hl]
  exact ⟨(laterRank a i).2.1,(div_le_iff₀ p).mp (laterRatio_bounds a i).2⟩

theorem params :
    ∀ l < a.tail.length, 0 < d a l ∧ 0 ≤ σ a l ∧
      (1-2*step a.M)*(n a l:ℝ) ≤ prior (N a) (n a) l * J a l ∧
      (prior (N a) (n a) l:ℝ)*J a l ≤ n a l ∧
      ((a.M:ℝ)/Saddle.alpha * J a l - (prior (N a) (n a) l:ℝ)*n a l)*(σ a l)^2 =
        (n a l:ℝ)^2 := by
  intro l hl
  let i : Fin a.tail.length := ⟨l,hl⟩
  have ep : prior (N a) (n a) l = laterBefore a i := prior_eq a i
  rw [ep,d,dif_pos hl,σ,dif_pos hl,n,dif_pos hl,J,dif_pos hl]
  have ha : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have hb : 0 < (laterDim a i:ℝ) := by exact_mod_cast (laterRank a i).2.1
  have h : 0 < laterRatio a i := div_pos hb ha
  have rat : (laterBefore a i:ℝ)*laterRatio a i = laterDim a i :=
    mul_div_cancel₀ _ ha.ne'
  obtain ⟨lo,hi⟩ := widthJ_bounds h
  have cmp : (1-2*step a.M)*laterRatio a i ≤ widthJ (laterRatio a i) := by
    refine le_trans ?_ lo
    rw [le_div_iff₀ (by positivity)]
    have z : 0 ≤ 2*step a.M := h.le.trans (laterRatio_bounds a i).2
    linarith only [mul_le_mul_of_nonneg_right (laterRatio_bounds a i).2 h.le,
      mul_nonneg z (sq_nonneg (laterRatio a i))]
  refine ⟨later_pos a i,(laterSigma_step a i).1.le,?_,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left cmp ha.le)
    rw [mul_left_comm,rat]
  · exact (mul_le_mul_of_nonneg_left hi ha.le).trans_eq rat
  · have hp := (laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)).1
    change laterDenom a widthJ i * (laterSigma a widthJ i)^2 = (laterDim a i:ℝ)^2
    rw [laterSigma, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hp.ne']

theorem sigma_large (i : Fin a.tail.length) :
    1 ≤ laterSigma a widthJ i * (Saddle.T a.M)^6 := by
  have mp : 0 < (a.M:ℝ) := by
    exact_mod_cast (show 0 < a.M by have := big_M a.S.toSampling; omega)
  have x := gap_size a (fun _ => 0) i.succ
  have sz : (fittedSource a (fun _ => 0)).size i.succ = laterDim a i := (suffix_size a i).symm
  rw [sz] at x
  have lo := (laterSigma_bounds a i widthJ widthJ_bounds (Bands.sharp_rank a)).2.1
  have pos := (laterSigma_step a i).1
  have hp : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have t := (div_le_iff₀ hp).mp (laterRatio_bounds a i).2
  have p : (laterDim a i:ℝ) ≤ laterBefore a i := by
    linarith only [t,hp,mul_le_mul_of_nonneg_right
      (step_small (Saddle.initial a.h) a.S.toSampling).2 hp.le]
  have h : (laterDim a i:ℝ)^2 ≤ laterSigma a widthJ i ^ 2 * a.M := by
    rw [sq (laterDim a i:ℝ)]
    exact (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)).trans ((div_le_iff₀ mp).mp lo)
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) x 2
  rw [Real.sq_sqrt mp.le, mul_pow] at b
  have v := b.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ mp
  exact le_trans (le_of_eq (by ring)) (v.trans_eq (by ring))

theorem rank_small :
    (WindowLaw.rank a.row:ℝ) ≤ √(a.M:ℝ) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [sq]
  exact_mod_cast a.fit.upper

variable {a}
structure Fit (a : Sample) (D K : ℝ) : Prop where
  gap : (prior (N a) (n a) a.tail.length:ℝ)^2 +
    (1+4*D^2)*(2*step a.M)*a.M ≤ (a.M:ℝ)/Saddle.alpha
  small : 40*D^2*(2*step a.M) ≤ 1
  error : 160*(K*step a.M*√(a.M:ℝ))*prior (N a) (n a) a.tail.length ≤ a.M
  cutoff : ∀ l < a.tail.length, (a.M:ℝ)^(-(9:ℝ)/10) ≤ D*(d a l*σ a l)
  separation : ∀ l < a.tail.length, ∀ k < l, d a k ≤ D*(d a l*σ a l)
  short : ∀ l < a.tail.length, 2*(D*(d a l*σ a l)) ≤ d a l

theorem fit_uniform {D K : ℝ} (hD : 1 ≤ D) (hK : 0 ≤ K) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Fit a D K := by
  obtain ⟨m₀,H₀⟩ := gap_poly (by norm_num : 0 < (1:ℝ)) 6
  obtain ⟨m₁,H₁⟩ := gap_poly (by norm_num : 0 < (1:ℝ)) 12
  obtain ⟨m₂,H₂⟩ := later_step_small (200*(1+4*D^2))
  obtain ⟨m₃,H₃⟩ := later_step_small (160*K)
  have dp := zero_lt_one.trans_le hD
  obtain ⟨m₄,H₄⟩ := laterSigma_small (show 0 < 1/(2*D) by positivity)
  refine ⟨m₀+m₁+m₂+m₃+m₄,?_⟩
  intro a am
  have sp := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have ap := zero_lt_one.trans_le Saddle.alpha_bounds.1
  have mo : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  have mp := zero_lt_one.trans_le mo
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  have v := H₂ a (by omega)
  have f := H₀ a (by omega)
  rw [one_mul] at f
  have shift (i : Fin a.tail.length) : laterDepth a i ≤
      D*(laterDepth a i * laterSigma a widthJ i)*Saddle.T a.M^6 := by
    have pos := later_pos a i
    have h := le_mul_of_one_le_left (show 0 ≤ laterDepth a i * laterSigma a widthJ i by
      exact mul_nonneg pos.le (laterSigma_step a i).1.le) hD
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ Saddle.T a.M^6 by positivity),
      mul_le_mul_of_nonneg_left (sigma_large a i) pos.le]
  constructor
  · rw [final_eq]
    have cp : 200*(rank a.row:ℝ)^2 ≤ 129*(a.M:ℝ) := by exact_mod_cast Bands.sharp_rank a
    have q : (25/36)*(a.M:ℝ) ≤ (a.M:ℝ)/Saddle.alpha := by
      rw [le_div_iff₀ ap]
      linarith only [mul_le_mul_of_nonneg_left Saddle.alpha_bounds.2 mp.le]
    linarith only [cp,q,mp,mul_le_mul_of_nonneg_right v mp.le]
  · linarith only [v,sp,mul_nonneg (sq_nonneg D) sp.le]
  · rw [final_eq]
    have t := mul_le_mul_of_nonneg_left (rank_small a)
      (show 0 ≤ 160 * (K*step a.M*√(a.M:ℝ)) by positivity)
    have u := mul_le_mul_of_nonneg_right (H₃ a (by omega)) mp.le
    linarith only [t,u,congrArg (fun z => 160*K*step a.M*z) (Real.sq_sqrt mp.le)]
  · intro l hl
    rw [d,dif_pos hl,σ,dif_pos hl]
    apply le_of_mul_le_mul_right _ (show 0 < Saddle.T a.M^6 by positivity)
    apply le_trans _ (shift ⟨l,hl⟩)
    have y : Saddle.T a.M^6 ≤ (a.M:ℝ)^((1:ℝ)/6) := by
      have z := (H₁ a (by omega)).trans (gap_third a)
      apply le_of_sq_le_sq _ (by positivity)
      rw [← Real.rpow_mul_natCast mp.le,show (1:ℝ)/6 * ↑(2:ℕ) = 1/3 by norm_num,
        ← pow_mul]
      simpa only [one_mul] using z
    refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (a.M:ℝ)^(-(9:ℝ)/10))).trans ?_
    rw [← Real.rpow_add mp]
    exact (Real.rpow_le_rpow_of_exponent_le mo (by norm_num :
      -(9:ℝ)/10 + 1/6 ≤ -2/3)).trans
        (Saddle.radii (L:=a.tail.length) (l:=l+1) mo (by omega) hl).1
  · intro l hl k hk
    rw [d,dif_pos (hk.trans hl),d,dif_pos hl,σ,dif_pos hl]
    apply le_of_mul_le_mul_right _ (show 0 < Saddle.T a.M^6 by positivity)
    refine le_trans ?_ (shift ⟨l,hl⟩)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right f (later_pos a ⟨k,hk.trans hl⟩).le).trans
      (gap_later a ⟨k,hk.trans hl⟩ ⟨l,hl⟩ hk)
  · intro l hl
    rw [d,dif_pos hl,σ,dif_pos hl]
    have p := later_pos a ⟨l,hl⟩
    have low := (lt_div_iff₀ (by positivity : 0 < 2*D)).mp (H₄ a (by omega) ⟨l,hl⟩)
    linarith only [mul_le_mul_of_nonneg_right low.le p.le]

end OPAC038.Torus.Iterated.Fitted.Outside.Severe

