import AllScaleChain

/-! A gap at every consecutive pair of depths, uniformly over admissible
tails. The log bound also retains decay for the accumulated block error. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

theorem tail_growth (pos : 0 < v n) (small : v n ≤ 1/400)
    (h : Chain γ n R t) (p : 0 < R) :
    t.length * (v n/2) ≤ log ((R:ℝ)+t.sum) - log R := by
  induction h with
  | stop m h => simp
  | more m l before rest ih =>
    let j := ⌈v n*m⌉₊
    have a := ih (by omega)
    have b : v n/2 ≤ log (1+v n) := by
      refine le_trans ?_ (log_ratio pos.le)
      exact div_le_div_of_nonneg_left pos.le (by positivity) (by linarith)
    have c : (1+v n)*m ≤ (m:ℝ)+j := by
      unfold j
      linarith only [Nat.le_ceil (v n * m)]
    have d := log_le_log (by positivity) c
    rw [log_mul (by positivity) (by positivity)] at d
    rw [List.length_cons,List.sum_cons]
    push_cast at a ⊢
    rw [← add_assoc (m:ℝ)]
    unfold j at d
    linarith only [a,b,d]


theorem log_length (h : Ready γ n) (g : Chain γ n (N n+B n) t) :
    (t.length:ℝ)*(v n/2) ≤ log (2*Tn n^5) := by
  let r := N n+B n
  have rp : 0 < r := by unfold r N;positivity
  have a := tail_growth h.step_pos (by linarith only [h.thin]) (R:=r) g rp
  have c := h.depth_pos
  have d : (r:ℝ)+t.sum ≤ r*(2*Tn n^5) := by
    have b := mul_le_mul_of_nonneg_right
      (show (N n:ℝ) ≤ r by exact_mod_cast Nat.le_add_right _ _) (by positivity : 0 ≤ 2*Tn n^5)
    apply le_trans _ (h.N_room.trans b)
    simpa only [r,Nat.cast_add] using upper_root h g
  have w := log_le_log (by positivity) d
  rw [log_mul (by positivity) (by positivity)] at w
  linarith only [a,w]

theorem length_bound (h : Ready γ n) (g : Chain γ n (N n+B n) t) :
    (t.length:ℝ) + 2 ≤ 66*U n*√(U n) := by
  have z : 1 ≤ U n := by linarith only [h.tall]
  have p := h.tall_pos
  have k : log (Tn n) = 3*(2*log (√(U n))) := by
    rw [log_sqrt p.le,← h.cubeEq,log_pow]
    push_cast;ring
  have w := log_length h g
  rw [log_mul (by norm_num) (by have := h.depth_pos;positivity),log_pow,k] at w
  push_cast at w
  have s : 1 ≤ √(U n) := by simpa using sqrt_le_sqrt z
  have a : (t.length:ℝ)*(v n/2) ≤ 32*√(U n) := by
    linarith only [w,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
      Real.log_le_self (sqrt_nonneg (U n)),s]
  have d := mul_le_mul_of_nonneg_right a p.le
  have u := mul_le_mul z s (by norm_num) p.le
  have v := mul_le_mul_of_nonneg_left h.scale.le (Nat.cast_nonneg (α:=ℝ) t.length)
  have b := mul_le_mul_of_nonneg_left h.scale.ge (Nat.cast_nonneg (α:=ℝ) t.length)
  linarith only [d,u,v,b]

theorem sparse (h : Ready γ n) (g : Chain γ n (N n+B n) t) :
    ((t.length:ℝ)+2)*v n ^ 2 ≤ 66 / √(U n) := by
  have p := h.tall_pos
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (length_bound h g) (sq_nonneg _))
    (sqrt_nonneg _)).trans_eq ?_
  rw [show 66*U n*√(U n)*v n^2*√(U n)=66*(v n * U n)*(v n * ((√(U n))^2)) by ring,
    sq_sqrt p.le,h.scale]
  ring

theorem spacing (h : Ready γ n) (g : Chain γ n (N n+B n) t) :
    6*((↑(t.length+1):ℝ)+1) ≤ slack γ*Tn n := by
  have p := h.tall_pos
  have z : √(U n) ≤ U n := Real.sqrt_le_iff.mpr
    ⟨p.le,le_self_pow₀ (by linarith only [h.tall]) (by decide)⟩
  have a := (length_bound h g).trans (mul_le_mul_of_nonneg_left z (by positivity))
  have w := mul_le_mul_of_nonneg_right h.tiny p.le
  have b : 1000 ≤ slack γ*U n := by linarith only [w,h.scale]
  have x := mul_le_mul_of_nonneg_right b (sq_nonneg (U n))
  rw [← h.cubeEq]
  push_cast
  linarith only [a,x,sq_nonneg (U n)]

#print axioms spacing
#print axioms sparse
end OPAC038.AllScale
