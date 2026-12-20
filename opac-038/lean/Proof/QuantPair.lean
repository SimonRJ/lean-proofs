import KernelHolomorphic

/-! Quantitative logarithms of the physical pair factors. The ratio is
expanded before the logarithm. All remainders refer to the exact
aligned denominator. -/
noncomputable section
namespace OPAC038.Coupled.FiniteSource

theorem crossLog_scalar {g d : ℝ} {U V : ℂ}
    (gn : 0 ≤ g) (sep : g ≤ d/2) (dp : 0 < d) (small : d ≤ 1/1000)
    (hu : ‖U‖ ≤ d/1000) (hv : ‖V‖ ≤ d/1000) :
    let h := (g:ℂ) - (d:ℂ)
    d * ‖Complex.log ((1 - Complex.exp (h + Complex.I * (U-V))) /
        (1 - Complex.exp h)) - Complex.log (1 - Complex.I*U/(d:ℂ))‖ ≤
        48*d^2 + 8*g + 8*‖V‖ := by
  intro h
  let w := Complex.I * (U-V)
  let A := Complex.exp h - 1 - h
  let B := Complex.exp (h+w) - 1 - (h+w)
  let D := 1 - Complex.exp h
  let E := (1 - Complex.exp (h+w))/D - 1
  let v := -(Complex.I*U/(d:ℂ))
  have ns : d^2 ≤ d/1000 := by linarith only [mul_le_mul_of_nonneg_left small dp.le]
  have hs : ‖h‖ = d-g := by
    unfold h
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    ring
  have hw : ‖w‖ ≤ d/500 := by
    unfold w
    rw [norm_mul,Complex.norm_I,one_mul]
    linarith only [hu,hv,norm_sub_le U V]
  have hm : ‖h+w‖ ≤ 2*d := by linarith only [hs,hw,norm_add_le h w,gn,dp]
  have a : ‖A‖ ≤ d^2 := by
    exact (Complex.norm_exp_sub_one_sub_id_le (x:=h) (by linarith)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
  have b : ‖B‖ ≤ 4*d^2 := by
    refine (Complex.norm_exp_sub_one_sub_id_le (x:=h+w) (by linarith)).trans ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq (by ring)
  have den : d/4 ≤ ‖D‖ := by
    have e : h = -D - A := by unfold A D; ring
    have k := norm_sub_le (-D) A
    rw [← e,norm_neg] at k
    linarith only [hs,k,sep,a,ns,dp]
  have ne : D ≠ 0 := norm_pos_iff.mp (by linarith)
  have ev : E*D = A - B - w := by
    unfold E
    rw [sub_mul,div_mul_cancel₀ _ ne]
    unfold D A B
    ring
  have ee : ‖E‖ ≤ 1/8 := by
    have l := norm_sub_le (A-B) w
    rw [← ev,norm_mul] at l
    have vl := mul_le_mul_of_nonneg_left den (norm_nonneg E)
    apply le_of_mul_le_mul_right _ dp
    linarith only [l,vl,norm_sub_le A B,hw,a,b,ns,dp]
  have vv : ‖v‖ ≤ 1/1000 := by
    unfold v
    rw [norm_neg,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos dp,div_le_iff₀ dp]
    linarith only [hu]
  have id : (E-v)*D = (A-B + Complex.I*V) + v*(A+(g:ℂ)) := by
    have t : v*(d:ℂ) = -(Complex.I*U) := by
      unfold v
      rw [neg_mul,div_mul_cancel₀ _ (by exact_mod_cast dp.ne')]
    have c : D = (d:ℂ) - g - A := by unfold D A h; ring
    rw [sub_mul,ev,c]
    unfold w
    linear_combination -t
  have normid := norm_add_le (A-B + Complex.I*V) (v*(A+(g:ℂ)))
  rw [← id,norm_mul,norm_mul] at normid
  have vA := (mul_le_mul_of_nonneg_right (show ‖v‖ ≤ 1 by linarith) (norm_nonneg (A+(g:ℂ))))
  have n1 := norm_add_le A (g:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg gn] at n1
  have n2 := norm_add_le (A-B) (Complex.I*V)
  rw [norm_mul,Complex.norm_I,one_mul] at n2
  have e1 : d * ‖E-v‖ ≤ 4*(6*d^2 + g + ‖V‖) := by
    linarith only [mul_le_mul_of_nonneg_left den (norm_nonneg (E-v)),normid,
      n1,n2,vA,norm_sub_le A B,a,b]
  have bound := mul_le_mul_of_nonneg_left
    (Coupled.log_lip ee (y:=v) (by linarith)) dp.le
  rw [show 1+E = (1 - Complex.exp (h+w))/D by unfold E;ring,
      show 1+v = 1 - Complex.I*U/(d:ℂ) by rfl] at bound
  change d * ‖Complex.log ((1 - Complex.exp (h+w))/D) - _‖ ≤ _
  linarith only [bound,e1]


variable {ι κ : Type} [LinearOrder ι] {s : FiniteSource ι κ} {R : ℝ}

def logLead (s : FiniteSource ι κ) (i : ι) (z : ℂ) :=
  Complex.log (1 - Complex.I * ((s.width i : ℂ) * z) / (s.depth i : ℂ))

def pairLead (s : FiniteSource ι κ) (i j : ι) (z : ℂ) :=
  if j < i then (s.size j:ℂ) / (s.size i:ℂ) * s.logLead i z else 0

def pairRest (s : FiniteSource ι κ) (i j : ι) (z y : ℂ) :=
  s.pairKernel i j z y + (if i=j ∧ i=s.top then z*y else 0) - s.pairLead i j z

theorem Domain.sine_tiny (d : s.Domain (1000*R)) (i : ι) {x y : ℂ}
    (hx : ‖x‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) : ‖s.sineLog i x y‖ ≤ 1/1000 := by
  have wp := d.ht.trans_le (d.ord i)
  have w : s.width i * (16*(4*(1000*R))+1) ≤ 1/100 := by
    by_cases q : i = s.top
    · exact q.symm ▸ d.small
    · linarith only [d.later i q,d.cap i q]
  let t := (s.width i : ℂ)*(x-y)/2
  have bt : ‖t‖ ≤ 1/10000 := by
    unfold t
    rw [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
    have m := mul_le_mul_of_nonneg_left
      ((norm_sub_le x y).trans (add_le_add hx hy)) wp.le
    linarith only [w,m,wp]
  unfold sineLog
  change ‖if t=0 then (0:ℂ) else Complex.log (Complex.sin t / t)‖ ≤ _
  split
  · norm_num
  · rename_i hn
    have h := sine_ratio_close (show ‖t‖ ≤ 1/100 by linarith only [bt]) hn
    have l := Complex.norm_log_one_add_half_le_self (h.trans
      (show ‖t‖ ≤ 1/2 by linarith only [bt]))
    rw [add_sub_cancel] at l
    linarith only [l,h,bt]

theorem Domain.pair_diagonal (d : s.Domain (1000*R)) (i : ι) {z y : ℂ}
    (hz : ‖z‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) : ‖s.pairRest i i z y‖ ≤ 1/64 := by
  have h0 : ‖(0:ℂ)‖ ≤ 40*R := by rw [norm_zero]; exact (norm_nonneg _).trans hz
  have e : s.pairRest i i z y = 2*(s.sineLog i z y - s.sineLog i 0 y) := by
    simp [pairRest,pairKernel,pairLead]
  rw [e,norm_mul,Complex.norm_ofNat]
  linarith only [norm_sub_le (s.sineLog i z y) (s.sineLog i 0 y),
    d.sine_tiny i hz hy,d.sine_tiny i h0 hy]

theorem Domain.cross_tiny (d : s.Domain (1000*R)) (non : ∀ i, 0 ≤ s.depth i)
    {i j : ι} (lt : i < j) {x y : ℂ} (hx : ‖x‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) :
    s.depth j * ‖s.crossLog i j x y - s.logLead j y‖ ≤
      48 * s.depth j ^ 2 + 8 * s.depth i + 8 * (|s.width i| * (40*R)) := by
  have pos (k : ι) := d.ht.trans_le (d.ord k)
  have nt : j ≠ s.top := ne_of_gt ((d.first i).trans_lt lt)
  have wj := d.later j nt
  have dj : 0 < s.depth j := by
    linarith only [wj,mul_pos (pos j) (show 0 < 16*(4*(1000*R))+1 by linarith [d.hr])]
  have wi : s.width i * (16*(4*(1000*R))+1) ≤ s.depth j/8 := by
    by_cases q : i = s.top
    · subst i
      exact (mul_le_mul_of_nonneg_right (d.ord j) (by linarith [d.hr])).trans wj
    · linarith only [d.later i q,d.sep i j lt,dj]
  have p (k : ι) (z : ℂ) (hz : ‖z‖ ≤ 40*R) : ‖(s.width k:ℂ)*z‖ ≤ |s.width k| * (40*R) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have u := p j y hy
  have v := p i x hx
  rw [abs_of_pos (pos j)] at u
  have hu : ‖(s.width j:ℂ)*y‖ ≤ s.depth j/1000 := by
    linarith only [wj,u,pos j,dj]
  have hv : ‖(s.width i:ℂ)*x‖ ≤ s.depth j/1000 := by
    rw [abs_of_pos (pos i)] at v
    linarith only [wi,v,pos i,dj]
  exact (crossLog_scalar (non i) (d.sep i j lt) dj (d.cap j nt) hu hv).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by norm_num)))

/-- A uniform approximation of each cross logarithm by its later
one-variable term gives a bound on both orientations of the residual. -/
theorem pair_off {i j : ι} (ne : i ≠ j) {z y : ℂ}
    (hz : ‖z‖ ≤ 40*R) (hy : ‖y‖ ≤ 40*R) (ε : ℝ)
    (cross : ∀ g l, g < l → ∀ x w : ℂ, ‖x‖ ≤ 40*R → ‖w‖ ≤ 40*R →
      ‖s.crossLog g l x w - s.logLead l w‖ ≤ ε) :
    ‖s.pairRest i j z y‖ ≤ (s.size j:ℝ)/s.size i * (2*ε) := by
  have h0 : ‖(0:ℂ)‖ ≤ 40*R := by rw [norm_zero]; exact (norm_nonneg _).trans hz
  have cs : ‖(s.size j:ℂ) / (s.size i:ℂ)‖ = (s.size j:ℝ)/s.size i := by
    rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
  simp only [pairRest,pairKernel,if_neg ne,ne, false_and,if_false,add_zero,pairLead,oriented]
  rcases lt_or_gt_of_ne ne with h|h
  · rw [if_pos h,if_pos h,if_neg (not_lt.mpr h.le),sub_zero,norm_mul,cs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [cross i j h z y hz hy,cross i j h 0 y h0 hy,
      norm_sub_le_norm_sub_add_norm_sub (s.crossLog i j z y) (s.logLead j y)
        (s.crossLog i j 0 y),norm_sub_rev (s.crossLog i j 0 y) (s.logLead j y)]
  · rw [if_neg (not_lt.mpr h.le),if_neg (not_lt.mpr h.le),if_pos h,← mul_sub,norm_mul,cs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have c0 := cross j i h y 0 hy h0
    rw [show s.logLead i 0 = 0 by simp [logLead],sub_zero] at c0
    rw [sub_right_comm]
    linarith only [cross j i h y z hy hz,c0,
      norm_sub_le (s.crossLog j i y z - s.logLead i z) (s.crossLog j i y 0)]

#print axioms crossLog_scalar
#print axioms Domain.sine_tiny
#print axioms Domain.pair_diagonal
#print axioms Domain.cross_tiny
#print axioms pair_off

end OPAC038.Coupled.FiniteSource

