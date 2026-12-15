import TransportGradient

/-!
# Choice of principal branches on the finite-source disks

The two-variable sine ratio stays within 1/100 of 1. The real part of
the exponent in every cross ratio is at most minus a quarter of the
later depth. Thus the arguments of the logarithms avoid the negative
real axis uniformly, before the measures or displacements are chosen.
-/
noncomputable section
namespace OPAC038.Coupled.FiniteSource

theorem sine_ratio_close {t : ℂ} (ht : ‖t‖ ≤ 1/100) (hn : t ≠ 0) :
    ‖Complex.sin t / t - 1‖ ≤ ‖t‖ := by
  let E (u : ℂ) := Complex.exp u - 1 - u
  have e : ‖E (-t * Complex.I)‖ ≤ ‖t‖^2 := by
    have a := Complex.norm_exp_sub_one_sub_id_le
      (x:=-t*Complex.I) (by rw [norm_mul, norm_neg,Complex.norm_I]; linarith)
    simpa [E,norm_mul] using a
  have g : ‖E (t * Complex.I)‖ ≤ ‖t‖^2 := by
    have a := Complex.norm_exp_sub_one_sub_id_le
      (x:=t*Complex.I) (by rw [norm_mul,Complex.norm_I]; linarith)
    simpa [E,norm_mul] using a
  have id : Complex.sin t - t =
      (E (-t*Complex.I) - E (t*Complex.I)) * Complex.I / 2 := by
    unfold E Complex.sin
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [div_sub_one hn,id,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),
    norm_div,norm_mul,Complex.norm_I,Complex.norm_ofNat]
  linarith only [norm_sub_le (E (-t * Complex.I)) (E (t * Complex.I)), e, g]

theorem cross_ratio_re {g d : ℝ} {w : ℂ} (dg : g ≤ d/2) (hd : 0 < d)
    (hw : ‖w‖ ≤ d/4) :
    0 < ((1 - Complex.exp ((g : ℂ) - (d : ℂ) + w)) /
      (1 - Complex.exp ((g : ℂ) - (d : ℂ)))).re := by
  have den : 1 - Complex.exp ((g : ℂ) - (d : ℂ)) = ↑(1 - Real.exp (g-d)) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_sub]
  have ne : ‖Complex.exp ((g : ℂ) - (d : ℂ) + w)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff,Complex.add_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re]
    linarith only [dg,hd,hw,Complex.re_le_norm w]
  rw [den,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  exact div_pos (sub_pos.mpr ((Complex.re_le_norm _).trans_lt ne))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

variable {ι κ : Type} [LinearOrder ι] {s : FiniteSource ι κ} {R : ℝ}

theorem branches_of_widths (hr : 1 ≤ R) (first : ∀ i, s.top ≤ i)
    (ht : 0 < s.width s.top) (ord : ∀ i, s.width s.top ≤ s.width i)
    (small : s.width s.top * (16*R+1) ≤ 1/100)
    (later : ∀ i, i ≠ s.top → s.width i * (16*R+1) ≤ s.depth i/8)
    (cap : ∀ i, i ≠ s.top → s.depth i ≤ 1/1000)
    (sep : ∀ i j, i < j → s.depth i ≤ s.depth j/2) :
    s.Branches R := by
  have pos (i : ι) : 0 < s.width i := ht.trans_le (ord i)
  have radius : 0 < 16*R+1 := by linarith
  have part (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 16*R+1) :
      ‖(s.width i : ℂ)*z‖ ≤ s.width i*(16*R+1) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos i)]
    exact mul_le_mul_of_nonneg_left hz (pos i).le
  constructor
  · intro i j lt x y hx hy
    have diff : j ≠ s.top := ne_of_gt ((first i).trans_lt lt)
    have wj := later j diff
    have dj : 0 < s.depth j := by linarith only [wj,mul_pos (pos j) radius]
    have wi : s.width i * (16*R+1) ≤ s.depth j/8 := by
      by_cases q : i = s.top
      · subst i
        exact (mul_le_mul_of_nonneg_right (ord j) radius.le).trans wj
      · linarith only [later i q,sep i j lt,dj]
    have l : ‖Complex.I * ((s.width j : ℂ) * y - (s.width i : ℂ) * x)‖ ≤ s.depth j/4 := by
      rw [norm_mul,Complex.norm_I,one_mul]
      refine (norm_sub_le _ _).trans ?_
      linarith only [part i x hx,part j y hy,wi,wj]
    exact fun e => (not_lt_of_ge (cross_ratio_re (sep i j lt) dj l).le)
      (Complex.arg_eq_pi_iff.mp e).1
  · intro i x y hx hy t hn
    have w : s.width i * (16*R+1) ≤ 1/100 := by
      by_cases q : i = s.top
      · exact q.symm ▸ small
      · linarith only [later i q,cap i q]
    have bt : ‖t‖ ≤ 1/100 := by
      unfold t
      rw [norm_div,Complex.norm_ofNat,mul_sub]
      linarith only [part i x hx,part i y hy,w,
        norm_sub_le ((s.width i : ℂ)*x) ((s.width i : ℂ)*y)]
    have close := (sine_ratio_close bt hn).trans_lt (by linarith : ‖t‖ < 1)
    have r := Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_of_norm_lt_one close)
    simpa only [add_sub_cancel] using r

#print axioms sine_ratio_close
#print axioms cross_ratio_re
#print axioms branches_of_widths
end OPAC038.Coupled.FiniteSource

