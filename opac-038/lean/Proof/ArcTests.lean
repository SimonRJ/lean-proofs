import WeylKernel

/-!
# Near-unit relative estimates, uniform in the argument

The tests use squared norms of finite geometric progressions, avoiding
any division by zero at z=1. A forward and a reverse triangle estimate
control the maximum by eight times the average.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt

namespace Arc
open Chord
abbrev C := Chord.Circle
variable (z : C)

def chain (k : ℕ) : ℂ := ∑ i ∈ range k, z.val^i
def energy (k : ℕ) := ‖chain z k‖^2
def total (j : ℕ) := ∑ i ∈ range j, energy z (i+1)

theorem nn (k : ℕ) : 0 ≤ energy z k := sq_nonneg _
theorem energy_one : energy z 1 = 1 := by simp [energy,chain]
theorem sum_form (j : ℕ) : total z j = ∑ i ∈ range (j+1), energy z i := by
  rw [sum_range_succ']
  simp [total,energy,chain]

theorem energy_chord (k : ℕ) :
    Kernel.dist2 z k = energy z k * ‖z.val-1‖^2 := by
  unfold Kernel.dist2 Chord.D energy chain
  rw [← geom_sum_mul,norm_mul,mul_pow]

theorem add_chain (a b : ℕ) :
    chain z (a+b) = chain z a + z.val^a*chain z b := by
  simp only [chain,sum_range_add,pow_add,Finset.mul_sum]

theorem forward (a b : ℕ) :
    energy z (a+b) ≤ 2*(energy z a+energy z b) := by
  have p := norm_add_le (chain z a) (z.val^a * chain z b)
  rw [norm_mul,norm_pow,z.property,one_pow,one_mul,← add_chain] at p
  unfold energy
  linarith only [pow_le_pow_left₀ (norm_nonneg _) p 2,
    sq_nonneg (‖chain z a‖-‖chain z b‖)]

theorem back (a b : ℕ) :
    energy z b ≤ 2*(energy z a+energy z (a+b)) := by
  have v := norm_sub_le (chain z (a+b)) (chain z a)
  rw [show chain z (a+b) - chain z a = z.val^a * chain z b by
    rw [add_chain,add_sub_cancel_left],norm_mul,norm_pow,z.property,one_pow,one_mul] at v
  unfold energy
  linarith only [pow_le_pow_left₀ (norm_nonneg _) v 2,
    sq_nonneg (‖chain z a‖-‖chain z (a+b)‖)]

theorem summed {j m : ℕ} (hm : m ≤ j+1) :
    ∑ i ∈ range m, energy z i ≤ total z j := by
  rw [sum_form]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => nn z i)

theorem peak {j m : ℕ} (hm : m ≤ j) :
    (j:ℝ)*energy z m ≤ 8*total z j := by
  have u := Finset.sum_le_sum (s:=range (m+1))
    (f:=fun _ => energy z m)
    (g:=fun i => 2*(energy z i+energy z (m+1-1-i))) (by
      intro i hi
      have e := forward z i (m+1-1-i)
      rw [show i+(m+1-1-i) = m by have := mem_range.mp hi;omega] at e
      exact e)
  rw [sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,sum_add_distrib,
    sum_range_reflect] at u
  have w := Finset.sum_le_sum (s:=range (j-m)) (fun i _ => back z i m)
  rw [sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,sum_add_distrib] at w
  have t : ∑ i ∈ range (j-m), energy z (i+m) ≤ total z j := by
    simp_rw [Nat.add_comm _ m]
    have y := summed z (show m+(j-m) ≤ j+1 by omega)
    rw [sum_range_add] at y
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ => nn z i)) y
  rw [Nat.cast_sub hm] at w
  rw [Nat.cast_succ] at u
  linarith only [u,w,t,nn z m,summed z (show m+1 ≤ j+1 by omega),
    summed z (show j-m ≤ j+1 by omega)]

theorem base (j : ℕ) (hj : 0 < j) : (j:ℝ) ≤ 8*total z j := by
  simpa [energy_one] using peak z (show 1 ≤ j from hj)

theorem norm_chain (k : ℕ) : ‖chain z k‖ ≤ (k:ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [norm_pow,z.property]

def mesh (N : ℕ) := 100*N^3
abbrev Points (N : ℕ) := Grid (mesh N)

theorem chain_move (w : C) (k : ℕ) :
    ‖chain z k - chain w k‖ ≤ (k:ℝ)^2*‖z.val-w.val‖ := by
  rw [chain,chain,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ range k, (k:ℝ)*‖z.val-w.val‖ := by
      apply norm_sum_le_of_le
      intro i hi
      apply (power_step z.property w.property i).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (norm_nonneg _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,pow_two,mul_assoc]

theorem energy_move (w : C) (k : ℕ) :
    |energy z k - energy w k| ≤ 2*(k:ℝ)^3*‖z.val-w.val‖ := by
  unfold energy
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖chain z k‖+‖chain w k‖)]
  have v := (abs_norm_sub_norm_le _ _).trans (chain_move z w k)
  have a := add_le_add (norm_chain z k) (norm_chain w k)
  first
    | exact (mul_le_mul v a (by positivity) (by positivity)).trans (by ring_nf;exact le_rfl)
    | exact (mul_le_mul a v (by positivity) (by positivity)).trans (by ring_nf;exact le_rfl)

theorem nearby {N : ℕ} (w : C) (e : code (mesh N) z = code (mesh N) w)
    {k : ℕ} (hk : k ≤ N) :
    |energy z k - energy w k| ≤ 1/10000 := by
  have a := cell_close (Prod.mk.inj e).1
  have b := cell_close (Prod.mk.inj e).2
  have p := Complex.norm_le_abs_re_add_abs_im (z.val-w.val)
  rw [Complex.sub_re,Complex.sub_im] at p
  have h := mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ 1024*mesh N)
  have v : ‖z.val-w.val‖*(1024*mesh N) ≤ 2 := by linarith only [a,b,h]
  unfold mesh at v
  push_cast at v
  have t := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_le.mpr hk) 3)
    (norm_nonneg (z.val-w.val))
  linarith only [v,t,energy_move z w k,mul_nonneg (pow_nonneg
    (Nat.cast_nonneg (α:=ℝ) N) 3) (norm_nonneg (z.val-w.val))]

def trimmed (i : ℕ) : ℝ := if i=0 then 0 else max 0 (energy z (i+1)-1/10000)

theorem trim_pos (i : ℕ) : 0 ≤ trimmed z i := by
  unfold trimmed;split;exact le_rfl;exact le_max_left _ _

theorem trim_upper (i : ℕ) : trimmed z i ≤ energy z (i+1) := by
  unfold trimmed
  split
  · exact nn _ _
  · exact max_le (nn _ _) (by linarith)

theorem trim_near (w : C) {N j : ℕ} (hj : j ≤ N)
    (e : code (mesh N) z = code (mesh N) w) {i : ℕ} (h : i < j) :
    trimmed w i ≤ energy z (i+1) := by
  have a := nearby z w e (show i+1 ≤ N by omega)
  unfold trimmed
  split
  · exact nn _ _
  · exact max_le (nn _ _) (by linarith only [(abs_le.mp a).1])

theorem trim_total {j : ℕ} (hj : 100000 ≤ j) :
    998/1000*total z j ≤ ∑ i ∈ range j, trimmed z i := by
  have a : ∀ i, energy z (i+1) ≤ trimmed z i + (1/10000 + if i=0 then 1 else 0) := by
    intro i
    by_cases h : i=0
    · subst i; rw [Nat.zero_add,energy_one];simp [trimmed]
    · simp only [trimmed, if_neg h]
      linarith only [le_max_right 0 (energy z (i+1)-1/10000)]
  have b := sum_le_sum (s := range j) (fun i _ => a i)
  rw [sum_add_distrib, sum_add_distrib, sum_const,card_range,nsmul_eq_mul,
    sum_ite_eq' _ 0 (fun _ => (1:ℝ)),if_pos (by simp;omega)] at b
  change total z j ≤ _ at b
  have v : (100000:ℝ) ≤ j := by exact_mod_cast hj
  linarith only [b,base z j (by omega),v]

theorem total_near (w : C) {N j : ℕ} (hj : j ≤ N) (hp : 0 < j)
    (e : code (mesh N) z = code (mesh N) w) :
    total z j ≤ 1001/1000*total w j := by
  have b : total z j ≤ ∑ i ∈ range j, (energy w (i+1)+1/10000) := by
    apply sum_le_sum
    intro i hi
    have t := nearby z w e (show i+1 ≤ N by have := mem_range.mp hi;omega)
    linarith only [(abs_le.mp t).2]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at b
  change total z j ≤ total w j + _ at b
  linarith only [b,base w j hp]

def mult (j : ℕ) := (j:ℝ)/(8000*total z j)
def localWeight (j i : ℕ) := mult z j * trimmed z i

theorem total_pos {j : ℕ} (p : 0 < j) : 0 < total z j := by
  have v : (0:ℝ) < j := by positivity
  linarith only [v,base z j p]

theorem amplitude {j i : ℕ} (h : i < j) :
    localWeight z j i ∈ Set.Icc (0:ℝ) (1/1000) := by
  have p := total_pos z (show 0 < j by omega)
  unfold localWeight mult
  refine ⟨mul_nonneg (by positivity) (trim_pos _ _),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [peak z (show i+1 ≤ j from h),
    mul_le_mul_of_nonneg_left (trim_upper z i) (Nat.cast_nonneg (α:=ℝ) j)]

abbrev TestId (N : ℕ) := Fin N × Points N
def vector (N : ℕ) (v : TestId N) (i : Fin N) : ℝ :=
  if i.val < part v.1 then localWeight (rep (mesh N) v.2) (part v.1) i.val else 0

theorem vector_bound {N : ℕ} (v : TestId N) (i : Fin N) : |vector N v i| ≤ 1/2 := by
  unfold vector
  split
  next h =>
    have a := amplitude (rep (mesh N) v.2) h
    rw [abs_of_nonneg a.1]
    linarith only [a.2]
  · norm_num

variable {L N : ℕ} {f : ℕ → ℕ}

def number (L i : ℕ) := ((i:ℝ)+1)/L
def signal (L : ℕ) (f : ℕ → ℕ) (i : ℕ) := number L i * f (i+1)

theorem test_expand (L : ℕ) (v : TestId N) (f : ℕ → ℕ) :
    test L (vector N v) f =
      ∑ i ∈ range (part v.1), localWeight (rep (mesh N) v.2) (part v.1) i *
        (signal L f i - center (number L i)) := by
  have h : part v.1 ≤ N := v.1.isLt
  rw [← cut_sum h]
  simp only [test,vector,signal,number,ite_mul,zero_mul,fluct,freq,part,Nat.cast_add,Nat.cast_one]

theorem var_expand (v : TestId N) :
    variance (vector N v) =
      ∑ i ∈ range (part v.1), 2*(localWeight (rep (mesh N) v.2) (part v.1) i)^2 := by
  have h : part v.1 ≤ N := v.1.isLt
  rw [← cut_sum h]
  simp only [variance,vector,ite_pow,zero_pow (by decide : 2≠0),mul_ite,mul_zero]

theorem weighted_bound {j : ℕ} (pos : 0 < L) (small : 1000*j ≤ L)
    {R : ℝ}
    (e : -(∑ i ∈ range j, 2*(localWeight z j i)^2) - R ≤
      ∑ i ∈ range j, localWeight z j i * (signal L f i - center (number L i))) :
    997/1000 * (∑ i ∈ range j, localWeight z j i) ≤
      ∑ i ∈ range j, localWeight z j i * signal L f i + R := by
  have v : ∑ i ∈ range j, (997/1000 * localWeight z j i) ≤
      ∑ i ∈ range j, (localWeight z j i * center (number L i) - 2*(localWeight z j i)^2) := by
    apply sum_le_sum
    intro i hi
    have p := amplitude z (mem_range.mp hi)
    have b : number L i ≤ 1/1000 := by
      rw [number, div_le_iff₀ (by positivity)]
      have t : 1000*((i:ℝ)+1) ≤ L := by
        exact_mod_cast (by have := mem_range.mp hi;omega : 1000*(i+1)≤L)
      linarith
    have a := center_lower (show 0 < number L i by unfold number;positivity)
    have u : 999/1000 ≤ center (number L i) := by linarith only [b,a]
    linarith only [mul_le_mul_of_nonneg_left u p.1,mul_le_mul_of_nonneg_left p.2 p.1]
  rw [← mul_sum, sum_sub_distrib] at v
  simp only [mul_sub,sum_sub_distrib] at e
  linarith only [v,e]

theorem scaled_test {j : ℕ} {R : ℝ} (hj : 100000 ≤ j)
    (cost : 8000000*R ≤ (j:ℝ))
    (h : 997/1000 * (∑ i ∈ range j, localWeight z j i) ≤
      (∑ i ∈ range j, localWeight z j i * signal L f i) + R) :
    994/1000*total z j ≤ ∑ i ∈ range j, trimmed z i * signal L f i := by
  have u := total_pos z (show 0 < j by omega)
  have m : 0 < mult z j := by
    unfold mult
    have : 0 < j := by omega
    positivity
  have v : R ≤ mult z j * (total z j / 1000) := by
    unfold mult
    rw [show (j:ℝ)/(8000*total z j)*(total z j/1000) = (j:ℝ)/8000000 by
      field_simp; ring]
    linarith only [cost]
  simp only [localWeight,mul_assoc,← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ m
  linarith only [mul_le_mul_of_nonneg_left (trim_total z hj) m.le,h,v,mul_pos m u]

def loadAt (L : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i=0 then (0:ℝ) else signal L f i

/-- The missing singleton contribution is discarded outright. -/
theorem block_lower (pos : 0 < L)
    {j : ℕ} (hj : 100000 ≤ j) (upper : j ≤ N) (small : 1000*j ≤ L)
    {R : ℝ} (cost : 8000000*R ≤ (j:ℝ))
    (tests : ∀ v, |test L (vector N v) f| ≤ variance (vector N v) + R) :
    99/100 * (∑ i ∈ range j, Kernel.dist2 z (i+1)) ≤
      ∑ i ∈ range j, Kernel.dist2 z (i+1) * loadAt L f i := by
  let v : TestId N := (⟨j-1,by omega⟩, code (mesh N) z)
  let w := rep (mesh N) v.2
  have eq : code (mesh N) z = code (mesh N) w := (rep_code _ _).symm
  have p := (abs_le.mp (tests v)).1
  rw [test_expand,var_expand,show part v.1=j by unfold part v; simp;omega,neg_add_rev,add_comm,
    ← sub_eq_add_neg] at p
  have a := scaled_test w hj cost (weighted_bound w pos small p)
  have c : ∑ i ∈ range j, trimmed w i * signal L f i ≤
      ∑ i ∈ range j, energy z (i+1)*loadAt L f i := by
    apply sum_le_sum
    intro i hi
    by_cases b : i=0
    · simp [trimmed,b,loadAt]
    rw [loadAt,if_neg b]
    exact mul_le_mul_of_nonneg_right (trim_near z w upper eq (mem_range.mp hi))
      (by unfold signal number; positivity)
  have d : 99/100*total z j ≤ ∑ i ∈ range j, energy z (i+1)*loadAt L f i := by
    linarith only [a,c,total_near z w upper (by omega) eq,total_pos w (j:=j) (by omega)]
  simp_rw [energy_chord z, mul_right_comm (energy z _) (‖z.val-1‖^2) (loadAt _ _ _)]
  rw [← Finset.sum_mul,← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (sq_nonneg _)
end Arc

end OPAC038.Tilt
