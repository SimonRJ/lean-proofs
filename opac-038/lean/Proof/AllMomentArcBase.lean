import ArcComparison

/-! Scale-sensitive low-band tests. The grid refines with N, and the
real amplitude parameter is the reciprocal of the integer m. The
singleton coordinate is given zero weight throughout. -/
noncomputable section
open Finset Real MeasureTheory
namespace OPAC038.Tilt.AllMoment
open Arc Chord Comparison
variable {m L N H K j : ℕ} {R q : ℝ} {f : ℕ → ℕ}

abbrev ArcIndex (N : ℕ) := Fin N × Arc.Points (N^2)

def clipped (m : ℕ) (z : C) (i : ℕ) : ℝ :=
  if i = 0 then 0 else max 0 (energy z (i+1)-1/m)

def normFactor (m : ℕ) (z : C) (j : ℕ) : ℝ :=
  (j:ℝ)/(16*m*Arc.total z j)

def coeff (m : ℕ) (z : C) (j i : ℕ) : ℝ :=
  normFactor m z j * clipped m z i

def angular (N m : ℕ) (v : ArcIndex N) (i : Fin N) : ℝ :=
  if i.val < part v.1 then coeff m (rep (mesh (N^2)) v.2) (part v.1) i.val else 0

theorem clip_nn (m : ℕ) (z : C) (i : ℕ) : 0 ≤ clipped m z i := by
  unfold clipped;split;exact le_rfl;exact le_max_left _ _

theorem clip_upper (m : ℕ) (z : C) (i : ℕ) : clipped m z i ≤ energy z (i+1) := by
  unfold clipped
  split
  · exact nn _ _
  exact max_le (nn _ _) (sub_le_self _ (by positivity))

theorem coeff_bound (z : C) (hm : 0 < m) {i : ℕ} (h : i < j) :
    0 ≤ coeff m z j i ∧ (m:ℝ)*coeff m z j i ≤ 1/2 := by
  have p := total_pos z (show 0 < j by omega)
  unfold coeff normFactor
  refine ⟨mul_nonneg (by positivity) (clip_nn _ _ _),?_⟩
  rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have a := (mul_le_mul_of_nonneg_left (clip_upper m z i)
    (Nat.cast_nonneg (α:=ℝ) j)).trans (peak z (show i+1 ≤ j from h))
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) m)]

theorem angular_bound (N m : ℕ) (v : ArcIndex N) (i : Fin N) : |angular N m v i| ≤ 1/2 := by
  by_cases e : m = 0
  · simp [e,angular,coeff,normFactor]
  unfold angular
  split
  next h =>
    have a := coeff_bound (rep (mesh (N^2)) v.2) (by omega : 0 < m) h
    rw [abs_of_nonneg a.1]
    exact (le_mul_of_one_le_left a.1 (by exact_mod_cast (by omega : 1 ≤ m))).trans a.2
  · norm_num

theorem angular_expand (L m : ℕ) (v : ArcIndex N) (f : ℕ → ℕ) :
    test L (angular N m v) f =
      ∑ i ∈ range (part v.1), coeff m (rep (mesh (N^2)) v.2) (part v.1) i *
        (signal L f i - center (number L i)) := by
  have h : part v.1 ≤ N := v.1.isLt
  rw [← cut_sum h]
  simp only [test,angular,signal,number,ite_mul,zero_mul,fluct,freq,part,Nat.cast_add,Nat.cast_one]

theorem angular_variance (m : ℕ) (v : ArcIndex N) :
    variance (angular N m v) =
      ∑ i ∈ range (part v.1), 2*(coeff m (rep (mesh (N^2)) v.2) (part v.1) i)^2 := by
  have h : part v.1 ≤ N := v.1.isLt
  rw [← cut_sum h]
  simp only [variance,angular,ite_pow,zero_pow (by decide : 2≠0),mul_ite,mul_zero]

#print axioms angular_bound
#print axioms angular_expand
#print axioms angular_variance
end OPAC038.Tilt.AllMoment
