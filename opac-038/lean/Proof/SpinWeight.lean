import DensityMatch

/-!
# Exact homogeneity of the unspecialised Laurent product
Both the target and the power product lose exactly one unit of degree.
All cross terms and same-block terms are rotation invariant, before
integration and including zero power sums or coincident nodes.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

def rot (x : T r) (b : UnitAddCircle) : T r := fun i => x i + b

theorem wave_rot (ρ : Radii) (x : T r) (b : UnitAddCircle) {i : ℕ} (hi : i < r) (k : ℤ) :
    wave ρ i k (rot x b) = fourier k b * wave ρ i k x := by
  simp only [wave,dif_pos hi,rot,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  ring

theorem weyl_rot (ρ : Radii) (x : T r) (b : UnitAddCircle) (p : Pair)
    (h₁ : p.1 < r) (h₂ : p.2 < r) : weyl ρ p (rot x b) = weyl ρ p x := by
  rw [weyl,weyl,wave_rot _ _ _ h₁,wave_rot _ _ _ h₂,mul_mul_mul_comm,
    ← fourier_add,neg_add_cancel,fourier_zero,one_mul]

theorem disc_rot (ρ : Radii) (x : T r) (b : UnitAddCircle) (ps : List Pair)
    (hp : ∀ p ∈ ps, p.1 < r ∧ p.2 < r) :
    discriminant ρ ps (rot x b) = discriminant ρ ps x := by
  exact congrArg List.prod (List.map_congr_left (fun p h =>
    weyl_rot ρ x b p (hp p h).1 (hp p h).2))

theorem forward (r : ℕ) : ∀ p ∈ roots r, p.1 < r ∧ p.2 < r := by
  rintro ⟨i,j⟩ h
  have q := (roots_spec r i j).mp h
  exact ⟨q.1.trans q.2,q.2⟩

theorem backward (hk : ks.sum = r) : ∀ p ∈ reverseAll 0 ks, p.1 < r ∧ p.2 < r := by
  rintro ⟨i,j⟩ h
  have q := (Phase.all_spec 0 j i ks).mp h
  change i < r ∧ j < r
  omega

theorem powers_rot (ρ : Radii) (x : T r) (b : UnitAddCircle) (k : ℤ) :
    S ρ k (rot x b) = fourier k b * S ρ k x := by
  simp only [Spread.sum_form,wave_rot _ _ _ (Fin.isLt _),Finset.mul_sum]

theorem fourier_pow (p : UnitAddCircle) (k : ℤ) (a : ℕ) :
    fourier k p ^ a = fourier (k * (a:ℤ)) p := by
  induction a with
  | zero => simp only [pow_zero,Nat.cast_zero,mul_zero,fourier_zero]
  | succ a ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,fourier_add]

theorem power_part (ρ : Radii) (x : T r) (b : UnitAddCircle)
    (hf : 1 ≤ f 1) (m : ℕ) :
    (S ρ 1 (rot x b))^(f 1-1) * highProduct ρ f m (rot x b) =
      fourier ((OPAC038.weight (m+1) f : ℤ)-1) b *
        ((S ρ 1 x)^(f 1-1) * highProduct ρ f m x) := by
  induction m with
  | zero =>
    rw [powers_rot,mul_pow,fourier_pow]
    simp only [highProduct,mul_one,OPAC038.weight,total,zero_add,one_mul,Nat.cast_sub hf,
      Nat.cast_one]
  | succ m ih =>
    have t : (OPAC038.weight (m+1+1) f : ℤ)-1 =
        (↑(m+2:ℕ):ℤ) * f (m+2) + ((OPAC038.weight (m+1) f : ℤ)-1) := by
      rw [show OPAC038.weight (m+1+1) f =
          OPAC038.weight (m+1) f + (m+2)*f (m+2) from rfl]
      push_cast
      ring
    rw [highProduct,highProduct,powers_rot ρ x b (↑(m+2:ℕ)),mul_pow,fourier_pow,t,fourier_add]
    calc
      _ = (fourier ((↑(m+2:ℕ):ℤ) * f (m+2)) b * (S ρ (↑(m+2:ℕ)) x)^f (m+2)) *
          ((S ρ 1 (rot x b))^(f 1-1) * highProduct ρ f m (rot x b)) := by ring
      _ = _ := by rw [ih]; ring

theorem target_total (xs : List ℕ) :
    (∑ i : Fin xs.length, target xs i) = (xs.sum:ℤ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Fin.sum_univ_succ]
    simpa only [target, Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,List.sum_cons, Nat.cast_add] using
      congrArg (fun t : ℤ => (a:ℤ)+t) ih

theorem target_rank (hl : row.getLast? = some 1) :
    (∑ i : Fin (rank row), target row i) = (row.sum:ℤ)-1 := by
  obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rw [show rank (xs ++ [1]) = xs.length by simp [rank]]
  have q : (∑ i : Fin xs.length, target (xs ++ [1]) i) =
      ∑ i : Fin xs.length, target xs i := by
    apply sum_congr rfl
    intro i _
    rw [target,target,List.getElem?_append_left i.isLt]
  rw [q,target_total]
  simp

theorem product_fourier (b : UnitAddCircle) (e : Fin r → ℤ) (s : Finset (Fin r)) :
    (∏ i ∈ s, fourier (e i) b) = fourier (∑ i ∈ s, e i) b := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,fourier_zero]
  | @insert a s h ih =>
    rw [prod_insert h,sum_insert h,fourier_add,ih]

theorem mon_rot (ρ : Radii) (x : T (rank row)) (b : UnitAddCircle)
    (hl : row.getLast? = some 1) :
    mon ρ (target row) (rot x b) =
      fourier (-((row.sum:ℤ)-1)) b * mon ρ (target row) x := by
  rw [show rot x b = x+(fun _ => b) from rfl,Stage.mon_shifted]
  simp only [Stage.phase,mFourier,ContinuousMap.coe_mk,product_fourier,sum_neg_distrib,target_rank hl]

theorem weight_rot (ρ : Radii) (x : T (rank row)) (b : UnitAddCircle)
    (hn : row.sum = n) (hl : row.getLast? = some 1) (hk : ks.sum = rank row)
    (hf : Profile n f) (h1 : 1 ≤ f 1) :
    Torus.weight ρ n f row ks (rot x b) = Torus.weight ρ n f row ks x := by
  cases n with
  | zero => exact False.elim (by have := hf.2.1 1 (by decide); omega)
  | succ m =>
    rw [Torus.weight,Torus.weight,polynomial,polynomial,Nat.add_sub_cancel,
      mon_rot _ _ _ hl,disc_rot _ _ _ _ (forward _),disc_rot _ _ _ _ (backward hk),
      power_part _ _ _ h1,hf.2.2,hn]
    have one : fourier (-(((m+1:ℕ):ℤ)-1)) b * fourier (((m+1:ℕ):ℤ)-1) b = 1 := by
      rw [← fourier_add,neg_add_cancel,fourier_zero]
    conv_rhs => rw [← one_mul (mon _ _ _ * _),← one]
    ring

#print axioms weight_rot
end OPAC038.Torus.Iterated.Fitted.Spin
