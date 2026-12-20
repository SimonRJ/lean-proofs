import SignCharacter
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The cycle-index derivative on true profiles
The local insertion lemmas are adapted from Euler.lean. A tagged
k-cycle cancels precisely its multiplicity and rotational symmetry.
-/
noncomputable section
namespace OPAC038.CycleWeights
open Singletons Finset
open scoped Classical
private abbrev P := Nat → Nat

private theorem tstep (n : Nat) (f : P) : total (n+1) f = total n f + f (n+1) := rfl

private theorem agree (n : Nat) {f g : P}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, tstep n g, ih (fun i hi hj => h i hi (by omega)),
      h (n+1) (by omega) (by omega)]

private theorem extend (m n : Nat) (f : P)
    (z : ∀ i, m < i → f i = 0) (hm : m ≤ n) : total n f = total m f := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    rw [this]
  | succ n ih =>
    by_cases he : m = n+1
    · rw [he]
    · rw [total, z _ (by omega), Nat.add_zero]
      exact ih (by omega)

private theorem zeroSum (n : Nat) (f : P) (z : ∀ i, 0 < i → i ≤ n → f i = 0) :
    total n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, z _ (by omega) (by omega), Nat.add_zero]
    exact ih (fun i hi hj => z i hi (by omega))

private theorem pointMass (n i a : Nat) (hi : 0 < i) (hn : i ≤ n) :
    total n (fun j => if j = i then a else 0) = a := by
  rw [extend i n _ (fun j h => if_neg (by omega)) hn]
  cases i with
  | zero => omega
  | succ i =>
    rw [total, if_pos rfl, zeroSum i _ (fun j _ hj => if_neg (by omega)), Nat.zero_add]

private def copies (f : P) (i a : Nat) : P := put i (f i + a) f
private def remove (g : P) (i a : Nat) : P := put i (g i - a) g

private theorem undo (f : P) (i a : Nat) : remove (copies f i a) i a = f := by
  funext k
  by_cases e : k = i <;> simp [copies, remove, put, e]

private theorem redo (g : P) (i a : Nat) (ha : a ≤ g i) :
    copies (remove g i a) i a = g := by
  funext k
  by_cases e : k = i <;> simp [copies, remove, put, e, Nat.sub_add_cancel ha]

private theorem weight_copies (n i a : Nat) (f : P) (hi : 0 < i) (hi' : i ≤ n) :
    weight n (copies f i a) = weight n f + i*a := by
  unfold weight
  have he : total n (fun j => j * copies f i a j) =
      total n (fun j => j*f j + (if j = i then i*a else 0)) := by
    apply agree
    intro j _ _
    by_cases e : j = i <;> simp [copies, put, e, Nat.mul_add]
  rw [he, total_add n (fun j => j*f j) (fun j => if j = i then i*a else 0),
    pointMass n i (i*a) hi hi']

private theorem wt_extend (m n : Nat) (f : P)
    (h : ∀ r, m < r → f r = 0) (le : m ≤ n) :
    weight n f = weight m f := by
  apply extend m n _ _ le
  intro r hr
  simp [h r hr]

private theorem wt_support (n m : Nat) (f : P)
    (h : ∀ r, n < r → f r = 0) (wt : weight n f = m) :
    ∀ r, m < r → f r = 0 := by
  intro r hr
  by_cases le : r ≤ n
  · have bound : r*f r ≤ m := by
      rw [← wt]
      exact total_ge n (fun j => j*f j) r (by omega) le
    cases he : f r with
    | zero => rfl
    | succ a => rw [he, Nat.mul_succ] at bound; omega
  · exact h r (by omega)

private theorem copies_iff (n i j a : Nat) (hi : 0 < i) (hi' : i ≤ n)
    (hj : j ≤ n) (ha : i*a = j) (g : P) :
    (Profile n g ∧ j ≤ i*g i) ↔ ∃ f, Profile (n-j) f ∧ copies f i a = g := by
  constructor
  · rintro ⟨hg, ht⟩
    have le : a ≤ g i := Nat.le_of_mul_le_mul_left (ha.symm ▸ ht) hi
    have hz : ∀ r, n < r → remove g i a r = 0 := by
      intro r hr
      simp [remove, put, show r ≠ i by omega, hg.2.1 r hr]
    have hw := weight_copies n i a (remove g i a) hi hi'
    rw [redo _ _ _ le, hg.2.2, ha] at hw
    have e : weight n (remove g i a) = n-j := by omega
    have hs := wt_support _ _ _ hz e
    refine ⟨remove g i a, ⟨?_, hs, ?_⟩, redo _ _ _ le⟩
    · simp [remove, put, show 0 ≠ i by omega, hg.1]
    · exact (wt_extend _ _ _ hs (by omega : n-j ≤ n)).symm.trans e
  · rintro ⟨f, hf, e⟩
    subst g
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simp [copies, put, show 0 ≠ i by omega, hf.1]
    · intro r hr
      simp [copies, put, show r ≠ i by omega, hf.2.1 r (by omega)]
    · rw [weight_copies _ _ _ _ hi hi', wt_extend (n-j) n f hf.2.1 (by omega),
        hf.2.2, ha, Nat.sub_add_cancel hj]
    · simp only [copies, put, if_true, Nat.mul_add, ha]
      omega


abbrev ProfileFn := ℕ → ℕ
def add (k : ℕ) (f : ProfileFn) := put k (f k + 1) f
def rows (n : ℕ) := (columns n).toFinset
theorem mem {n : ℕ} {f : ProfileFn} : f ∈ rows n ↔ Profile n f := by
  simp [rows,mem_columns]

theorem inserted {n k : ℕ} (hk : 1 ≤ k) (kn : k ≤ n) :
    (rows n).filter (fun g => k ≤ k * g k) = (rows (n-k)).image (add k) := by
  ext g
  simp only [mem_filter,mem_image,mem]
  exact copies_iff n k k 1 hk kn kn (by simp) g

def cost (n : ℕ) (f : ProfileFn) := ∏ i ∈ Icc 1 n, i ^ f i * (f i).factorial
def avg (n : ℕ) (F : ProfileFn → ℚ) := ∑ f ∈ rows n, F f / (cost n f : ℚ)

theorem cost_stable {a b : ℕ} (ab : a ≤ b) {f : ProfileFn} (hf : Profile a f) :
    cost b f = cost a f := by
  symm
  apply prod_subset
  · intro i hi; simp only [mem_Icc] at *; omega
  intro i hi nh
  simp only [mem_Icc] at hi nh
  simp [hf.2.1 i (by omega)]

theorem cost_add {n k : ℕ} (hk : 1 ≤ k) (kn : k ≤ n) {f : ProfileFn}
    (hf : Profile (n-k) f) :
    cost n (add k f) = cost (n-k) f * (k * add k f k) := by
  have e (i : ℕ) : i ^ (add k f i) * (add k f i).factorial =
      i ^ f i * (f i).factorial * (if k=i then k * add k f k else 1) := by
    by_cases h : k=i
    · subst i
      simp [add,put,Nat.factorial_succ,pow_succ]
      ring
    · simp [add,put,h,Ne.symm h]
  rw [← cost_stable (Nat.sub_le n k) hf]
  unfold cost
  simp_rw [e]
  rw [prod_mul_distrib]
  simp [hk,kn]

theorem mark {n k : ℕ} (hk : 1 ≤ k) (kn : k ≤ n) (F : ProfileFn → ℚ) :
    (∑ f ∈ rows n, ((k * f k : ℕ):ℚ) * (F f / (cost n f : ℚ))) =
      avg (n-k) (fun f => F (add k f)) := by
  have e : (rows n).filter (fun g => k ≤ k*g k) ⊆ rows n := filter_subset _ _
  rw [← sum_subset e (f:=fun f => ((k * f k : ℕ):ℚ) * (F f / (cost n f : ℚ))) (by
    intro g hg hm
    have h : ¬ k ≤ k*g k := fun v => hm (mem_filter.mpr ⟨hg,v⟩)
    cases q : g k with
    | zero => simp [q]
    | succ j => rw [q,Nat.mul_succ] at h;omega),inserted hk kn,sum_image]
  · apply sum_congr rfl
    intro f hf
    rw [cost_add hk kn (mem.mp hf),Nat.cast_mul (cost _ f)]
    have hp : ((k * add k f k : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (by omega : k ≠ 0) (by simp [add,put] : add k f k ≠ 0)
    rw [div_mul_eq_div_div, mul_div_cancel₀ _ hp]
  · intro f _ g _ h
    exact (undo f k 1).symm.trans ((congrArg (fun x => remove x k 1) h).trans (undo g k 1))

theorem weight_eq (n : ℕ) (f : ProfileFn) :
    weight n f = ∑ k ∈ Icc 1 n, k*f k := by
  induction n with
  | zero => simp [weight,total]
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k; simp only [mem_Icc,mem_insert]; omega
    rw [e,sum_insert (by simp),← ih,Nat.add_comm (_ * _) (weight n f)]
    rfl

theorem derivative (n : ℕ) (F : ProfileFn → ℚ) :
    n * avg n F = ∑ k ∈ Icc 1 n, avg (n-k) (fun f => F (add k f)) := by
  rw [avg,mul_sum]
  have e (f : ProfileFn) (hf : f ∈ rows n) :
      (n:ℚ) * (F f / (cost n f : ℚ)) =
      ∑ k ∈ Icc 1 n, ((k * f k : ℕ):ℚ) * (F f / (cost n f : ℚ)) := by
    rw [← sum_mul,← Nat.cast_sum,← weight_eq,(mem.mp hf).2.2]
  rw [sum_congr rfl e,sum_comm]
  exact sum_congr rfl fun k hk => mark (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 F

#print axioms derivative
end OPAC038.CycleWeights
