import Reflection
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring

/-!
# The exact Laurent polynomial for the Frobenius coefficient

All factors live in the group ring on the integer exponent lattice.
The last coordinate is kept separately in the shift recurrence only.
-/
noncomputable section
namespace OPAC038.FrobeniusPoly
open Character Reflection

abbrev E (r : ℕ) := Fin (r+1) → ℤ
abbrev Poly (r : ℕ) := AddMonoidAlgebra ℤ (E r)
variable {r : ℕ}

def addr (r : ℕ) (e : Exp) (z : ℤ) : E r := fun i => if i.val = r then z else e i.val
def basis (r i : ℕ) : E r := fun j => if i = j.val then 1 else 0
def mono (u : E r) : Poly r := AddMonoidAlgebra.single u 1
def X (r i : ℕ) := mono (basis r i)
def ratio (r : ℕ) (p : Pair) : Poly r := 1 - mono (basis r p.2 - basis r p.1)
def powers (r k : ℕ) : Poly r := ((List.range (r+1)).map (fun i => X r i ^ k)).sum

theorem shift_front (e : Exp) (z k : ℤ) {i : ℕ} (hi : i < r) :
    addr r e z - k • basis r i = addr r (shift e i (-k)) z := by
  funext j
  by_cases a : i = j.val
  · have b : j.val ≠ r := by omega
    simp [addr,basis,shift,a,b,sub_eq_add_neg]
  · simp [addr,basis,shift,a]

theorem shift_last (e : Exp) (z k : ℤ) :
    addr r e z - k • basis r r = addr r e (z-k) := by
  funext j
  by_cases a : j.val = r
  · simp [addr,basis,a]
  · simp [addr,basis,a,Ne.symm a]

theorem mono_coeff (p : Poly r) (a u : E r) :
    (p * mono u) a = p (a-u) := by
  rw [mono, AddMonoidAlgebra.mul_single_apply, mul_one]

theorem power_coeff (p : Poly r) (k i : ℕ) (a : E r) :
    (p * X r i ^ k) a = p (a-(k:ℤ) • basis r i) := by
  rw [X, mono, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.mul_single_apply,
    mul_one, natCast_zsmul]

theorem add_coeff (p q : Poly r) (a : E r) : (p+q) a = p a + q a := rfl
theorem sub_coeff (p q : Poly r) (a : E r) : (p-q) a = p a - q a := rfl

theorem ratio_coeff (p : Poly r) (i j : ℕ) (e : Exp) (z : ℤ) (hi : i < r) :
    (p * ratio r (i,j)) (addr r e z) =
      p (addr r e z) - p (addr r (shift e i 1) z - (1:ℤ) • basis r j) := by
  have a := shift_front e z (-1) hi
  rw [neg_neg] at a
  rw [ratio,mul_sub,mul_one,sub_coeff,mono_coeff,← a]
  simp only [neg_smul,one_smul,sub_neg_eq_add,sub_sub_eq_add_sub]

def Front (p : Poly r) (a : Coeff) :=
  ∀ e z, p (addr r e z) = if z = 0 then a e else 0

def Rep (p : Poly r) (a : Series) :=
  ∀ e z, p (addr r e z) = if z < 0 then 0 else a z.toNat e

theorem origin (r : ℕ) : Front (1 : Poly r) (delta r) := by
  classical
  intro e z
  have h : (0 : E r) = addr r e z ↔ z = 0 ∧ ∀ i < r, e i = 0 := by
    constructor
    · intro a
      refine ⟨?_,fun i hi => ?_⟩
      · simpa [addr] using (congrFun a (Fin.last r)).symm
      · simpa [addr,ne_of_lt hi] using (congrFun a ⟨i,by omega⟩).symm
    · rintro ⟨hz,hq⟩
      funext i
      by_cases a : i.val = r
      · simp [addr,a,hz]
      · simp [addr,a,hq i.val (by omega)]
  rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply]
  simp only [delta,List.all_eq_true,List.mem_range,beq_iff_eq]
  by_cases hz : z = 0
  · by_cases he : ∀ i < r, e i = 0
    · rw [if_pos (h.mpr ⟨hz,he⟩),if_pos hz,if_pos he]
    · rw [if_neg (fun x => he (h.mp x).2),if_pos hz,if_neg he]
  · rw [if_neg (fun x => hz (h.mp x).1),if_neg hz]

theorem front_step {p : Poly r} {a : Coeff} (hp : Front p a) {i j : ℕ}
    (hi : i < r) (hj : j < r) : Front (p * ratio r (i,j)) (step a (i,j)) := by
  intro e z
  rw [ratio_coeff p i j e z hi,shift_front _ _ _ hj,hp,hp]
  by_cases hz : z = 0 <;> simp [hz,step,weylPair]

theorem front_list {p : Poly r} {a : Coeff} (hp : Front p a) (xs : List Pair)
    (h : ∀ q ∈ xs, q ∈ roots r) :
    Front (p * (xs.map (ratio r)).prod) (act xs a) := by
  induction xs generalizing p a with
  | nil => simpa [act] using hp
  | cons q xs ih =>
    obtain ⟨i,j⟩ := q
    have hj := (roots_spec r i j).mp (h (i,j) List.mem_cons_self)
    rw [List.map_cons,List.prod_cons,← mul_assoc]
    exact ih (front_step hp (lt_trans hj.1 hj.2) hj.2) (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem start_rep (r : ℕ) : Rep (((roots r).map (ratio r)).prod) (start r) := by
  have h := front_list (origin r) (roots r) (fun _ x => x)
  rw [one_mul,← act_inside] at h
  intro e z
  rw [h,start]
  split_ifs <;> first | rfl | omega

theorem front_power {p : Poly r} {a : Series} (h : Rep p a)
    (k : ℕ) (e : Exp) (z : ℤ) (xs : List ℕ) (hx : ∀ i ∈ xs, i < r) :
    (p * (xs.map (fun i => X r i ^ k)).sum) (addr r e z) =
      if z < 0 then 0 else
        (xs.map (fun i => a z.toNat (shift e i (-(k:ℤ))))).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,mul_add,add_coeff,power_coeff,
      shift_front _ _ _ (hx i List.mem_cons_self),h,
      ih (fun j a => hx j (List.mem_cons_of_mem _ a)),List.map_cons,List.sum_cons]
    split <;> simp

theorem rep_power {p : Poly r} {a : Series} (h : Rep p a) (k : ℕ) :
    Rep (p * powers r k) (fullPower r k a) := by
  intro e z
  rw [powers,List.range_succ,List.map_append,List.sum_append,mul_add,add_coeff,
    front_power h k e z _ (fun _ h => List.mem_range.mp h)]
  simp only [List.map_singleton,List.sum_singleton,power_coeff,shift_last,fullPower,power]
  rw [h e (z-(k:ℤ))]
  by_cases hz : z < 0
  · rw [if_pos hz,if_pos (by omega : z - (k : ℤ) < 0),if_pos hz,add_zero]
  rw [if_neg hz,if_neg hz]
  by_cases hk : k ≤ z.toNat
  · rw [if_pos hk,if_neg (by omega : ¬ z - (k:ℤ) < 0),show (z-(k:ℤ)).toNat = z.toNat-k by omega]
    rfl
  · rw [if_neg hk,if_pos (by omega : z - (k:ℤ) < 0)]
    rfl

theorem rep_many {p : Poly r} {a : Series} (h : Rep p a) (k m : ℕ) :
    Rep (p * powers r k ^ m) (iterate (fullPower r k) a m) := by
  induction m with
  | zero => simpa [iterate] using h
  | succ m ih =>
    rw [pow_succ,← mul_assoc,iterate]
    exact rep_power ih k

def cycles (r : ℕ) (f : ℕ → ℕ) (m : ℕ) : Poly r :=
  ((List.range m).map (fun i => powers r (i+2) ^ f (i+2))).prod

theorem rep_higher (r : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    Rep (((roots r).map (ratio r)).prod * cycles r f m) (higher r f m) := by
  induction m with
  | zero => simpa [cycles,higher] using start_rep r
  | succ m ih =>
    rw [higher,cycles,List.range_succ,List.map_append,List.prod_append,
        List.map_singleton,List.prod_singleton,← mul_assoc]
    exact rep_many ih _ _

theorem rep_outer {p : Poly r} {a : Series} (hp : Rep p a) (m : ℕ) (hm : m ≤ r) :
    Rep (p * ((List.range m).map (fun i => ratio r (i,r))).prod) (outer a m) := by
  induction m with
  | zero => simpa [outer] using hp
  | succ m ih =>
    have h := ih (by omega)
    rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,
        List.prod_singleton,← mul_assoc]
    intro e z
    rw [ratio_coeff _ _ _ _ _ (by omega),shift_last,h,h,outer]
    by_cases hz : z < 0
    · simp [hz,show z-1 < 0 by omega]
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp only [if_neg hz,if_neg (by omega : ¬ z-1 < 0),
        if_neg (by omega : z.toNat ≠ 0),show (z-1).toNat = z.toNat-1 by omega]

def cycleProduct (r n : ℕ) (f : ℕ → ℕ) := cycles r f (n-1) * powers r 1 ^ f 1

def normalisedV (r : ℕ) := ((roots (r+1)).map (ratio r)).prod

theorem rep_full (r n : ℕ) (f : ℕ → ℕ) :
    Rep (normalisedV r * cycleProduct r n f)
      (outer (iterate (fullPower r 1) (higher r f (n-1)) (f 1)) r) := by
  have h := rep_outer (rep_many (rep_higher r f (n-1)) 1 (f 1)) r le_rfl
  have e : roots (r+1) = roots r ++ column r := by simp [roots,List.range_succ]
  rw [normalisedV,e,List.map_append,List.prod_append,column,List.map_map,cycleProduct]
  convert h using 1
  simp only [Function.comp_def]
  ring

theorem value_laurent (row : List ℕ) (n : ℕ) (f : ℕ → ℕ) :
    let r := row.length - 1
    value n row f = (normalisedV r * cycleProduct r n f)
       (addr r (target row) (row.getLast?.getD 0)) := by
  intro r
  rw [rep_full,if_neg (by omega : ¬ ((row.getLast?.getD 0 : ℕ):ℤ) < 0)]
  simp [value,r]

def stairs (r : ℕ) (xs : List Pair) : E r := (xs.map (fun p => basis r p.1)).sum

theorem stairs_col (r m : ℕ) (i : Fin (r+1)) :
    (stairs r (column m)) i = if i.val < m then 1 else 0 := by
  induction m with
  | zero => simp [stairs,column]
  | succ m ih =>
    simp only [stairs,column,List.map_map,Function.comp_def] at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Pi.add_apply,ih]
    unfold basis
    split_ifs <;> omega

theorem stairs_eq (r m : ℕ) (i : Fin (r+1)) :
    (stairs r (roots m)) i = ((m-1-i.val:ℕ):ℤ) := by
  induction m with
  | zero => simp [stairs,roots]
  | succ m ih =>
    have e : roots (m+1) = roots m ++ column m := by simp [roots,List.range_succ]
    have c := stairs_col r m i
    unfold stairs at ih c ⊢
    rw [e,List.map_append,List.sum_append,Pi.add_apply,ih,c]
    split <;> omega

theorem mono_mul (x y : E r) : mono x * mono y = mono (x+y) := by
  rw [mono,mono,mono,AddMonoidAlgebra.single_mul_single,one_mul]

theorem alt (r : ℕ) (xs : List Pair) :
    (xs.map (fun p => X r p.1 - X r p.2)).prod =
      mono (stairs r xs) * (xs.map (ratio r)).prod := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one,stairs,List.sum_nil]
    exact AddMonoidAlgebra.one_def
  | cons p xs ih =>
    have h : X r p.1 - X r p.2 = mono (basis r p.1) * ratio r p := by
      rw [ratio,mul_sub,mul_one,mono_mul,add_comm (basis r p.1),sub_add_cancel]
      rfl
    rw [List.map_cons,List.prod_cons,h,ih,List.map_cons,List.prod_cons,
      show stairs r (p::xs) = basis r p.1 + stairs r xs by simp [stairs],← mono_mul]
    ring

def vandermonde (r : ℕ) : Poly r :=
  ((roots (r+1)).map (fun p => X r p.1 - X r p.2)).prod

theorem vandermonde_eq (r : ℕ) :
    vandermonde r = mono (fun i : Fin (r+1) => ((r - i.val : ℕ) : ℤ)) * normalisedV r := by
  have e : stairs r (roots (r+1)) = (fun i : Fin (r+1) => ((r - i.val : ℕ) : ℤ)) := by
    funext i
    exact stairs_eq r (r+1) i
  rw [vandermonde,alt,e,normalisedV]

/-- The ordinary alternating-product coefficient, with one variable per
    row and the descending staircase added to the target powers. -/
def exponent (row : List ℕ) : E (row.length-1) :=
  fun i => target row i.val + ((row.length-1-i.val : ℕ):ℤ)

theorem value_frobenius (row : List ℕ) (n : ℕ) (f : ℕ → ℕ) :
    let r := row.length - 1
    value n row f = (vandermonde r * cycleProduct r n f) (exponent row) := by
  intro r
  have e : exponent row - (fun i : Fin (r+1) => ((r-i.val:ℕ):ℤ)) =
      addr r (target row) (row.getLast?.getD 0) := by
    funext i
    simp only [exponent,Pi.sub_apply,addr,r,add_sub_cancel_right]
    by_cases h : i.val = row.length - 1
    · rw [if_pos h,h,List.getLast?_eq_getElem?]
      rfl
    · rw [if_neg h]
  rw [vandermonde_eq,mul_comm (mono _),mul_assoc,mul_comm (mono _),← mul_assoc,
    mono_coeff,e]
  exact value_laurent row n f

/-- All positive cycle lengths 1 through n, in increasing order. -/
def allCycles (r n : ℕ) (f : ℕ → ℕ) : Poly r :=
  ((List.range n).map (fun i => powers r (i+1) ^ f (i+1))).prod

theorem cycles_eq (r n : ℕ) (f : ℕ → ℕ) :
    cycleProduct r (n+1) f = allCycles r (n+1) f := by
  induction n with
  | zero => simp [cycleProduct,cycles,allCycles,show List.range 1 = [0] by rfl]
  | succ n ih =>
    unfold cycleProduct cycles allCycles at ih ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [List.range_succ (n:=n+1), List.map_append, List.prod_append,
      List.map_singleton,List.prod_singleton,← ih]
    rw [List.range_succ (n:=n), List.map_append,List.prod_append,
      List.map_singleton,List.prod_singleton]
    ring

theorem direct (row : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) :
    let r := row.length - 1
    value n row f =
      (((roots (r+1)).map (fun p => X r p.1 - X r p.2)).prod *
       ((List.range n).map (fun i =>
         ((List.range (r+1)).map (fun j => X r j ^ (i+1))).sum ^ f (i+1))).prod) (exponent row) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro r
  have z := value_frobenius row (m+1) f
  dsimp only at z
  rw [cycles_eq] at z
  exact z

#print axioms direct
#print axioms value_laurent
#print axioms vandermonde_eq
#print axioms value_frobenius

end OPAC038.FrobeniusPoly
