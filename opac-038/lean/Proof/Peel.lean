import Corners

/-! The minimum-cycle peeling rule. At the last of r+1 variables
the Weyl product has degree at most r and no negative powers. If every
cycle length is larger, a target of exactly the minimum length forces
one cycle and the constant Weyl term in that variable. -/
namespace OPAC038.Peel
open Character Reflection

def ext (r : Nat) (a : Coeff) (e : Exp) : Int :=
  if e r = 0 then a e else 0

def push (r k : Nat) (a : Coeff) := (List.range k).foldl (fun b i => weylPair i r b) a

def bounded (r k : Nat) (a : Coeff) : Prop :=
  ∀ e, e r < 0 ∨ e r > (k:Int) → a e = 0

def localAt (r : Nat) (a : Coeff) : Prop :=
  ∀ e d, (∀ i, i < r → e i = d i) → a e = a d

theorem delta_ext (r : Nat) : delta (r+1) = ext r (delta r) := by
  funext e
  simp only [delta,ext,List.range_succ,List.all_append,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_eq_true,beq_iff_eq]
  by_cases h : e r = 0 <;> simp [h]

theorem extend_step (r : Nat) (p : Pair) (hp : p.1<r ∧ p.2<r) (a : Coeff) :
    step (ext r a) p = ext r (step a p) := by
  funext e
  simp only [step,weylPair,ext]
  by_cases h : e r = 0 <;> simp [shift,Nat.ne_of_lt hp.1,Nat.ne_of_lt hp.2,h]

theorem extend_act (r : Nat) (xs : List Pair)
    (hxs : ∀ p ∈ xs, p.1<r ∧ p.2<r) (a : Coeff) :
    act xs (ext r a) = ext r (act xs a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih =>
    change act xs (step (ext r a) p) = ext r (act xs (step a p))
    rw [extend_step _ _ (hxs _ (by simp))]
    exact ih (fun p hp => hxs p (by simp [hp])) _

theorem inside_step (r : Nat) :
    inside (r+1) = push r r (ext r (inside r)) := by
  rw [act_inside,act_inside]
  have e : roots (r+1) = roots r ++ column r := by simp [roots,List.range_succ]
  rw [e,delta_ext]
  have hxs : ∀ p ∈ roots r, p.1<r ∧ p.2<r := by
    rintro ⟨i,j⟩ h
    have := (roots_spec _ _ _).mp h
    simp; omega
  rw [← extend_act _ _ hxs]
  simp only [act, List.foldl_append,column,List.foldl_map,step,push]

theorem push_spec (r k : Nat) (hk : k≤r) (a : Coeff) :
    bounded r k (push r k (ext r a)) ∧
    ∀ e, e r = 0 → push r k (ext r a) e = a e := by
  induction k with
  | zero =>
    constructor
    · intro e he
      change ext r a e = 0
      exact if_neg (by omega)
    · intro e he
      exact if_pos he
  | succ k ih =>
    have eq : push r (k+1) (ext r a) = weylPair k r (push r k (ext r a)) := by
      simp [push,List.range_succ]
    rw [eq]
    obtain ⟨h,c⟩ := ih (by omega)
    have u (e : Exp) : shift (shift e k 1) r (-1) r = e r + -1 := by
      simp [shift,show k≠r by omega]
    constructor
    · intro e he
      rw [weylPair,h e (by omega),h _ (by rw [u]; omega)]
      rfl
    · intro e he
      rw [weylPair, c e he, h _ (by rw [u]; omega),Int.sub_zero]

theorem inside_bounds (r : Nat) : bounded r r (inside (r+1)) ∧
    ∀ e, e r = 0 → inside (r+1) e = inside r e := by
  rw [inside_step]
  exact push_spec _ _ (Nat.le_refl _) _

theorem delta_local (r : Nat) : localAt r (delta r) := by
  intro e d he
  simp only [delta,List.all_eq_true,beq_iff_eq,List.mem_range]
  have h : (∀ i, i<r → e i=0) ↔ (∀ i, i<r → d i=0) := by
    constructor <;> intro z i hi <;> specialize he i hi <;> specialize z i hi <;> omega
  simp only [h]

theorem shift_local {r : Nat} {e d : Exp} (he : ∀ i, i<r → e i=d i)
    (i : Nat) (t : Int) : ∀ j, j<r → shift e i t j = shift d i t j := by
  intro j hj
  simp [shift, he j hj]

theorem act_local (r : Nat) (xs : List Pair) {a : Coeff} (h : localAt r a) :
    localAt r (act xs a) := by
  induction xs generalizing a with
  | nil => exact h
  | cons p xs ih =>
    apply ih (a := step a p)
    intro e d he
    rw [step,weylPair,weylPair,h e d he,h _ _ (shift_local (shift_local he _ _) _ _)]

theorem power_local (r : Nat) (k : Int) {a : Coeff} (ha : localAt r a) :
    localAt r (power r k a) := by
  intro e d he
  unfold power
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact ha _ _ (shift_local he _ _)

def word (r : Nat) : List Nat → Coeff
  | [] => inside r
  | k::ks => power r (Int.ofNat k) (word r ks)

theorem word_local (r : Nat) (ks : List Nat) : localAt r (word r ks) := by
  induction ks with
  | nil => rw [word,act_inside]; exact act_local _ _ (delta_local _)
  | cons k ks ih => exact power_local _ _ ih

theorem sum_zero (r : Nat) (f : Nat → Int) (h : ∀ i, i<r → f i=0) :
    ((List.range r).map f).sum = 0 := by
  have hz : ∀ l : List Nat, (∀ i ∈ l, f i=0) → (l.map f).sum = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro hl
      rw [List.map_cons,List.sum_cons,hl x (by simp),ih (fun i hi => hl i (by simp [hi]))]
      rfl
  exact hz _ (fun i hi => h i (List.mem_range.mp hi))

theorem outside (r m : Nat) (ks : List Nat) (hks : ∀ k ∈ ks, m ≤ k)
    (e : Exp) (he : e r < 0 ∨ ((r:Int)<e r ∧ e r < (m:Int))) :
    word (r+1) ks e = 0 := by
  induction ks generalizing e with
  | nil => exact (inside_bounds r).1 e (by omega)
  | cons k ks ih =>
    rw [word,power]
    apply sum_zero
    intro i hi
    apply ih (fun k hk => hks k (by simp [hk]))
    have hm := hks k (by simp)
    by_cases a : i=r <;> simp only [shift,Int.ofNat_eq_coe] <;> split <;> omega

theorem power_step (r : Nat) (k : Int) (a : Coeff) (e : Exp) :
    power (r+1) k a e = power r k a e + a (shift e r (-k)) := by
  unfold power
  rw [List.range_succ,List.map_append,List.map_cons,List.map_nil]
  generalize List.map _ (List.range r) = l
  induction l with
  | nil => simp
  | cons y l ih => simp [ih,Int.add_assoc]

theorem no_last (r : Nat) (ks : List Nat) (hks : ∀ k ∈ ks, 0<k)
    (e : Exp) (he : e r = 0) : word (r+1) ks e = word r ks e := by
  induction ks generalizing e with
  | nil => exact (inside_bounds r).2 e he
  | cons k ks ih =>
    have hk := hks k (by simp)
    have ht : ∀ j ∈ ks, 0<j := fun j h => hks j (by simp [h])
    rw [word,word, power_step, outside r 0 ks (fun _ _ => Nat.zero_le _) _
      (by left; simp [shift,he,hk]),Int.add_zero]
    unfold power
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact ih ht _ (by simp [shift,Nat.ne_of_lt (List.mem_range.mp hi),he])


theorem power_scale (r : Nat) (k c : Int) (a b : Coeff) (e : Exp)
    (h : ∀ i, i < r → a (shift e i (-k)) = c * b (shift e i (-k))) :
    power r k a e = c * power r k b e := by
  have eq (l : List Nat) (hl : ∀ i ∈ l, i<r) :
      (l.map (fun i => a (shift e i (-k)))).sum =
        c * (l.map (fun i => b (shift e i (-k)))).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,h _ (hl _ (by simp)),
        ih (fun j hj => hl j (by simp [hj])), Int.mul_add]
  exact eq _ (fun _ hi => List.mem_range.mp hi)

theorem peel_equal (r k m : Nat) (hk : r<k) (e : Exp) (he : e r = (k:Int)) :
    word (r+1) (List.replicate (m+1) k) e =
    ((m+1:Nat) : Int) * word r (List.replicate m k) e := by
  have drop (j : Nat) :
      word (r+1) (List.replicate j k) (shift e r (-Int.ofNat k)) =
      word r (List.replicate j k) e := by
    rw [no_last]
    · exact word_local r _ _ _ (by intro i hi; simp [shift, Nat.ne_of_lt hi |>.symm])
    · intro a ha; have := (List.mem_replicate.mp ha).2; omega
    · simp [shift,he]; omega
  induction m generalizing e with
  | zero =>
    rw [List.replicate_succ,word,power_step,drop 0]
    have zz : power r (Int.ofNat k) (word (r+1) []) e = 0 := by
      apply sum_zero
      intro i hi
      apply (inside_bounds r).1
      right
      simp only [shift, if_neg (Nat.ne_of_lt hi), he]
      omega
    rw [List.replicate_zero,zz]; simp
  | succ m ih =>
    rw [List.replicate_succ,word,power_step,drop (m+1)]
    have mid : power r (Int.ofNat k) (word (r+1) (List.replicate (m+1) k)) e =
        ((m+1 : Nat):Int) * power r (Int.ofNat k) (word r (List.replicate m k)) e := by
      apply power_scale
      intro i hi
      apply ih
      · simp [shift,Nat.ne_of_lt hi,he]
      · intro j
        rw [no_last]
        · apply word_local
          intro l hl; simp [shift,Ne.symm (Nat.ne_of_lt hl)]
        · intro a ha; have := (List.mem_replicate.mp ha).2; omega
        · simp [shift, Nat.ne_of_lt hi, he]; omega
    rw [mid,List.replicate_succ,word]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]

theorem peel (r k m : Nat) (hk : r<k) (xs : List Nat)
    (hx : ∀ j ∈ xs, k<j) (e : Exp) (he : e r = (k:Int)) :
    word (r+1) (xs ++ List.replicate (m+1) k) e =
      ((m+1 : Nat):Int) * word r (xs ++ List.replicate m k) e := by
  induction xs generalizing e with
  | nil => exact peel_equal _ _ _ hk e he
  | cons j xs ih =>
    have hj := hx j (by simp)
    have hl : ∀ b ∈ xs, k<b := fun b hb => hx b (by simp [hb])
    rw [List.cons_append, List.cons_append, word, power_step]
    have empty : word (r+1) (xs ++ List.replicate (m+1) k) (shift e r (-Int.ofNat j)) = 0 :=
      outside _ 0 _ (fun _ _ => Nat.zero_le _) _ (by left; simp [shift,he]; omega)
    rw [empty,Int.add_zero,word]
    apply power_scale
    intro i hi
    exact ih hl _ (by simp [shift,Nat.ne_of_lt hi,he])

def fac : Nat → Nat
  | 0 => 1
  | m+1 => (m+1)*fac m

theorem fac_pos (m : Nat) : 0 < fac m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (by omega) ih

theorem rectangle (r k : Nat) (hk : r ≤ k) (e : Exp)
    (he : ∀ i, i<r → e i = (k:Int)) :
    word r (List.replicate r k) e = (fac r : Int) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [peel_equal r k r hk e (he _ (by omega)),ih (by omega)
      (fun i hi => he i (by omega)), fac, Int.natCast_mul]

theorem prepend (r k m : Nat) (xs : List Nat) :
    word r (List.replicate m k ++ xs) = iterate (power r (Int.ofNat k)) (word r xs) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.cons_append,word,ih,iterate]

end OPAC038.Peel
