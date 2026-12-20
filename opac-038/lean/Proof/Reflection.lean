import Character
import Count

/-! Adjacent affine reflection for the actual Laurent coefficients.
The proof permutes all non-distinguished positive roots and treats the
one reversed root separately. No character identity is assumed. -/
namespace OPAC038.Reflection
open Character

def swap (q i : Nat) : Nat := if i=q then q+1 else if i=q+1 then q else i
def perm (q : Nat) (e : Exp) : Exp := fun i => e (swap q i)
def bump (e : Exp) (i j : Nat) : Exp := shift (shift e i 1) j (-1)
def reflect (q : Nat) (e : Exp) : Exp := perm q (bump e q (q+1))
def Anti (q : Nat) (a : Coeff) : Prop := ∀ e, a (reflect q e) = -a e

@[simp] theorem twice (q i : Nat) : swap q (swap q i) = i := by
  unfold swap
  repeat' (first | split | omega)

theorem inj (q i j : Nat) : swap q i = swap q j ↔ i=j := by
  constructor
  · intro h
    have u := congrArg (swap q) h
    simpa using u
  · exact congrArg _

@[simp] theorem perm_twice (q : Nat) (e : Exp) : perm q (perm q e) = e := by
  funext i; simp [perm]

theorem swap_lt (q r i : Nat) (h : q+1 < r) (hi : i < r) : swap q i < r := by
  unfold swap
  split <;> first | omega | split <;> omega

theorem swap_shift (q : Nat) (e : Exp) (i : Nat) (k : Int) :
    shift (perm q e) (swap q i) k = perm q (shift e i k) := by
  funext j
  have h : swap q i = j ↔ i=swap q j := by
    have a := inj q i (swap q j)
    rw [twice] at a
    exact a
  simp [perm,shift,h]

theorem shifts (e : Exp) (i j : Nat) (a b : Int) :
    shift (shift e i a) j b = shift (shift e j b) i a := by
  funext k
  unfold shift
  by_cases h : i=k <;> by_cases g : j=k <;> simp [h,g] <;> omega

theorem bump_shift (e : Exp) (i j k : Nat) (a : Int) :
    bump (shift e k a) i j = shift (bump e i j) k a := by
  unfold bump
  rw [shifts e k i, shifts _ k j]

theorem bump_comm (e : Exp) (i j k l : Nat) :
    bump (bump e i j) k l = bump (bump e k l) i j := by
  change bump (shift (shift e i 1) j (-1)) k l = _
  rw [bump_shift,bump_shift]
  rfl

theorem reflect_shift (q : Nat) (e : Exp) (i : Nat) (k : Int) :
    shift (reflect q e) (swap q i) k = reflect q (shift e i k) := by
  rw [reflect, swap_shift, reflect, bump_shift]

private theorem perm_of_mem {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons b bs => have := (h b).mpr (by simp); contradiction
  | cons a xs ih =>
    have ha := (h a).mp (by simp)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hx
    refine List.Perm.trans (.cons a (ih nd (hy.erase a) ?_)) (List.perm_cons_erase ha).symm
    intro b
    rw [hy.mem_erase_iff, ← h, List.mem_cons]
    by_cases he : b=a
    · subst b; simp [ne]
    · simp [he]

theorem permute {α : Type} [DecidableEq α] (f : α → α) (xs : List α)
    (hx : xs.Nodup) (inv : ∀ a, f (f a) = a)
    (h : ∀ a, a ∈ xs → f a ∈ xs) : (xs.map f).Perm xs := by
  apply perm_of_mem _ hx
  · intro a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact h b hb
    · intro ha
      exact List.mem_map.mpr ⟨f a,h a ha,inv a⟩
  · apply Singletons.mapND _ _ hx
    intro x _ y _ eq
    rw [← inv x, ← inv y, eq]

theorem swap_range (q r : Nat) (hr : q+1<r) :
    ((List.range r).map (swap q)).Perm (List.range r) := by
  apply permute _ _ List.nodup_range (twice q)
  intro i hi
  exact List.mem_range.mpr (swap_lt q r i hr (List.mem_range.mp hi))

theorem sum_eq {α : Type} {xs ys : List α} (f : α → Int) (h : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem sum_neg {α : Type} (f : α → Int) (xs : List α) :
    (xs.map (fun i => -f i)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem power_anti (q r : Nat) (k : Int) (hr : q+1 < r) {a : Coeff}
    (h : Anti q a) : Anti q (power r k a) := by
  intro e
  unfold power
  rw [← sum_eq (fun i => a (shift (reflect q e) i (-k))) (swap_range q r hr),
    List.map_map]
  unfold Anti at h
  simp only [Function.comp_def, reflect_shift, h]
  exact sum_neg _ _

abbrev Pair := Nat × Nat
def column (j : Nat) := (List.range j).map fun i => (i,j)
def roots (r : Nat) := (List.range r).flatMap column
def step (a : Coeff) (p : Pair) := weylPair p.1 p.2 a
def act (xs : List Pair) (a : Coeff) := xs.foldl step a
def swapPair (q : Nat) (p : Pair) : Pair := (swap q p.1, swap q p.2)

theorem roots_spec (r i j : Nat) : (i,j) ∈ roots r ↔ i<j ∧ j<r := by
  simp [roots,column,List.mem_flatMap]
  constructor
  · rintro ⟨b,hb,a,ha,hab⟩
    simp_all
  · intro h
    exact ⟨j,h.2,i,h.1,rfl,rfl⟩

theorem roots_nd (r : Nat) : (roots r).Nodup := by
  induction r with
  | zero => simp [roots]
  | succ r ih =>
    have e : roots (r+1) = roots r ++ column r := by simp [roots,List.range_succ]
    rw [e]
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨ih,Singletons.mapND (fun i => (i,r)) _ List.nodup_range ?_,?_⟩
    · intro a _ b _ h
      exact congrArg Prod.fst h
    · intro a ha b hb he
      subst a
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      have := (roots_spec _ _ _).mp ha
      omega

theorem roots_swap (r q : Nat) (hr : q+1<r) :
    (((roots r).erase (q,q+1)).map (swapPair q)).Perm ((roots r).erase (q,q+1)) := by
  apply permute _ _ ((roots_nd r).erase _) (by intro a; simp [swapPair])
  rintro ⟨i,j⟩ hij
  rw [(roots_nd r).mem_erase_iff, roots_spec] at hij
  rw [(roots_nd r).mem_erase_iff]
  simp only [swapPair,roots_spec,Prod.mk.injEq] at *
  simp only [ne_eq, Prod.mk.injEq] at *
  unfold swap
  repeat' (first | split | omega)

theorem act_inside (r : Nat) : inside r = act (roots r) (delta r) := by
  have aux (xs : List Nat) (a : Coeff) :
      xs.foldl (fun b j => (List.range j).foldl (fun c i => weylPair i j c) b) a =
        (xs.flatMap column).foldl step a := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.flatMap_cons,List.foldl_append]
      simp [column,List.foldl_map,step]
  exact aux _ _

theorem act_perm {xs ys : List Pair} (h : xs.Perm ys) (a : Coeff) :
    act xs a = act ys a := by
  induction h generalizing a with
  | nil => rfl
  | cons x _ ih => exact ih (step a x)
  | swap x y zs =>
    change act zs (step (step a y) x) = act zs (step (step a x) y)
    apply congrArg (act zs)
    funext e
    change a e - a (bump e y.1 y.2) - (a (bump e x.1 x.2) - a (bump (bump e x.1 x.2) y.1 y.2)) =
      a e - a (bump e x.1 x.2) - (a (bump e y.1 y.2) - a (bump (bump e y.1 y.2) x.1 x.2))
    rw [bump_comm e x.1 x.2]
    omega
  | trans _ _ ih jh => exact (ih a).trans (jh a)


theorem covariant (q : Nat) (xs : List Pair) (a : Coeff) (e : Exp) :
    act (xs.map (swapPair q)) a (perm q e) = act xs (fun x => a (perm q x)) e := by
  induction xs generalizing a with
  | nil => rfl
  | cons p ps ih =>
    change act (ps.map _) (step a (swapPair q p)) _ = act ps (step _ p) e
    rw [ih]
    apply congrArg (fun b => act ps b e)
    funext x
    simp only [step, swapPair, weylPair, swap_shift]

theorem delta_perm (q r : Nat) (hr : q+1<r) :
    (fun e => delta r (perm q e)) = delta r := by
  funext e
  have h : (∀ i, i < r → e (swap q i) = 0) ↔ (∀ i, i < r → e i = 0) := by
    constructor
    · intro H i hi
      simpa using H (swap q i) (swap_lt _ _ _ hr hi)
    · intro H i hi
      exact H _ (swap_lt _ _ _ hr hi)
  simp only [delta,List.all_eq_true,beq_iff_eq,List.mem_range,perm,h]

theorem reflect_at (q : Nat) (e : Exp) (k : Nat) :
    reflect q e k = if k=q then e (q+1) - 1 else if k=q+1 then e q + 1 else e k := by
  by_cases h : k=q
  · subst k; simp [reflect,perm,bump,shift,swap]; omega
  · by_cases hh : k=q+1
    · subst k; simp [reflect,perm,bump,shift,swap]
    · simp [reflect,perm,bump,shift,swap,h,hh,Ne.symm h,Ne.symm hh]

theorem anti_root (q : Nat) (a : Coeff) (sym : ∀ e, a (perm q e) = a e) :
    Anti q (weylPair q (q+1) a) := by
  intro e
  have b : bump (reflect q e) q (q+1) = perm q e := by
    funext i
    by_cases h : i=q
    · subst i; simp [bump,shift,reflect_at,perm,swap]
    · by_cases h' : i=q+1
      · subst i; simp [bump,shift,reflect_at,perm,swap]; omega
      · simp [bump,shift,reflect_at,perm,swap,h,h',Ne.symm h,Ne.symm h']
  change a (reflect q e) - a (bump (reflect q e) q (q+1)) =
    -(a e - a (bump e q (q+1)))
  rw [b,reflect,sym,sym]
  omega

theorem inside_anti (q r : Nat) (hr : q+1 < r) : Anti q (inside r) := by
  let xs := (roots r).erase (q,q+1)
  have ps : (roots r).Perm ((q,q+1) :: xs) := by
    apply perm_of_mem (roots_nd r)
    · rw [List.nodup_cons]; constructor
      · intro h; exact ((roots_nd r).mem_erase_iff.mp h).1 rfl
      · exact (roots_nd r).erase _
    · intro x
      have hq := (roots_spec r q (q+1)).mpr ⟨by omega,hr⟩
      simp only [List.mem_cons,xs,(roots_nd r).mem_erase_iff]
      by_cases hx : x=(q,q+1) <;> simp [hx,hq]
  have pp : (roots r).Perm (xs ++ [(q,q+1)]) :=
    ps.trans (List.perm_append_comm (l₁ := [(q,q+1)]) (l₂ := xs))
  rw [act_inside,act_perm pp]
  simp only [act,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply anti_root
  intro e
  have he := covariant q xs (delta r) e
  rw [act_perm (roots_swap r q hr),delta_perm q r hr] at he
  exact he

theorem iterate_anti (q r : Nat) (k : Int) (hr : q+1 < r) {a : Coeff}
    (h : Anti q a) (m : Nat) : Anti q (iterate (power r k) a m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact power_anti q r k hr ih

theorem higher_anti (q r : Nat) (hr : q+1<r) (f : Nat → Nat) (m : Nat) :
    Anti q (higherBase r f m) := by
  induction m with
  | zero => exact inside_anti q r hr
  | succ m ih => exact iterate_anti q r _ hr ih _

theorem base_anti (n r : Nat) (f : Nat → Nat) (q : Nat) (hr : q+1<r) :
    Anti q (base n r f) :=
  iterate_anti q r 1 hr (higher_anti q r hr f (n-1)) (f 1-1)

theorem collision (q : Nat) {a : Coeff} (ha : Anti q a)
    (e : Exp) (h : e (q+1) = e q + 1) : a e = 0 := by
  have hfix : reflect q e = e := by
    funext i
    rw [reflect_at]
    split
    · subst i; omega
    · split
      · subst i; exact h.symm
      · rfl
  have he := ha e
  rw [hfix] at he
  omega

theorem reverse_tie (q : Nat) {a : Coeff} (ha : Anti q a)
    (e : Exp) (h : e q = e (q+1)) :
    a (bump e (q+1) q) = - a e := by
  have he : reflect q e = bump e (q+1) q := by
    funext i
    rw [reflect_at]
    by_cases hi : i=q
    · subst i; simp [bump,shift,h]; omega
    · by_cases hj : i=q+1
      · subst i; simp [bump,shift,h]
      · simp [bump,shift,hi,hj,Ne.symm hi,Ne.symm hj]
  rw [← he]
  exact ha e

end OPAC038.Reflection
