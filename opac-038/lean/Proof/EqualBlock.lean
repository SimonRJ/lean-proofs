import WindowLaw
import Peel

/-!
For a block of equal target exponents, include the reverse Weyl factors
inside that block. On an alternating coefficient function this multiplies
the answer by the block factorial. No division is used.
-/
namespace OPAC038.EqualBlock
open Character Reflection

def alternating (s t : Nat) (a : Coeff) :=
  ∀ q, s ≤ q → q+1 < t → Anti q a

def band (s j k : Nat) : List Pair :=
  (List.range k).map (fun i => (j,s+i))

theorem band_succ (s j k : Nat) :
    band s j (k+1) = band s j k ++ [(j,s+k)] := by
  simp [band,List.range_succ]

theorem band_step (s j k : Nat) (a : Coeff) (e : Exp) :
    act (band s j (k+1)) a e =
    act (band s j k) a e - act (band s j k) a (bump e j (s+k)) := by
  simp only [band_succ,act,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

theorem distant (s i j : Nat) (a : Coeff) (hs : s ≤ i) (hij : i<j)
    (ha : alternating s (j+1) a) (e : Exp)
    (u : e j + (i:Int) + 1 = e i + (j:Int)) :
    a (bump e j i) = -a e := by
  induction j generalizing e with
  | zero => omega
  | succ j ih =>
    by_cases h : i=j
    · subst i
      exact reverse_tie j (ha j hs (by omega)) _ (by omega)
    have less : i<j := by omega
    have sub : alternating s (j+1) a := fun q w v => ha q w (by omega)
    have v := ih less sub (reflect j e) (by
      rw [reflect_at,reflect_at]
      simp only [if_true,if_neg h, if_neg (by omega : i ≠ j+1)]
      omega)
    have g := ha j (by omega) (by omega)
    have t : reflect j (bump e (j+1) i) = bump (reflect j e) j i := by
      rw [bump,← reflect_shift, ← reflect_shift]
      simp only [swap, if_neg h,if_neg (by omega : i≠j+1),if_neg (by omega : j+1≠j),
        if_true,bump]
    rw [← t,g,g] at v
    omega

theorem step_anti (q : Nat) (xs : List Pair) (a : Coeff)
    (ha : Anti q a) (hp : (xs.map (swapPair q)).Perm xs) :
    Anti q (act xs a) := by
  have h (ps : List Pair) (x : Exp) :
      act (ps.map (swapPair q)) a (reflect q x) = -act ps a x := by
    suffices aux : ∀ zs : List Pair, ∀ e, act (zs.reverse.map (swapPair q)) a (reflect q e) = -act zs.reverse a e by
      simpa using aux ps.reverse x
    intro zs
    induction zs with
    | nil => exact ha
    | cons p tail ih =>
      intro x
      rw [List.reverse_cons]
      have add (zs : List Pair) (y : Exp) (p : Pair) :
          act (zs++[p]) a y = act zs a y - act zs a (bump y p.1 p.2) := by
        simp only [act,List.foldl_append,List.foldl_cons,List.foldl_nil]; rfl
      rw [List.map_append,List.map_singleton,add,add]
      simp only [swapPair,bump,reflect_shift,ih]
      omega
  intro x
  have y := h xs x
  rw [act_perm hp] at y
  exact y

theorem invariant (s j k q : Nat) (hs : s≤q) (hq : q+1<s+k) (hj : s+k≤j) :
    ((band s j k).map (swapPair q)).Perm (band s j k) := by
  apply permute _ _ _ (by intro p; simp [swapPair])
  · intro p h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hi
    have eq : swap q j=j := by unfold swap; split <;> first | omega | split <;> omega
    have bound : s ≤ swap q (s+i) ∧ swap q (s+i)<s+k := by
      unfold swap; split <;> first | omega | split <;> omega
    apply List.mem_map.mpr
    exact ⟨swap q (s+i)-s,List.mem_range.mpr (by omega),
      by simp only [swapPair,eq,Prod.mk.injEq]; exact ⟨trivial, by omega⟩⟩
  · apply Singletons.mapND _ _ List.nodup_range
    intro i _ k _ e
    simp at e; omega

theorem before_gap (s j k : Nat) (a : Coeff) (ha : alternating s (j+1) a)
    (h : s+k<j) (e : Exp) (same : ∀ i, s≤i → i≤s+k → e i=e s) :
    act (band s j k) a e = a e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [band_step, ih (by omega) (fun i l u => same i l (by omega))]
    have h0 : act (band s j k) a (bump e j (s+k))=0 := by
      have help (i : Nat) (hi : i≤k) (x : Exp)
          (tie : x (s+k+1)=x (s+k)+1) :
          act (band s j i) a x=0 := by
        induction i generalizing x with
        | zero => exact collision (s+k) (ha (s+k) (by omega) (by omega)) x tie
        | succ i step =>
          rw [band_step,step (by omega) x tie,step (by omega)]
          · simp
          · simp only [bump,shift, if_neg (by omega : s+i≠s+k+1),
                if_neg (by omega : s+i≠s+k), if_neg (by omega : j≠s+k+1),
                if_neg (by omega : j≠s+k),tie]
      apply help _ (by omega)
      simp only [bump,shift,if_neg (by omega : s+k≠s+k+1),
            if_neg (by omega : j≠s+k+1),if_neg (by omega : j≠s+k),if_true]
      have t := same (s+k+1) (by omega) (by omega)
      have u := same (s+k) (by omega) (by omega)
      omega
    rw [h0,Int.sub_zero]

theorem spread (s j k : Nat) (a : Coeff) (ha : alternating s (j+1) a)
    (h : s+k≤j) (e : Exp) (v : Int)
    (same : ∀ i, s≤i → i<s+k → e i=v)
    (top : e j + (s:Int) + k = v+j) :
    act (band s j k) a e = ((k:Int)+1)*a e := by
  induction k generalizing e with
  | zero =>
    change a e = _; simp
  | succ k ih =>
    have ht : e (s+k)=v := same _ (by omega) (by omega)
    have z := distant s (s+k) j a (by omega) (by omega) ha e (by omega)
    have r : ∀ i, s≤i → i≤s+k → e i=e s := by
      intro i l u; rw [same i l (by omega),same s (by omega) (by omega)]
    rw [band_step,before_gap s j k a ha (by omega) e r,ih (by omega),z]
    · simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_neg]; omega
    · intro i lo hi
      simp only [bump,shift,if_neg (by omega : s+k≠i),if_neg (by omega : j≠i)]
      exact same i lo (by omega)
    · simp only [bump,shift,if_neg (by omega : s+k≠j),if_true]
      omega

def rootsBack (s : Nat) : Nat → List Pair
  | 0 => []
  | k+1 => band s (s+k) k ++ rootsBack s k

def flat (s k : Nat) (e : Exp) := ∀ i, s≤i → i<s+k → e i=e s

theorem factorial (s k : Nat) (a : Coeff) (ha : alternating s (s+k) a)
    (e : Exp) (same : flat s k e) :
    act (rootsBack s k) a e = (Peel.fac k:Int)*a e := by
  induction k generalizing a with
  | zero => simp [rootsBack,act,Peel.fac]
  | succ k ih =>
    have alt : alternating s (s+k) (act (band s (s+k) k) a) := by
      intro q h t
      exact step_anti _ _ _ (ha q h (by omega)) (invariant s (s+k) k q h t (by omega))
    have val := spread s (s+k) k a ha (by omega) e (e s)
      (fun i l u => same i l (by omega)) (by rw [same (s+k) (by omega) (by omega)]; omega)
    rw [rootsBack]
    simpa only [act,List.foldl_append,Peel.fac,Int.natCast_mul,Int.natCast_succ,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using
        (ih _ alt (fun i l u => same i l (by omega))).trans
        (congrArg (fun z => (Peel.fac k:Int)*z) val)

theorem roots_inside (s k : Nat) (p : Pair) (h : p ∈ rootsBack s k) :
    s ≤ p.2 ∧ p.2<p.1 ∧ p.1<s+k := by
  induction k with
  | zero => simp [rootsBack] at h
  | succ k ih =>
    rw [rootsBack,List.mem_append] at h
    rcases h with x|x
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp x
      have := List.mem_range.mp hi
      simp only; omega
    · have := ih x; omega

theorem outside (s k q : Nat) (h : s+k≤q) :
    (rootsBack s k).map (swapPair q) = rootsBack s k := by
  apply Eq.trans (b:=(rootsBack s k).map id)
  · apply List.map_congr_left
    rintro ⟨i,j⟩ v
    have a := roots_inside _ _ _ v
    simp only at a
    simp only [swapPair,swap,id_eq,if_neg (by omega : i≠q),
      if_neg (by omega : j≠q),if_neg (by omega : i≠q+1),if_neg (by omega : j≠q+1)]
  · simp

def reverseAll : Nat → List Nat → List Pair
  | _, [] => []
  | s, k::ks => rootsBack s k ++ reverseAll (s+k) ks

def matchesAt (e : Exp) : Nat → List Nat → Prop
  | _, [] => True
  | s, k::ks => flat s k e ∧ matchesAt e (s+k) ks

def mass : List Nat → Nat
  | [] => 1
  | k::ks => Peel.fac k * mass ks

theorem positive (ks : List Nat) : 0 < mass ks := by
  induction ks with
  | nil => exact Nat.zero_lt_one
  | cons k ks ih => exact Nat.mul_pos (Peel.fac_pos k) ih

theorem total (r s : Nat) (ks : List Nat) (e : Exp)
    (lim : s+ks.sum≤r) (same : matchesAt e s ks)
    (a : Coeff) (ha : alternating s r a) :
    act (reverseAll s ks) a e = (mass ks:Int)*a e := by
  induction ks generalizing s a with
  | nil => simp [reverseAll,act,mass]
  | cons k ks ih =>
    rw [List.sum_cons] at lim
    rw [matchesAt] at same
    have sub : alternating (s+k) r (act (rootsBack s k) a) := by
      intro q hx hy
      apply step_anti _ _ _ (ha q (by omega) hy)
      rw [outside s k q hx]
    have val := factorial s k a (fun i u v => ha i u (by omega)) e same.1
    have h := ih (s+k) (by omega) same.2 _ sub
    rw [val] at h
    simpa only [reverseAll,act,List.foldl_append,mass,Int.natCast_mul,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h

theorem paired (n : Nat) (row ks : List Nat) (f : Nat → Nat)
    (lim : ks.sum=WindowLaw.rank row) (same : matchesAt (target row) 0 ks) :
    let r := WindowLaw.rank row
    let a := base n r f
    let b := power r (-1) (power r 1 a)
    act (reverseAll 0 ks) a (target row)=(mass ks:Int)*WindowLaw.A n row f ∧
    act (reverseAll 0 ks) b (target row)=(mass ks:Int)*WindowLaw.B n row f := by
  let r := WindowLaw.rank row
  have ha : alternating 0 r (base n r f) := fun i _ h => base_anti n r f i h
  have hk : 0+ks.sum≤r := by unfold r; omega
  exact ⟨total r 0 ks _ hk same _ ha,total r 0 ks _ hk same _
    (fun i h u => power_anti _ _ _ u (power_anti _ _ _ u (ha i h u)))⟩

end OPAC038.EqualBlock
