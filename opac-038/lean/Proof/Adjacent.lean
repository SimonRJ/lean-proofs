import Reduction

/-! Quadratic comparison of character values at adjacent degrees.
The sign of a row's total selects between the original and extended shapes. -/

namespace OPAC038.Adjacent
open Singletons Character Reduction
abbrev Col := Nat → Nat

theorem square (u : Int) : 0 ≤ u*u := by
  by_cases h : 0 ≤ u
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem young (u v : Int) : u*v+u*v ≤ u*u+v*v := by
  have h := square (u-v)
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm v u] at h
  omega

def cost (b m d : Int) := b*(m*m) + (b*d)*(b*d)

theorem each (b t m d : Int) (p : Bool) (hb : 1 ≤ b)
    (hf : p=false → t*m ≤ t*d ∨ t*m ≤ t*(-d)) :
    b*(t*m+t*m) ≤ cost b m d + t*t + (if p then (b-1)*(t*t) else 0) := by
  have u := Int.mul_nonneg (show 0 ≤ b by omega) (square m)
  unfold cost
  cases p with
  | true =>
    have a := Int.mul_le_mul_of_nonneg_left (young t m) (show 0 ≤ b by omega)
    rw [Int.mul_add b (t*t) (m*m)] at a
    have q := square (b*d)
    simp only [if_true, Int.sub_mul,Int.one_mul]
    omega
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have aux (w : Int) (h : t*m ≤ t*w) : b*(t*m+t*m) ≤ t*t+(b*w)*(b*w) := by
      have k := Int.mul_le_mul_of_nonneg_left (Int.add_le_add h h) (show 0 ≤ b by omega)
      rw [Int.mul_add b (t*w) (t*w),Int.mul_left_comm b t w] at k
      exact Int.le_trans k (young _ _)
    rcases hf rfl with e|e
    · have a := aux d e
      omega
    · have a := aux (-d) e
      rw [Int.mul_neg,Int.neg_mul,Int.mul_neg,Int.neg_neg] at a
      omega

theorem collect (b t : Int) (m d : Col → Int) (p : Col → Bool) (hb : 1≤b)
    (hf : ∀ i, p i=false → t*m i ≤ t*d i ∨ t*m i ≤ t*(-d i)) (l : List Col) :
    b * (t*(l.map m).sum+t*(l.map m).sum) ≤
      (l.map (fun i => cost b (m i) (d i))).sum +
      ((l.length:Int)+(b-1)*((l.filter p).length:Int))*(t*t) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := each b t (m i) (d i) (p i) hb (hf i)
    simp only [List.map_cons, List.length_cons, Int.ofNat_succ, List.sum_cons]
    cases he : p i <;>
      simp only [List.filter_cons, he, Bool.false_eq_true, if_true, if_false,
        List.length_cons, Int.ofNat_succ, Int.add_mul, Int.mul_add,
        Int.one_mul, Int.mul_one] at a ih ⊢ <;> omega

theorem padded (b s : Int) (m d : Col → Int) (p : Col → Bool)
    (hb : 1≤b) (l : List Col) (hs : (l.filter p).length ≤ s)
    (c : Int) (hc : c=l.length+(b-1)*s) (hc0 : 0<c)
    (hf : ∀ i, p i=false →
      (l.map m).sum*m i ≤ (l.map m).sum*d i ∨
      (l.map m).sum*m i ≤ (l.map m).sum*(-d i)) :
    b*(l.map m).sum*(l.map m).sum ≤
      c*(l.map (fun i => m i*m i + b*(d i*d i))).sum := by
  let z := (l.map m).sum
  have k := Int.mul_le_mul_of_nonneg_left hs (show 0≤b-1 by omega)
  have j : (l.length:Int)+(b-1)*((l.filter p).length:Int) ≤ c := by omega
  have u := Int.mul_le_mul_of_nonneg_right j (square (b*z))
  have h := collect b (b*z) (fun i => c*m i) (fun i => c*d i) p hb (by
    intro i h
    have e := hf i h
    have g := Int.mul_nonneg (show 0≤b by omega) (show 0≤c by omega)
    have alg (x : Int) : b*z*(c*x) = (b*c)*(z*x) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [alg,alg,← Int.mul_neg,alg]
    exact e.imp (fun h => Int.mul_le_mul_of_nonneg_left h g)
      (fun h => Int.mul_le_mul_of_nonneg_left h g)) l
  have lin (x : List Col) : (x.map (fun i => c*m i)).sum = c*(x.map m).sum := by
    induction x with
    | nil => simp
    | cons i x ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
  have quad (x : List Col) :
      (x.map (fun i => cost b (c*m i) (c*d i))).sum =
      b*c*c*(x.map (fun i => m i*m i+b*(d i*d i))).sum := by
    induction x with
    | nil => simp
    | cons i x ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      simp only [cost,Int.mul_add,Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]
  rw [lin, quad] at h
  have goal := Int.le_trans h (Int.add_le_add_left u _)
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (show 0<b by omega) hc0)
  dsimp [z] at goal
  simp only [Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at goal ⊢
  omega

theorem append_one {n : Nat} {e : List Nat} (h : Valid n e) :
    Valid (n+1) (e++[1]) := by
  have step (r : List Nat) : (r++[1]).sum=r.sum+1 := by
    induction r with
    | nil => rfl
    | cons i r ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]
  refine ⟨by rw [step,h.1],List.pairwise_append.mpr ⟨h.2.1,by simp,?_⟩,?_⟩
  · intro i hi j hj
    obtain rfl : j=1 := by simpa using hj
    exact h.2.2 i hi
  · intro i hi
    rcases List.mem_append.mp hi with a|a
    · exact h.2.2 _ a
    · simp at a; omega

theorem subset (n : Nat) (e : List Nat) (l : List Col) (hd : l.Nodup)
    (hp : ∀ f ∈ l, Profile n f) :
    (l.filter (negative n e)).length ≤ negCount n e := by
  apply lengthLE _ _ (hd.filter _)
  intro f hf
  obtain ⟨u,v⟩ := List.mem_filter.mp hf
  exact List.mem_filter.mpr ⟨(mem_columns n f).mpr (hp _ u),v⟩

theorem lifted (n : Nat) (e : List Nat) (l : List Col) (hd : l.Nodup)
    (hp : ∀ f ∈ l, Profile n f) :
    (l.filter (negative (n+1) e ∘ insertOnes 1)).length ≤ negCount (n+1) e := by
  have nd := mapND (insertOnes 1) l hd (by
    intro i _ j _ eq
    simpa only [leftInverse] using congrArg (deleteOnes 1) eq)
  have h := subset (n+1) e _ nd (by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact (insert_profile (n+1) 1 f (by omega) (by omega)
      (by simpa using hp f hf)).1)
  rwa [List.filter_map,List.length_map] at h

def benchmark (n : Nat) : Int := ↑(max (signCount n) (signCount (n+1)))

def diff (x y : Col → Int) (i : Col) := x i - y i
def together (x y : Col → Int) (i : Col) := x i + y i

def score (b s : Int) (l : List Col) (x y : Col → Int) : Int :=
  let m := diff x y
  let d := together x y
  b * (l.map m).sum * (l.map m).sum -
   (l.length+(b-1)*s)*(l.map (fun i => m i*m i+b*(d i*d i))).sum

def baseRow (n : Nat) (a : Col → Int) (e : List Nat) (i : Col) :=
  a i * value n e i

def nextRow (n : Nat) (w : List Nat → Col → Int) (e : List Nat) (i : Col) :=
  w e i * value (n+1) (e++[1]) (insertOnes 1 i)

def term (n : Nat) (b : Int) (l : List Col)
    (a : Col → Int) (w : List Nat → Col → Int) (e : List Nat) :=
  score b (benchmark n) l (baseRow n a e) (nextRow n w e)

theorem obstruction (n : Nat) (b : Int) (l : List Col)
    (a : Col → Int) (w : List Nat → Col → Int) (e : List Nat)
    (hb : 1 ≤ b) (ha : ∀ f, 0≤a f) (hw : ∀ e f, 0≤w e f)
    (hd : l.Nodup) (hp : ∀ f ∈ l, Profile n f) (hl : 0<l.length)
    (lo : negCount n e ≤ signCount n)
    (hi : negCount (n+1) (e++[1]) ≤ signCount (n+1)) :
    term n b l a w e ≤ 0 := by
  let x := baseRow n a e
  let y := nextRow n w e
  let m := diff x y
  let d := together x y
  let t := (l.map m).sum
  have ht := Int.mul_nonneg (show 0≤b-1 by omega) (show 0≤benchmark n by
    unfold benchmark; omega)
  have cp : 0 < (l.length:Int)+(b-1)*benchmark n := by omega
  unfold term score
  apply Int.sub_nonpos_of_le
  by_cases u : t < 0
  · have h := Nat.le_trans (subset n e l hd hp) lo
    refine padded b (benchmark n) m d (negative n e) hb l
      (by unfold benchmark; omega) _ rfl cp ?_
    intro f hf
    simp [negative] at hf
    have g : 0 ≤ x f := Int.mul_nonneg (ha _) hf
    right
    have v : -(d f) ≤ m f := by unfold d m diff together; omega
    have z := Int.mul_nonpos_of_nonpos_of_nonneg (show t ≤ 0 by omega)
      (show 0 ≤ m f - -(d f) by omega)
    rw [Int.mul_sub] at z
    exact Int.le_of_sub_nonpos z
  · have h := Nat.le_trans (lifted n (e++[1]) l hd hp) hi
    refine padded b (benchmark n) m d (negative (n+1) (e++[1]) ∘ insertOnes 1)
      hb l (by unfold benchmark; omega) _ rfl cp ?_
    intro f hf
    simp [negative] at hf
    have g : 0 ≤ y f := Int.mul_nonneg (hw _ _) hf
    left
    exact Int.mul_le_mul_of_nonneg_left (show m f ≤ d f by unfold d m diff together; omega)
      (show 0 ≤ t by omega)

theorem witness (n : Nat) (b : Int) (l : List Col)
    (a : Col → Int) (w : List Nat → Col → Int) (rows : List (List Nat))
    (hb : 1 ≤ b) (ha : ∀ f, 0≤a f) (hw : ∀ e f, 0≤w e f)
    (hd : l.Nodup) (hp : ∀ f ∈ l, Profile n f) (hl : 0<l.length)
    (hr : ∀ e ∈ rows, Valid n e)
    (positive : 0 < (rows.map (term n b l a w)).sum) :
    ∃ e ∈ rows, Valid n e ∧ Valid (n+1) (e++[1]) ∧
      (signCount n < negCount n e ∨ signCount (n+1) < negCount (n+1) (e++[1])) := by
  induction rows with
  | nil => simp at positive
  | cons e r ih =>
    have valid := hr e (by simp)
    by_cases h : signCount n < negCount n e ∨
        signCount (n+1) < negCount (n+1) (e++[1])
    · exact ⟨e,by simp,valid,append_one valid,h⟩
    have t := obstruction n b l a w e hb ha hw hd hp hl (by omega) (by omega)
    rw [List.map_cons, List.sum_cons] at positive
    obtain ⟨g,hg,v⟩ := ih (fun i hi => hr _ (List.mem_cons_of_mem _ hi)) (by omega)
    exact ⟨g,List.mem_cons_of_mem _ hg,v⟩

def Certificate (n : Nat) : Prop :=
  ∃ (b : Int) (l : List Col) (a : Col → Int) (w : List Nat → Col → Int)
    (rows : List (List Nat)), 1 ≤ b ∧ (∀ f, 0≤a f) ∧ (∀ e f, 0≤w e f) ∧
    l.Nodup ∧ (∀ f ∈ l, Profile n f) ∧ 0<l.length ∧ (∀ e ∈ rows, Valid n e) ∧
    0 < (rows.map (term n b l a w)).sum

theorem cofinal (h : ∀ B : Nat, ∃ n, B ≤ n ∧ Certificate n) :
    ¬EventualMaximum := by
  rintro ⟨B,maximal⟩
  obtain ⟨n,u,b,l,a,w,rows,hb,ha,hw,hd,hp,hl,hr,pos⟩ := h B
  obtain ⟨e,_,v,y,t⟩ := witness n b l a w rows hb ha hw hd hp hl hr pos
  have q := maximal _ u _ v
  have z := maximal (n+1) (by omega) _ y
  omega

end OPAC038.Adjacent
