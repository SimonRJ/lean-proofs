import BlockCriterion

/-!
# Uniform estimates on the cycle multiplicities

All counts refer to uniform partitions. The parameter M controls the
square window. The arguments use the partition moment and a deletion
of copies of a single size.
-/
namespace OPAC038.Typical
open Singletons Moment PartitionTail Reduction BlockCriterion
abbrev P := Nat → Nat

/-- Exactly one fixed point alone can never establish the desired density. -/
theorem fixed_one_sparse (a : Nat) (ha : 0<a) :
    ∃ B, ∀ n, B≤n → a * ((columns n).filter (window 1)).length ≤ p n := by
  obtain ⟨b,h⟩ := NoOnes.eventual a ha
  refine ⟨b+2,?_⟩
  intro n hn
  rw [window_count n 1 (by omega),Nat.mul_sub]
  have u := h (n-1) (by omega)
  rw [Nat.sub_sub] at u
  have := p_mono (show n-1 ≤ n by omega)
  omega

theorem union {α : Type} (xs : List α) (s b c : α → Bool)
    (h : ∀ a, a ∈ xs → s a = true → b a = false → c a = true) :
    (xs.filter s).length ≤ (xs.filter b).length + (xs.filter c).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have t := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have u := h a (by simp)
    cases hs : s a <;> cases hb : b a <;> cases hc : c a <;>
      simp [List.filter_cons,hs,hb,hc] at * <;> omega

theorem filter_le {α : Type} (xs : List α) (s b : α → Bool)
    (h : ∀ a, a ∈ xs → s a = true → b a = true) :
    (xs.filter s).length ≤ (xs.filter b).length := by
  have u := union xs s b (fun _ => false) (by
    intro a ha hs hb
    rw [h a ha hs] at hb
    contradiction)
  rw [List.filter_eq_nil_iff.mpr (show ∀ x ∈ xs, ¬(fun _ : α => false) x = true by simp)] at u
  simpa using u

def large (i j : Nat) (f : P) := decide (j ≤ i*f i)

theorem tail (n i j : Nat) (hi : 0<i) (hj : 0<j) :
    ((columns n).filter (large i j)).length ≤ p (n-j) := by
  let a := (j-1)/i+1
  have low := Nat.mod_add_div (j-1) i
  have rem := Nat.mod_lt (j-1) hi
  have ha : i ≤ i*a := by unfold a; rw [Nat.mul_succ]; omega
  have hd : j ≤ i*a := by unfold a; rw [Nat.mul_succ]; omega
  have h (f : P) (hf : large i j f = true) : i*a ≤ i*f i := by
    simp only [large,decide_eq_true_eq] at hf
    apply Nat.mul_le_mul_left
    by_cases h' : f i ≤ (j-1)/i
    · have := Nat.mul_le_mul_left i h'
      omega
    unfold a
    omega
  by_cases b : i*a ≤ n
  · have hu := Euler.marked_count n i (i*a) hi ha b (Nat.mul_mod_right _ _)
    apply Nat.le_trans _ (p_mono (show n-i*a ≤ n-j by omega))
    rw [← hu]
    exact filter_le _ _ _ (fun f _ hf => decide_eq_true (h f hf))
  · have hu : ((columns n).filter (large i j)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro f hf hm
      have eq := (mem_columns n f).mp hf
      have x := h f hm
      by_cases l : i ≤ n
      · have y : i*f i ≤ weight n f := total_ge n (fun j => j*f j) i hi l
        rw [eq.2.2] at y
        omega
      · rw [eq.2.1 i (by omega),Nat.mul_zero] at x
        omega
    rw [hu]
    exact Nat.zero_le _

theorem cumulative_bound (M n : Nat) (hM : threshold ≤ M) (hn : n ≤ M*M+M) :
    total n (fun j => p (n-j)) ≤ 2*M*p n := by
  have hm : 1000000000000000000 ≤ M := hM
  have m : S n ≤ (M*M)*p n := by
    have sq := Nat.mul_le_mul_right M (show 10≤M by omega)
    have a := (moment_bounds n).1
    have b : 1000*(n+slack) ≤ 1644*(M*M) := by unfold slack; omega
    have c := Nat.mul_le_mul_right (p n) b
    rw [Nat.mul_assoc,Nat.mul_assoc 1644] at c
    rw [Nat.mul_assoc 1000] at a
    omega
  have h (u : Nat) :
      M * total u (fun j => p (n-j)) ≤
      M * (min M u * p n) + total u (fun j => j * p (n-j)) := by
    induction u with
    | zero => simp [total]
    | succ u ih =>
      rw [total,total,Nat.mul_add]
      by_cases b : u+1 ≤ M
      · rw [Nat.min_eq_right b,Nat.succ_mul,Nat.mul_add]
        rw [Nat.min_eq_right (by omega)] at ih
        have := Nat.mul_le_mul_left M (p_mono (show n-(u+1) ≤ n by omega))
        omega
      · rw [Nat.min_eq_left (by omega)] at ih ⊢
        have := Nat.mul_le_mul_right (p (n-(u+1))) (show M≤u+1 by omega)
        omega
  have v := h n
  change _ ≤ M * (min M n * p n) + S n at v
  have t := Nat.mul_le_mul_left M (Nat.mul_le_mul_right (p n) (Nat.min_le_left M n))
  rw [Nat.mul_assoc M M] at m
  apply Nat.le_of_mul_le_mul_left _ (show 0<M by omega)
  rw [Nat.mul_assoc 2,Nat.mul_left_comm M 2]
  omega


def mass (xs : List P) (F : P → Nat) := (xs.map F).sum

theorem markov (xs : List P) (F : P → Nat) (A : Nat) :
    A * (xs.filter (fun f => decide (A<F f))).length ≤ mass xs F := by
  unfold mass
  induction xs with
  | nil => simp
  | cons f l ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    next h =>
      simp only [decide_eq_true_eq] at h
      rw [List.length_cons,Nat.mul_succ]
      omega
    next => omega

theorem total_filter (xs : List P) (F : P → Nat) (n : Nat) (h : ∀ f ∈ xs, F f≤n) :
    mass xs F = total n (fun j => (xs.filter (fun f => decide (j ≤ F f))).length) := by
  unfold mass
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil]
    induction n with
    | zero => rfl
    | succ n ih => rw [total,← ih (by simp)]; rfl
  | cons f l ih =>
    have id (u : Nat) :
        total u (fun j => ((f::l).filter (fun g => decide (j ≤ F g))).length) =
        min (F f) u + total u (fun j => (l.filter (fun g => decide (j ≤ F g))).length) := by
      induction u with
      | zero => simp [total]
      | succ u hi =>
        rw [total,hi,total,List.filter_cons]
        split <;> simp_all only [decide_eq_true_eq, List.length_cons] <;> omega
    rw [List.map_cons,List.sum_cons,id,Nat.min_eq_left (h f (by simp)),ih (by
      intro g hg; exact h g (by simp [hg]))]

theorem compare_total (n : Nat) (F G : Nat → Nat) (h : ∀ i, 0<i → i≤n → F i≤G i) :
    total n F ≤ total n G := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun i hi hi' => h i hi (by omega))) (h _ (by omega) (by omega))

theorem mass_piece (M n i : Nat) (hm : threshold ≤ M) (hn : n ≤ M*M+M) (hi : 0<i) :
    mass (columns n) (fun f => i*f i) ≤ 2*M*p n := by
  have cap (f : P) (hf : f ∈ columns n) : i*f i ≤ n := by
    have h := (mem_columns _ _).mp hf
    by_cases b : i ≤ n
    · exact Nat.le_trans (total_ge n (fun j => j*f j) i hi b) (Nat.le_of_eq h.2.2)
    · rw [h.2.1 i (by omega),Nat.mul_zero]; omega
  rw [total_filter (columns n) _ n cap]
  apply Nat.le_trans _ (cumulative_bound M n hm hn)
  exact compare_total _ _ _ (fun j hj _ => tail n i j hi hj)

theorem low_weight (M n K : Nat) (hm : threshold ≤ M) (hn : n ≤ M*M+M) :
    mass (columns n) (weight K) ≤ K*(2*M*p n) := by
  have add (l : List P) (F G : P → Nat) :
      mass l (fun f => F f + G f) = mass l F + mass l G := by
    unfold mass
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction K with
  | zero =>
    rw [Nat.zero_mul]
    unfold mass
    generalize columns n = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih => rw [List.map_cons,List.sum_cons,show weight 0 x = 0 by rfl,Nat.zero_add]; exact ih
  | succ K ih =>
    rw [Nat.succ_mul]
    change mass (columns n) (fun f => weight K f + (K+1)*f (K+1)) ≤ _
    rw [add _ (weight K) (fun f => (K+1)*f (K+1))]
    exact Nat.add_le_add ih (mass_piece M n _ hm hn (by omega))

def heavy (M K : Nat) (f : P) := decide (2000*(K*M) < weight K f)

theorem few_heavy (M n K : Nat) (hm : threshold ≤ M) (hn : n ≤ M*M+M) (hk : 0<K) :
    1000*((columns n).filter (heavy M K)).length ≤ p n := by
  have a := Nat.le_trans (markov _ _ (2000*(K*M))) (low_weight M n K hm hn)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*(K*M) from
    Nat.mul_pos (by decide) (Nat.mul_pos hk (by change 1000000000000000000 ≤ M at hm; omega)))
  rw [← Nat.mul_assoc (2*(K*M)),Nat.mul_right_comm 2 (K*M) 1000]
  rw [← Nat.mul_assoc K, Nat.mul_left_comm K 2 M] at a
  exact a

end OPAC038.Typical
