import Concentration

/-!
# Uniform angular lower bounds

We use a finite net on the unit circle. The tests are for mass on subsets
of each band, including a subset for each cell in the net. The tested
subsets do not depend on the sampled partition. There are polynomially
many of them, and their lower bounds apply to every unit complex phase.
-/
noncomputable section
open Finset Real
namespace OPAC038.Tilt
open Singletons
variable {N L : ℕ}

namespace Chord

def D (z : ℂ) (k : ℕ) := ‖z^k-1‖

theorem power_step {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (k : ℕ) :
    ‖z^k-w^k‖ ≤ (k:ℝ)*‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show z^k*z-w^k*w=(z^k-w^k)*z+w^k*(z-w) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,hz,norm_pow,hw,one_pow,Nat.cast_succ]
    linarith

theorem short {z : ℂ} {k : ℕ} (h : ∀ i < k, D z i ≤ 1/2) :
    (k:ℝ)*‖z-1‖ ≤ 2*D z k := by
  have u : (k:ℝ)/2 ≤ ‖∑ i ∈ Finset.range k, z^i‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    calc
      _ = ∑ _ ∈ Finset.range k,(1/2:ℝ) := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have a := (Complex.abs_re_le_norm _).trans (h i (mem_range.mp hi))
        rw [Complex.sub_re,Complex.one_re] at a
        linarith [(abs_le.mp a).1]
  unfold D
  rw [← geom_sum_mul,norm_mul]
  linarith only [mul_le_mul_of_nonneg_right u (norm_nonneg (z-1))]

theorem near {z : ℂ} (hz : ‖z‖ = 1) {s k : ℕ}
    (small : (s:ℝ)*‖z-1‖ ≤ 1/8) (lo : 2*s ≤ k) (hi : k ≤ 4*s) :
    (s:ℝ)*‖z-1‖ ≤ D z k := by
  have u := short (z:=z) (k:=k) (by
    intro i h
    have a := power_step hz (norm_one : ‖(1:ℂ)‖=1) i
    rw [one_pow] at a
    unfold D
    have e : (i:ℝ) ≤ 4*s := by exact_mod_cast (by omega : i ≤ 4*s)
    linarith only [a,small,mul_le_mul_of_nonneg_right e (norm_nonneg (z-1))])
  have e : 2*(s:ℝ) ≤ k := by exact_mod_cast lo
  linarith only [u,mul_le_mul_of_nonneg_right e (norm_nonneg (z-1))]

theorem shift {z : ℂ} {s : ℕ} (large : 1/8 ≤ (s:ℝ)*‖z-1‖) :
    ∃ d ≤ s, 1/16 ≤ D z d := by
  by_contra! h
  have e := short (z:=z) (k:=s) (by intro i hi; linarith [h i hi.le])
  linarith [h s (le_refl s)]

theorem gap {z : ℂ} (hz : ‖z‖ = 1) (k d : ℕ) :
    D z d ≤ D z k + D z (k+d) := by
  have a := norm_sub_le (z^(k+d)-1) (z^k-1)
  rw [sub_sub_sub_cancel_right, pow_add,← mul_sub_one,norm_mul,norm_pow,hz,
    one_pow,one_mul] at a
  simpa only [D,add_comm,pow_add] using a

abbrev Circle := {z : ℂ // ‖z‖ = 1}
abbrev Side (L : ℕ) := Fin (2*(1024*L)+1)
abbrev Grid (L : ℕ) := Side L × Side L
def cell (L : ℕ) (x : ℝ) (h : |x| ≤ 1) : Side L :=
  ⟨⌊(x+1)*(1024*L)⌋₊,Nat.lt_succ_of_le
    (Nat.floor_le_of_le (by
      push_cast
      nlinarith [(abs_le.mp h).2,show 0 ≤ (L:ℝ) by positivity]))⟩

def code (L : ℕ) (z : Circle) : Grid L :=
  (cell L z.val.re ((Complex.abs_re_le_norm _).trans z.property.le),
   cell L z.val.im ((Complex.abs_im_le_norm _).trans z.property.le))

open scoped Classical in
def rep (L : ℕ) (g : Grid L) : Circle :=
  if h : ∃ z : Circle, code L z = g then h.choose else ⟨1,norm_one⟩

theorem rep_code (L : ℕ) (z : Circle) : code L (rep L (code L z)) = code L z := by
  have a : ∃ w, code L w = code L z := ⟨z,rfl⟩
  rw [rep,dif_pos a]
  exact a.choose_spec

theorem cell_close {x y : ℝ} {hx : |x|≤1} {hy : |y|≤1}
    (e : cell L x hx = cell L y hy) : |x-y| *(1024*L) ≤ 1 := by
  have a : (0:ℝ) ≤ (x+1)*(1024*L) := mul_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have b : (0:ℝ) ≤ (y+1)*(1024*L) := mul_nonneg (by linarith [(abs_le.mp hy).1]) (by positivity)
  have q := congrArg (fun i : Side L => (i.val:ℝ)) e
  simp only [cell] at q
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 1024*L), ← abs_mul,abs_le]
  have u := Nat.lt_floor_add_one ((x+1)*(1024*L))
  have v := Nat.lt_floor_add_one ((y+1)*(1024*L))
  constructor <;> linarith only [u,v,q,Nat.floor_le a,Nat.floor_le b]

theorem approx (z w : Circle) (e : code L z = code L w) (k : ℕ) (hk : k ≤ 4*L) :
    |D z.val k - D w.val k| ≤ 1/128 := by
  have a := cell_close (Prod.mk.inj e).1
  have b := cell_close (Prod.mk.inj e).2
  have h := Complex.norm_le_abs_re_add_abs_im (z.val-w.val)
  rw [Complex.sub_re,Complex.sub_im] at h
  have t := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 1024*L by positivity)
  have q := abs_norm_sub_norm_le (z.val^k-1) (w.val^k-1)
  rw [sub_sub_sub_cancel_right] at q
  refine (q.trans (power_step z.property w.property k)).trans ?_
  have u : (k:ℝ) ≤ 4*L := by exact_mod_cast hk
  linarith only [a,b,t,mul_le_mul_of_nonneg_right u (norm_nonneg (z.val-w.val))]

abbrev Ix (L : ℕ) := Fin (L+1) × Option (Grid L)

def bag (L : ℕ) (j : Ix L) : Finset ℕ :=
  let s := j.1.val
  match j.2 with
  | none => Finset.Ico (2*s) (4*s)
  | some g => (Finset.Ico (2*s) (4*s)).filter (fun k => 1/64 ≤ D (rep L g).val k)

theorem bag_mem (j : Ix L) (k : ℕ) (hk : k ∈ bag L j) :
    2*j.1.val ≤ k ∧ k < 4*j.1.val := by
  rcases j with ⟨s,_|g⟩
  · exact mem_Ico.mp hk
  · exact mem_Ico.mp (mem_filter.mp hk).1

theorem many {s d : ℕ} (t : Finset ℕ)
    (h : ∀ k ∈ Finset.Ico (2*s) (3*s), k ∈ t ∨ k+d ∈ t) :
    s ≤ 2*t.card := by
  let f := fun k : ℕ => if k ∈ t then (k,true) else (k+d,false)
  have g (k : ℕ) (hk : k ∈ Finset.Ico (2*s) (3*s)) :
      f k ∈ t ×ˢ (Finset.univ : Finset Bool) := by
    have w := h k hk
    by_cases a : k∈t
    · simp [f,a]
    · simp [f,a,w.resolve_left a]
  have eq : Set.InjOn f ↑(Finset.Ico (2*s) (3*s)) := by
    intro i _ j _ e
    by_cases a : i∈t <;> by_cases b : j∈t <;> simp [f,a,b] at e <;> assumption
  have c := Finset.card_le_card_of_injOn f g eq
  rw [Nat.card_Ico,card_product,card_univ,Fintype.card_bool] at c
  omega

def level (s : ℕ) (z : ℂ) := min 1 ((s:ℝ)*‖z-1‖)

theorem detect (z : Circle) (s : ℕ) (hs : s ≤ L) :
    ∃ j : Ix L, j.1.val=s ∧ s ≤ 2*(bag L j).card ∧
      ∀ k ∈ bag L j, level s z.val / 128 ≤ D z.val k := by
  let r : Fin (L+1) := ⟨s,by omega⟩
  by_cases a : (s:ℝ)*‖z.val-1‖ ≤ 1/8
  · refine ⟨(r,none),rfl,?_,?_⟩
    · change s ≤ 2*(Finset.Ico (2*s) (4*s)).card
      rw [Nat.card_Ico]; omega
    · intro k hk
      obtain ⟨u,v⟩ := mem_Ico.mp (show k ∈ Finset.Ico (2*s) (4*s) from hk)
      unfold level
      have w := near z.property a u v.le
      rw [min_eq_right (by linarith : (s:ℝ)*‖z.val-1‖ ≤ 1)]
      linarith [show 0 ≤ D z.val k from norm_nonneg _]
  let j : Ix L := (r, some (code L z))
  obtain ⟨d,hd,w⟩ := shift (le_of_not_ge a)
  have close (k : ℕ) (hk : k ≤ 4*L) :=
    abs_le.mp (approx (rep L (code L z)) z (rep_code L z) k hk)
  have inside (k : ℕ) (lo : 2*s ≤ k) (hi : k < 4*s)
      (v : 1/32 ≤ D z.val k) : k ∈ bag L j :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,show 1/64 ≤ D (rep L (code L z)).val k by
      linarith only [v,(close k (by omega)).1]⟩
  refine ⟨j,rfl,many (d:=d) _ ?_,?_⟩
  · intro k hk
    obtain ⟨u,v⟩ := mem_Ico.mp hk
    by_cases e : 1/32 ≤ D z.val k
    · exact Or.inl (inside k u (by omega) e)
    · exact Or.inr (inside _ (by omega) (by omega)
        (by linarith only [e,w,gap z.property k d]))
  · intro k hk
    have p : 1/64 ≤ D (rep L (code L z)).val k := (mem_filter.mp hk).2
    have q : k < 4*s := (bag_mem _ _ hk).2
    have b : level s z.val ≤ 1 := min_le_left _ _
    linarith only [b,p,(close k (by omega)).2]

def amp : ℝ := exp (-4) / 4

theorem amp_pos : 0 < amp := by unfold amp; positivity

theorem amp_small : amp ≤ 1/2 := by
  have e := exp_le_one_iff.mpr (by norm_num : (-4:ℝ) ≤ 0)
  unfold amp
  linarith

def weights (L N : ℕ) (j : Ix L) (i : Fin N) : ℝ :=
  if part i ∈ bag L j then amp else 0

theorem weights_bound (j : Ix L) (i : Fin N) : |weights L N j i| ≤ 1/2 := by
  unfold weights
  split
  · rw [abs_of_pos amp_pos]; exact amp_small
  · norm_num

theorem restrict_sum (size : 4*L ≤ N) (j : Ix L) (g : ℕ → ℝ) :
    (∑ i : Fin N, if part i ∈ bag L j then g (part i) else 0) =
      ∑ k ∈ bag L j, g k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => part i) ?_ ?_ ?_ ?_
  · exact fun i hi => (mem_filter.mp hi).2
  · intro i _ k _ e
    exact Fin.ext (Nat.succ.inj e)
  · intro k hk
    have y := bag_mem j k hk
    have q : k < 4*L := lt_of_lt_of_le y.2 (by have := j.1.isLt;omega)
    let i : Fin N := ⟨k-1,by omega⟩
    have e : part i=k := by unfold part i; simp; omega
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hk⟩,e⟩
  · intro i hi; rfl

theorem weighted (size : 4*L ≤ N) (j : Ix L) (f : ℕ → ℕ) :
    test L (weights L N j) f =
      amp * (∑ k ∈ bag L j, fluct ((k:ℝ)/L) (f k)) := by
  simp only [test,weights,freq,ite_mul,zero_mul]
  rw [restrict_sum size j (fun k => amp * fluct ((k:ℝ)/L) (f k)),Finset.mul_sum]

theorem var_exact (size : 4*L ≤ N) (j : Ix L) :
    variance (weights L N j) = (bag L j).card * (2*amp^2) := by
  simp only [variance,weights,ite_pow,zero_pow (by decide : 2 ≠ 0),mul_ite,mul_zero]
  rw [restrict_sum size j (fun _ => 2*amp^2),sum_const,nsmul_eq_mul]

theorem mean_lower {k : ℕ} (hk : 0 < k) (hi : k ≤ 4*L) (h : 0<L) :
    4*amp ≤ center ((k:ℝ)/L) := by
  have e : (0:ℝ) < (k:ℝ)/L := by positivity
  have u : (k:ℝ)/L ≤ 4 := (div_le_iff₀ (by positivity : (0:ℝ)<L)).mpr
    (by exact_mod_cast hi)
  have a := exp_le_exp.mpr (neg_le_neg u)
  have b := one_sub_le_exp_neg ((k:ℝ)/L)
  have z := exp_lt_one_iff.mpr (neg_neg_of_pos e)
  unfold amp center
  apply (le_div_iff₀ (by linarith)).mpr
  have v := mul_le_mul_of_nonneg_left a e.le
  linarith only [v, mul_le_mul_of_nonneg_left b (exp_pos (-4)).le]

theorem bag_mass (h : 0 < L) (size : 4*L ≤ N) (j : Ix L)
    (f : ℕ → ℕ) (pass : passes L (family (weights L N)) f)
    {s : ℕ} (hb : s ≤ 2*(bag L j).card)
    (enough : 2*budget (Index (Ix L) N) ≤ (s:ℝ)*amp^2) :
    (s:ℝ)*amp*L ≤ 2*∑ k ∈ bag L j, (k:ℝ)*f k := by
  have b := pass (.inr j)
  rw [family,weighted size,var_exact size] at b
  have lo : (bag L j).card * (4*amp) ≤ ∑ k ∈ bag L j, center ((k:ℝ)/L) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    have a := bag_mem _ _ hk
    have := j.1.isLt
    exact mean_lower (by omega) (by omega) h
  simp only [fluct,div_mul_eq_mul_div,Finset.sum_sub_distrib,← Finset.sum_div] at b
  have hc : (s:ℝ) ≤ 2*(bag L j).card := by exact_mod_cast hb
  have e : (0:ℝ) < L := by positivity
  have c : (s:ℝ)*amp ≤ 2*((∑ k ∈ bag L j, (k:ℝ)*f k)/L) := by
    apply le_of_mul_le_mul_left _ amp_pos
    linarith only [enough,(abs_le.mp b).1,mul_le_mul_of_nonneg_left lo amp_pos.le,
      mul_le_mul_of_nonneg_right hc (sq_nonneg amp)]
  rw [← mul_div_assoc,le_div_iff₀ e] at c
  exact c

/-- Uniform in the unit complex number z, including roots of unity.
    The very same finite family of tests controls every scale s. -/
theorem angular (h : 0 < L) (size : 4*L ≤ N)
    (f : ℕ → ℕ) (pass : passes L (family (weights L N)) f)
    (z : Circle) (s : ℕ) (hs : 0 < s) (hi : s ≤ L)
    (enough : 2*budget (Index (Ix L) N) ≤ (s:ℝ)*amp^2) :
    amp*L*(level s z.val)^2 ≤ 131072 *
      ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2 := by
  obtain ⟨j,hj,hb,hc⟩ := detect z s hi
  have t := bag_mass h size j f pass hb enough
  have sub : bag L j ⊆ Finset.Ico (2*s) (4*s) := by
    intro k hk
    rw [← hj]
    exact mem_Ico.mpr (bag_mem _ _ hk)
  have step : (∑ k ∈ bag L j, (k:ℝ)*f k)*(level s z.val)^2 ≤
      (4*(s:ℝ)*128^2) * ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by positivity))
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have q : (k:ℝ) ≤ 4*s := by exact_mod_cast (mem_Ico.mp (sub hk)).2.le
    have u : 0 ≤ level s z.val := le_min zero_le_one (by positivity)
    have v := pow_le_pow_left₀ u
      (show level s z.val ≤ 128 * D z.val k by linarith only [hc k hk]) 2
    have a := mul_le_mul q v (sq_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ)≤f k)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<s)
  linarith only [step,mul_le_mul_of_nonneg_right t (sq_nonneg (level s z.val))]

end Chord

end OPAC038.Tilt
