import PartitionTail
import Adjacent
import Typical

/-! Exact adjustment of the first two block heights at a prescribed degree. -/
namespace OPAC038.Fit
open Reduction Singletons PartitionTail

theorem binary (k b n : Nat) (hb : b%2=1)
    (hn : b*(2^k - 1) ≤ n) :
    ∃ d h : Nat, d < 2^k ∧ n = b*d + 2^k*h := by
  induction k generalizing n with
  | zero => exact ⟨0,n,by decide,by simp⟩
  | succ k ih =>
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    have recu : 2^(k+1)-1 = 2*(2^k-1)+1 := by rw [Nat.pow_succ]; omega
    rw [recu,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm b 2] at hn
    let bit := n%2
    have ub : b*bit ≤ b := by
      unfold bit; have a := Nat.mul_le_mul_left b (show n%2≤1 by omega)
      simpa using a
    have e : (b*bit)%2 = n%2 := by
      unfold bit; rw [Nat.mul_mod, hb, Nat.one_mul]; omega
    let z := (n-b*bit)/2
    have splitN : n=b*bit+2*z := by unfold z; omega
    obtain ⟨d,h,hd,u⟩ := ih z (by omega)
    refine ⟨bit+2*d,h,by rw [Nat.pow_succ]; unfold bit; omega,?_⟩
    rw [Nat.mul_add b, Nat.mul_left_comm b 2, Nat.pow_succ,
      Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    omega

theorem adjust (k b n W H : Nat) (hb : b%2=1)
    (room : W + b*H + b*(2^k-1) + 2^k*(H+2^k) ≤ n) :
    ∃ h₀ h₁, H ≤ h₁ ∧ h₁ < H+2^k ∧ h₁ < h₀ ∧
      n = W + b*h₁ + 2^k*h₀ := by
  obtain ⟨d,h,hd,u⟩ := binary k b (n-(W+b*H)) hb (by omega)
  have u' := Nat.mul_le_mul_left b (show d≤2^k-1 by omega)
  have g : H+2^k ≤ h := by
    by_cases t : H+2^k ≤ h
    · exact t
    have bad := Nat.mul_lt_mul_of_pos_left (show h<H+2^k by omega)
      (Nat.pow_pos (by decide : 0<2) : 0<2^k)
    omega
  refine ⟨h,H+d,by omega,by omega,by omega,?_⟩
  rw [Nat.mul_add]
  omega

def shape (a b x y : Nat) (l : List Nat) :=
  (List.replicate a x ++ (List.replicate b y ++ l)) ++ [1]

theorem join (a x : Nat) (l : List Nat) :
    (List.replicate a x ++ l).sum = a*x + l.sum := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,List.sum_cons,ih,Nat.succ_mul]
    omega

theorem layout (k b n H : Nat) (hb : b%2=1)
    (l : List Nat) (hl : l.Pairwise (· ≥ ·)) (hh : 1<H)
    (lo : ∀ i∈l, 1<i ∧ i<H)
    (room : (l.sum+1) + b*H + b*(2^k-1) + 2^k*(H+2^k) ≤ n) :
    ∃ x y, H ≤ y ∧ y < H+2^k ∧ y<x ∧ Valid n (shape (2^k) b x y l) ∧
       (shape (2^k) b x y l).length = 2^k+b+l.length+1 := by
  obtain ⟨x,y,v,w,u,e⟩ := adjust k b n (l.sum+1) H hb room
  have valid : Valid (n-1) (List.replicate (2^k) x ++ (List.replicate b y ++ l)) := by
    refine ⟨by rw [join,join]; omega,?_,?_⟩
    · refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr (Nat.le_refl _)),
        List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr (Nat.le_refl _)),hl,?_⟩,?_⟩
      · intro i hi j hj
        have := (List.mem_replicate.mp hi).2; have := lo j hj; omega
      · intro i hi j hj
        have h := (List.mem_replicate.mp hi).2
        rcases List.mem_append.mp hj with h'|h'
        · have := (List.mem_replicate.mp h').2; omega
        · have := lo j h'; omega
    · intro i hi
      rcases List.mem_append.mp hi with a|a
      · have := (List.mem_replicate.mp a).2; omega
      rcases List.mem_append.mp a with j|j
      · have := (List.mem_replicate.mp j).2; omega
      · have := lo i j; omega
  have r := Adjacent.append_one valid
  rw [Nat.sub_add_cancel (show 1≤n by omega)] at r
  exact ⟨x,y,v,w,u,r,by simp [shape,Nat.add_assoc]⟩

/-- A comparison with an integer scale denominator. The analytic estimate
    providing the scales on a sufficiently large set is external. -/
def comparison (M n : Nat) (row : List Nat) (f : Nat → Nat) : Prop :=
  ∃ C D : Int, 0<C ∧ 0<D ∧
    let r := row.length-1
    50*(D*Character.value n row f - ((f 1 : Int) - ↑(r*r))*C) ≤ (M:Int)*C

theorem sign (M n : Nat) (row : List Nat) (f : Nat → Nat)
    (hm : 0<M) (rank : 16*M ≤ 25*((row.length-1)*(row.length-1)))
    (h : window (cut M) f = true) (u : comparison M n row f) :
    Character.negative n row f = true := by
  simp only [window,cut,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨C,D,hc,hd,err⟩ := u
  dsimp only at err
  let r := row.length-1
  have a := (Blocks.sign_margin hm rank (show 5*f 1 ≤ 3*M by omega)).1
  have g : 25*((f 1 : Int) - ↑(r*r)) ≤ -(M:Int) := by unfold r; omega
  have y := Int.mul_le_mul_of_nonneg_right g (show 0≤C by omega)
  rw [Int.mul_assoc,Int.neg_mul] at y
  have j := Int.mul_pos (show (0:Int)<M by omega) hc
  unfold r at y
  unfold Character.negative
  apply decide_eq_true
  by_cases k : Character.value n row f < 0
  · exact k
  have z := Int.mul_nonneg (show 0≤D by omega) (show 0≤Character.value n row f by omega)
  omega

theorem winner (M n : Nat) (row : List Nat)
    (bad : (Nat → Nat) → Bool) (hm : threshold ≤ M)
    (sq : M*M ≤ n+M) (sq' : n ≤ M*M+M)
    (rank : 16*M ≤ 25*((row.length-1)*(row.length-1)))
    (few : 1000*((columns n).filter bad).length ≤ 35*p n)
    (approx : ∀ f, Profile n f → window (cut M) f=true → bad f=false →
      comparison M n row f) :
    signCount n < negCount n row := by
  have h := singleton_mass M n hm sq sq'
  have a : 10≤M := by unfold threshold slack at hm; omega
  have b := Nat.mul_le_mul_right M a
  have small := SignRow.sign_lt_half n (by omega)
  have cnt := Typical.union (columns n) (window (cut M)) bad (Character.negative n row)
    (fun f hf g z => sign M n row f (by omega) rank g (approx _ ((mem_columns n f).mp hf) g z))
  change 2 * signCount n < p n at small
  unfold negCount
  omega

/-- Not proved here. It specifies exactly which part must come from analysis. -/
def Estimate : Prop :=
  ∃ B, ∀ n : Nat, B ≤ n → ∃ M row bad, threshold ≤ M ∧ M*M ≤ n+M ∧
    n ≤ M*M+M ∧ Valid n row ∧ 16*M ≤ 25*((row.length-1)*(row.length-1)) ∧
    1000*((columns n).filter bad).length ≤ 35*p n ∧
    ∀ f, Profile n f → window (cut M) f=true → bad f=false → comparison M n row f

theorem individual (h : Estimate) :
    ∃ B, ∀ n : Nat, B ≤ n → ∃ row, Valid n row ∧ signCount n < negCount n row := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨M,row,bad,hm,sq,sq',valid,rank,few,approx⟩ := h n hn
  exact ⟨row,valid,winner M n row bad hm sq sq' rank few approx⟩

theorem consequence (h : Estimate) : ¬EventualMaximum := by
  obtain ⟨B,win⟩ := individual h
  rintro ⟨A,loss⟩
  obtain ⟨row,v,g⟩ := win (A+B) (by omega)
  exact Nat.not_lt_of_le (loss _ (by omega) _ v) g

end OPAC038.Fit
