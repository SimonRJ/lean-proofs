import VirtualCycles
import VirtualWords
import VirtualDiff

/-!
# The alternating polynomial defines a virtual permutation character

Nonnegative coefficients of the power-sum product are characters of finite
actions. This is proved by counting colourings with prescribed contents
fixed by a permutation. The alternating product then takes differences.
-/
noncomputable section
open Equiv Equiv.Perm Finset
namespace OPAC038.Virtual
open FrobeniusPoly

variable {n r : ℕ}

def counts (x : Fin n → Fin (r+1)) : E r := ∑ i, basis r (x i).val

abbrev Colour (n : ℕ) (e : E r) := {x : Fin n → Fin (r+1) // counts x = e}

theorem counts_invariant (g : Perm (Fin n)) (x : Fin n → Fin (r+1)) :
    counts (fun i => x (g i)) = counts x := by
  exact Equiv.sum_comp g (fun i => basis r (x i).val)

instance colourAction (e : E r) : MulAction (Perm (Fin n)) (Colour n e) where
  smul g x := ⟨fun i => x.val (g⁻¹ i), (counts_invariant g⁻¹ x.val).trans x.property⟩
  one_smul _ := rfl
  mul_smul g h x := by
    apply Subtype.ext
    funext i
    change x.val ((g*h)⁻¹ i) = x.val (h⁻¹ (g⁻¹ i))
    rw [mul_inv_rev,mul_apply]

theorem fixed_iff (e : E r) (g : Perm (Fin n)) (x : Colour n e) :
    g • x = x ↔ ∀ i, x.val (g i) = x.val i := by
  constructor
  · intro h i
    have a := congrFun (congrArg Subtype.val h) (g i)
    change x.val (g⁻¹ (g i)) = x.val (g i) at a
    simpa using a.symm
  · intro h
    apply Subtype.ext
    funext i
    change x.val (g⁻¹ i) = x.val i
    simpa using (h (g⁻¹ i)).symm

theorem counts_label (g : Perm (Fin n)) (x : Cyc g → Fin (r+1)) :
    counts (fun i => x (label g i)) = content r (len g) x := by
  classical
  unfold counts content
  rw [← sum_fiberwise univ (label g)]
  apply sum_congr rfl
  intro c _
  have h : (∑ i ∈ univ.filter (fun i => label g i = c), basis r (x (label g i)).val) =
      ∑ _i ∈ univ.filter (fun i => label g i = c), basis r (x c).val := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [h,sum_const,fibre]

def colourEquiv (g : Perm (Fin n)) (e : E r) :
    {x : Cyc g → Fin (r+1) // content r (len g) x = e} ≃
      {y : Colour n e // g • y = y} := by
  let f : {x : Cyc g → Fin (r+1) // content r (len g) x = e} →
      {y : Colour n e // g • y = y} := fun x =>
    ⟨⟨fun i => x.val (label g i),(counts_label g x.val).trans x.property⟩,
      (fixed_iff e g _).mpr (fun i => congrArg x.val (label_inv g i))⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    funext c
    obtain ⟨i,rfl⟩ := label_surj g c
    exact congrFun (congrArg (fun x : {y : Colour n e // g • y = y} => x.val.val) h) i
  · intro y
    let x := fun c => y.val.val (Function.surjInv (label_surj g) c)
    have q : (fun i => x (label g i)) = y.val.val := by
      funext i
      apply label_constant g _ ((fixed_iff e g y.val).mp y.property)
      exact Function.surjInv_eq (label_surj g) _
    have hc : content r (len g) x = e := by rw [← counts_label, q, y.val.property]
    exact ⟨⟨x,hc⟩,Subtype.ext (Subtype.ext q)⟩

theorem power_count (g : Perm (Fin n)) (e : E r) (hn : 0 < n) :
    cycleProduct r n (SignCharacter.profile g) e = fixedCount (Colour n e) g := by
  rw [cycles_product g r hn, word_count, fixedCount, Nat.card_congr (colourEquiv g e)]

theorem power_action (n : ℕ) (hn : 0 < n) (e : E r) :
    PermSum (fun g : Perm (Fin n) => cycleProduct r n (SignCharacter.profile g) e) := by
  classical
  exact ⟨Colour n e, inferInstance, colourAction e, fun g => power_count g e hn⟩

theorem value_signed (n : ℕ) (hn : 0 < n) (row : List ℕ) :
    Signed (fun g : Perm (Fin n) => Character.value n row (SignCharacter.profile g)) := by
  let r := row.length-1
  have h := alt_signed (r:=r) (fun g : Perm (Fin n) => cycleProduct r n (SignCharacter.profile g))
    (power_action n hn) (Reflection.roots (r+1)) (exponent row)
  simp_rw [value_frobenius]
  exact h

#print axioms counts_label
#print axioms colourEquiv
#print axioms power_count
#print axioms value_signed
end OPAC038.Virtual
