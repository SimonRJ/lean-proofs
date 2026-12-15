import QuantRateConclusion

/-! A numerical margin on the unbounded sequence. Transfer all eligible
columns, rather than discarding the excess above half at the last step. -/
noncomputable section
namespace OPAC038
open PartitionTail Equiv SignCharacter Reduction WindowLaw Singletons Tilt Tilt.Sweep
open Torus.Iterated Torus.Iterated.Fitted Torus.Iterated.Fitted.Outside

theorem eligible_negative {a : Shift.Sample}
    (h : Coverage a.n a.M a.row a.ks (reject (index a.u))) :
    534 * p a.n ≤ 1000 * negCount a.n a.row := by
  refine (eligible_mass a.S).trans (Nat.mul_le_mul_left 1000 ?_)
  apply Typical.filter_le
  intro f hf hgood
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true] at hgood
  have model := h.onWindow f ((mem_columns a.n f).mp hf) hgood.1 (by simpa using hgood.2)
  have one : 1 ≤ f 1 := (of_decide_eq_true hgood.1).1
  have cert := column h.upper one model
  have u := h.large
  unfold PartitionTail.threshold PartitionTail.slack at u
  exact below a.M a.n a.row f h.last (by omega) h.lower cert hgood.1

theorem class_total (n : ℕ) : Nat.card (ConjClasses (Perm (Fin n))) = p n := by
  let e : {C : Classes n // True} ≃ Classes n :=
    ⟨Subtype.val,fun x => ⟨x,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  have t := count_classes n (fun _ => true)
  simp only [eq_self,List.filter_true] at t
  exact (Nat.card_congr e).symm.trans t

theorem unbounded_margin : ∀ b : ℕ, ∃ n ≥ b,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    534 * Nat.card (ConjClasses (Perm (Fin n))) ≤
      1000 * Nat.card {C : ConjClasses (Perm (Fin n)) //
        (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0} := by
  intro b
  obtain ⟨C,hc,choose⟩ := reduce_padded padded_estimates
  obtain ⟨q,hq⟩ := eventually_small (Spin.chargeConstant C) (Spin.charge_pos hc)
  obtain ⟨a,n,u,F⟩ := choose (b+1) q
  have w := eligible_negative (a:=a) (coverage (hq a u) F)
  obtain ⟨V,add,mod,fd,ρ,ir,hρ,cnt⟩ := trace_row a.n (by omega) a.row a.fit.valid
  refine ⟨a.n,by omega,V,add,mod,fd,ρ,ir,fun g => ?_,?_⟩
  · rw [hρ,Complex.intCast_im]
  · rw [class_total]
    exact w.trans_eq (congrArg (fun t : ℕ => 1000*t) cnt.symm)

#print axioms eligible_negative
#print axioms class_total
#check @unbounded_margin
#print axioms unbounded_margin
end OPAC038
