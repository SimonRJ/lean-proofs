import OutsidePadded

/-!
# Collisions on the actual angular lists

Equal angles at distinct positions in a tied block make the actual
density vanish on the entire torus. This also handles repeats after
selecting the retained entries, subtracting a common pivot and dividing
by a positive scale. We do not infer collision from the zero padding.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Clipped Spin
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {c : ℝ}

theorem injective_rel_scaled {k : ℕ} {x : T k} {s : ℝ} (hu : Function.Injective x)
    (hs : 0 < s) (v : UnitAddCircle) :
    Function.Injective (fun i => Clipped.rel (x i - v) / s) := by
  intro i j h
  have he : rel (x i - v) = rel (x j - v) := (div_left_inj' hs.ne').mp h
  have hq := congrArg (fun y : ℝ => (y : UnitAddCircle)) he
  simp only [cast_rel] at hq
  exact hu (sub_left_inj.mp hq)

theorem injective_restrict_sum {k p m : ℕ} {x : Fin k → ℝ}
    (hu : Function.Injective x) (e : Fin k ≃ Fin p ⊕ Fin m) :
    Function.Injective (fun j => x (e.symm (.inl j))) :=
  fun _ _ h => Sum.inl.inj (e.symm.injective (hu h))

theorem pack_suffix (x : Circles a) (i : Fin a.tail.length) (b : Fin (laterDim a i)) :
    (pack a x).2 ((byBlock a).symm ⟨i,b⟩) = x i.succ b := by
  rw [pack_apply]
  exact congrArg (fun z : Key (laterDim a) => x z.1.succ z.2)
    ((byBlock a).apply_symm_apply ⟨i,b⟩)

theorem raw_split (D : Angles a) (f : ℕ → ℕ) (z : Space a) :
    rawF a f D (rank_eq a) z = wallAt D z.1 z.2 * regularAt f D z.1 z.2 := by
  unfold rawF chart Stage.density
  rw [weight_split (row:=a.row) a.len,mul_assoc]
  rfl

namespace Geometry
variable (g : Geometry a) {x : Circles a}

/-- This uses all labels in each physical block and requires neither a
regular column nor a restriction to any particular cell. -/
theorem raw_zero_of_collision (tie : Tied g.D g.scales)
    (i : Index a) {j k : Fin (width a i)} (hne : j ≠ k) (h : x i j = x i k) :
    rawF a f g.D (rank_eq a) (pack a x) = 0 := by
  rw [raw_split]
  suffices hw : wallAt g.D (pack a x).1 (pack a x).2 = 0 by rw [hw,zero_mul]
  cases i using Fin.cases with
  | zero =>
    rw [pack_apply]
    exact left_zero tie _ _ j k hne h
  | succ i =>
    let u := (byBlock a).symm ⟨i,j⟩
    let v := (byBlock a).symm ⟨i,k⟩
    have ne : u ≠ v := by
      intro he
      have p : (⟨i,j⟩ : Key (laterDim a)) = ⟨i,k⟩ := (byBlock a).symm.injective he
      exact hne (eq_of_heq (Sigma.mk.inj p).2)
    have same : (byBlock a u).1 = (byBlock a v).1 := by
      simp only [u,v,Equiv.apply_symm_apply]
    apply right_zero tie _ _ u v ne same
    exact (pack_suffix x i j).trans (h.trans (pack_suffix x i k).symm)

theorem injective_of_raw_ne (tie : Tied g.D g.scales)
    (hn : rawF a f g.D (rank_eq a) (pack a x) ≠ 0) (i : Index a) :
    Function.Injective (x i) := by
  intro j k h
  by_contra hne
  exact hn (g.raw_zero_of_collision tie i hne h)


theorem top_real_injective (tie : Tied g.D g.scales)
    (hn : rawF a f g.D (rank_eq a) (pack a x) ≠ 0) :
    Function.Injective (fun i : Fin (topDim a + 1) =>
      g.D.relative (x (first a)) i / g.t) :=
  injective_rel_scaled (g.injective_of_raw_ne tie hn (first a)) g.ht _

theorem later_real_injective (tie : Tied g.D g.scales)
    (hn : rawF a f g.D (rank_eq a) (pack a x) ≠ 0) (i : Fin a.tail.length) :
    Function.Injective (fun j : Fin (laterDim a i) => rel (x i.succ j) / g.s i) := by
  simpa only [sub_zero] using
    injective_rel_scaled (g.injective_of_raw_ne tie hn i.succ) (g.hs i) 0

theorem top_kept_injective (tie : Tied g.D g.scales)
    (hn : rawF a f g.D (rank_eq a) (pack a x) ≠ 0) {d : ℕ}
    (hp : d+1 + removed (a:=a) (g.deleted x) (first a) = top a) :
    Function.Injective (topVector g.D (splitTop (a:=a) (g.deleted x) hp) g.t (x (first a))) :=
  injective_restrict_sum (g.top_real_injective tie hn) (splitTop (a:=a) (g.deleted x) hp)

theorem later_kept_injective (tie : Tied g.D g.scales)
    (hn : rawF a f g.D (rank_eq a) (pack a x) ≠ 0) (i : Fin a.tail.length) :
    let e := splitLater (a:=a) (g.deleted x) i (kept_eq (a:=a) (g.deleted x) i)
    Function.Injective (fun j => rel (x i.succ (e.symm (.inl j))) / g.s i) := by
  intro e
  exact injective_restrict_sum (g.later_real_injective tie hn i) e


/-- A coincidence among retained real coordinates. Only genuine retained
entries occur here. Artificial zeros used in the fluctuation estimate
are not tested for coincidences. -/
def RetainedCollision (x : Circles a) : Prop :=
  (∃ (d : ℕ) (hp : d+1 + removed (a:=a) (g.deleted x) (first a) = top a),
    ¬ Function.Injective (topVector g.D (splitTop (a:=a) (g.deleted x) hp) g.t (x (first a)))) ∨
  ∃ i : Fin a.tail.length,
    let e := splitLater (a:=a) (g.deleted x) i (kept_eq (a:=a) (g.deleted x) i)
    ¬ Function.Injective (fun j => rel (x i.succ (e.symm (.inl j))) / g.s i)

theorem raw_zero_of_retained (tie : Tied g.D g.scales) (h : g.RetainedCollision x) :
    rawF a f g.D (rank_eq a) (pack a x) = 0 := by
  by_contra hn
  rcases h with ⟨d,hp,he⟩|⟨i,he⟩
  · exact he (g.top_kept_injective tie hn hp)
  · exact he (g.later_kept_injective tie hn i)

theorem padded_at_zero (hc : 0 ≤ c) (hz : rawF a f g.D (rank_eq a) (pack a x) = 0) :
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x) := by
  rw [hz,norm_zero]
  exact mul_nonneg (exp_pos _).le (mul_nonneg hc
    (prod_nonneg fun i _ => g.unscaled_nn _ i (x i)))

theorem padded_of_collision (tie : Tied g.D g.scales) (hc : 0 ≤ c)
    (h : g.RetainedCollision x) :
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x) :=
  g.padded_at_zero hc (g.raw_zero_of_retained tie h)

theorem padded_of_distinct (tie : Tied g.D g.scales) (hc : 0 ≤ c)
    (h : ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
      rawF a f g.D (rank_eq a) (pack a x) ≠ 0 →
      (∀ i, Function.Injective (x i)) →
      ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
        exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x)) :
    g.Padded f c := by
  filter_upwards [h] with x hx
  intro he
  by_cases hz : rawF a f g.D (rank_eq a) (pack a x) = 0
  · exact g.padded_at_zero hc hz
  · exact hx he hz (g.injective_of_raw_ne tie hz)

#print axioms raw_zero_of_retained
#print axioms padded_of_collision
#print axioms padded_of_distinct


#print axioms raw_zero_of_collision
#print axioms injective_of_raw_ne
#print axioms top_kept_injective
#print axioms later_kept_injective
end Geometry
end OPAC038.Torus.Iterated.Fitted.Outside

