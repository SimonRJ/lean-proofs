import Std

/-!
# Finite list counting without decidable equality

These lemmas work directly with lists of functions. Their proofs do not
choose global decision procedures for equality on functions.
-/

namespace OPAC038.Singletons

private theorem omitOne {α : Type} (a : α) (ys : List α) (ha : a ∈ ys) :
    ∃ zs : List α, ys.length = zs.length + 1 ∧
      ∀ b, b ∈ ys → b ≠ a → b ∈ zs := by
  induction ys with
  | nil => simp at ha
  | cons y ys ih =>
    rcases List.mem_cons.mp ha with e | ha
    · subst y
      refine ⟨ys, rfl, ?_⟩
      intro b hb hne
      exact (List.mem_cons.mp hb).resolve_left hne
    · obtain ⟨zs, len, mem⟩ := ih ha
      refine ⟨y :: zs, ?_, ?_⟩
      · simp only [List.length_cons, len]
      · intro b hb hne
        exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp_right (fun h => mem b h hne))

theorem lengthLE {α : Type} (xs ys : List α) (hx : xs.Nodup)
    (sub : ∀ a, a ∈ xs → a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨na, nx⟩ := List.nodup_cons.mp hx
    obtain ⟨zs, len, mem⟩ := omitOne a ys (sub a (by simp))
    have le : xs.length ≤ zs.length := by
      apply ih zs nx
      intro b hb
      refine mem b (sub b (List.mem_cons_of_mem a hb)) ?_
      intro e
      exact na (e ▸ hb)
    rw [len, List.length_cons]
    exact Nat.succ_le_succ le

theorem sameLength {α : Type} (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (lengthLE xs ys hx (fun a => (h a).mp))
    (lengthLE ys xs hy (fun a => (h a).mpr))

theorem mapND {α β : Type} (g : α → β) (x : List α) (hx : x.Nodup)
    (inj : ∀ a, a ∈ x → ∀ b, b ∈ x → g a = g b → a = b) :
    (x.map g).Nodup := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨na, nx⟩ := List.nodup_cons.mp hx
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
      have be : b = a := inj b (List.mem_cons_of_mem a hb) a (by simp) eq
      exact na (be ▸ hb)
    · apply ih nx
      intro b hb c hc eq
      exact inj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) eq

end OPAC038.Singletons
