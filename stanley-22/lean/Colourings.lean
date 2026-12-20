import Std

/-! A finite graph has distinct vertices named by pairs of naturals.
    Colourings list one colour at each vertex, in the specified vertex order.
    Every legal colouring occurs exactly once. -/
namespace Stanley22

abbrev Vertex := Nat × Nat
abbrev Adj := Vertex → Vertex → Bool
abbrev Colour := Fin 4
abbrev Assignment := List (Vertex × Colour)

def palette : List Colour := [0, 1, 2, 3]
theorem palette_complete (c : Colour) : c ∈ palette := by
  exact (by decide : ∀ d : Fin 4, d ∈ palette) c

def Simple (A : Adj) : Prop :=
  (∀ a, A a a = false) ∧ (∀ a b, A a b = A b a)

def ClawFree (A : Adj) (vs : List Vertex) : Prop :=
  ∀ x ∈ vs, ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs,
    a ≠ b → a ≠ c → b ≠ c →
    A x a = true → A x b = true → A x c = true →
    A a b = true ∨ A a c = true ∨ A b c = true

def Compatible (A : Adj) (p q : Vertex × Colour) : Prop :=
  A p.1 q.1 = true → p.2 ≠ q.2

def Proper (A : Adj) (vs : List Vertex) (f : Assignment) : Prop :=
  f.map Prod.fst = vs ∧ f.Pairwise (Compatible A)

def available (A : Adj) (x : Vertex) (f : Assignment) (k : Colour) : Bool :=
  f.all fun q => k != q.2 || !(A x q.1)

theorem available_iff (A : Adj) (x : Vertex) (f : Assignment) (k : Colour) :
    available A x f k = true ↔ ∀ q ∈ f, Compatible A (x,k) q := by
  simp [available, List.all_eq_true, Compatible]
  grind

def extend (A : Adj) (x : Vertex) (f : Assignment) : List Assignment :=
  (palette.filter (available A x f)).map (fun k => (x,k) :: f)

def colourings (A : Adj) : List Vertex → List Assignment
  | [] => [[]]
  | x :: xs => (colourings A xs).flatMap (extend A x)

theorem mem_colourings (A : Adj) (vs : List Vertex) (f : Assignment) :
    f ∈ colourings A vs ↔ Proper A vs f := by
  induction vs generalizing f with
  | nil => cases f <;> simp [colourings, Proper]
  | cons x vs ih =>
    cases f with
    | nil => simp [colourings, List.mem_flatMap, extend, Proper]
    | cons p ps =>
      obtain ⟨y,k⟩ := p
      rw [colourings, List.mem_flatMap]
      constructor
      · rintro ⟨tail,ht,he⟩
        obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
        cases eq
        obtain ⟨m,hw⟩ := (ih _).mp ht
        exact ⟨by simp [m], List.pairwise_cons.mpr ⟨(available_iff ..).mp
          (List.mem_filter.mp hj).2, hw⟩⟩
      · rintro ⟨hm,hp⟩
        simp only [List.map_cons, List.cons.injEq] at hm
        obtain ⟨rfl,hm⟩ := hm
        obtain ⟨ok,tail⟩ := List.pairwise_cons.mp hp
        refine ⟨ps,(ih _).mpr ⟨hm,tail⟩, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
        exact List.mem_filter.mpr ⟨palette_complete k,(available_iff ..).mpr ok⟩

theorem colourings_nodup (A : Adj) (vs : List Vertex) :
    (colourings A vs).Nodup := by
  induction vs with
  | nil => simp [colourings]
  | cons x xs ih =>
    rw [colourings, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro f _
      have hp : palette.Nodup := by decide
      exact List.Pairwise.map _ (by intros; simp_all) (List.Pairwise.filter _ hp)
    · apply List.Pairwise.imp _ ih
      intro a b hab f hf g hg
      simp [extend] at hf hg
      grind

/-- Line graph adjacency on unordered edges stored in increasing order. -/
def meet (e f : Vertex) : Bool :=
  e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2

def line (e f : Vertex) : Bool := e != f && meet e f

theorem line_simple : Simple line := by
  constructor
  · intro a; simp [line]
  · intro a b
    apply Bool.eq_iff_iff.mpr
    simp [line, meet]
    grind

theorem line_claw_free (vs : List Vertex) : ClawFree line vs := by
  intro x _ a _ b _ c _ ab ac bc xa xb xc
  simp [line, meet] at xa xb xc ⊢
  grind

/- The square 0-1-2-3-0, triangles 0-4-5 and 2-6-7,
   and two pendant edges at 1 and 3. The recursion colours from the right. -/
def vertices : List Vertex :=
  [(1,8), (3,9), (6,7), (4,5), (2,7), (2,6),
   (2,3), (1,2), (0,5), (0,4), (0,3), (0,1)]

theorem vertices_distinct : vertices.Nodup := by decide +kernel

end Stanley22
