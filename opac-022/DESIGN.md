# OPAC-021/022 formalisation design (coordinator spec)

Read first: ~/workspace/projects/opac-021-022-statement-audit.md and
~/workspace/projects/opac-021-022-proof-design.md (full details, invariant
list I0-I6, gap repairs). This file fixes interfaces so module workers
don't clash. Project: ~/workspace/projects/opac-021-022-greene-lean,
Lean/Mathlib v4.37.1, library GreeneKleitman. Build check for a single
file: `cd ~/workspace/projects/opac-021-022-greene-lean && export
PATH="$HOME/.elan/bin:$PATH" && lake env lean GreeneKleitman/<File>.lean`
(needs dependencies built: run `lake build GreeneKleitman.Basic` style
target or full `lake build` once). No sorry/admit/native_decide in any
committed file. Module header style: `module`, `public import ...`,
`@[expose] public section`, namespace GreeneKleitman.

## Existing Basic.lean (do not change definitions without coordinator OK)
GreeneData n (lt, C, axioms), Adjacentable, HOrdered, asc, IsDesc, desc,
SemiOverlapping, A', D' (sSup of achievable sums, families Fin k → List),
lam, mu, IsConjugate (provisional), localizedData, classicalData.

## Final theorem statements (Main.lean, to assemble)
For D : GreeneData n:
- Antitone D.lam, Antitone D.mu
- ∑ i in range n, D.lam i = n, ∑ i in range n, D.mu i = n
- ∀ i ≥ n, D.lam i = 0 ∧ D.mu i = 0
- ∀ q, D.mu q = #{i < n | q < D.lam i}   (conjugacy, 0-indexed)
OPAC-022 = this theorem (Lu Thm 2.1). OPAC-021 = Corollary 7.1 for
σ : Equiv.Perm (Fin n): A* k := (localizedData σ).A' k identified with
max asc-sum over k disjoint subsequences (definitionally A' of localized
data; bridge lemma to subsequence formulation if needed for fidelity),
D* k := max over monotone cuts Fin (k+1) → Fin (n+1) of sum of desc of
blocks; prove D* k = (localizedData σ).D' k, hence gains conjugate.
Also general-h wrapper optional if cheap: data on α with h : α ≃ Fin n
transported to GreeneData n — include if straightforward, else document
reindexing in README (statement for Fin n data + localized/classical
constructors is faithful: any Lu data reindexes to this form).

## Modules and interfaces
1. Prelim.lean (imports Basic): sSup attainment for nonempty bounded
   subsets of ℕ; asc ≤ length, asc eq length - nonascents (nonempty),
   asc_pos_of_ne, chain nodup + pairwise C for earlier/later, desc ≤
   length, desc monotone sublist, desc_eq_length_iff, optimal desc
   sublist exists; A'/D' attainment (exists optimal family), A'0=D'0=0,
   A' k ≤ n, D' k ≤ n, monotone, A' n = n, D' n = n, A' k = n for k≥n
   (likewise D'), lam/mu zero beyond n given monotonicity+bound... (only
   what follows easily; final antitone from trajectory).
2. Inequality.lean (imports Prelim): ∀ v p, D.A' v + D.D' p ≤ n + v*p.
   Via optimal families + injection argument (design §5.1).
3. Flow.lean (imports Basic): Vertex inductive (src|top i|bot i|snk),
   edge/cost definitions, State structure (f : Vertex → Vertex → Bool,
   pot : Vertex → ℤ), derived covered/start/end/link, value v, cost,
   invariants I0 I1 I2 I3 as Props, initial state, I4 structure lemmas
   (pred/succ uniqueness, starts=ends count, cost formula), matching
   encode/decode + A'flow definition and A' = A'flow bridge may go in
   Bridges.lean instead — Flow.lean defines A'flow k := max -cost over
   flows value ≤ k satisfying I0-flow part only.
4. Optimality.lean (imports Flow): CS comparison cost f' - cost f ≥
   σ (v' - v); -cost f = A'flow v at states satisfying I0+I1 with q≥0
   (v<n case) etc.
5. Residual.lean (imports Flow): residual relation, X reachability,
   rt/rb, predecessor lemmas, link rt↔rb, NoBadReach, simple path
   extraction (nodup chain from ReflTransGen).
6. Step.lean (imports Residual, Optimality): step function (augment
   toggle / potential raise / fixed at v=n), preservation of I0-I3,
   v/q/cost changes, P_q definition + I6 preservation needs Counting —
   put P_q + drop lemma in Counting.lean (imports Residual), Step
   imports Counting for I6.
7. Counting.lean: P_q, level labelling D'label + D'label ≥ P_q,
   D' = D'label bridge (or Bridges), drop lemma P_{q-1}' ≥ P_q - v.
8. Trajectory.lean (imports Step, Inequality, Bridges): iterates,
   termination T ≤ 2n+1, sandwich equality at visited states, grid
   lemma, increments A'/D', antitone lam/mu, sums, conjugacy.
9. Bridges.lean (imports Prelim, Flow): A' = A'flow (path decomposition),
   D' = D'label.
10. Cor71.lean (imports Main-ish/Trajectory): D* cuts = D' localized,
    opac021 theorem.
11. Main.lean: assemble opac022, opac021, classical corollary optional.

Workers: own exactly one file, state interface assumptions explicitly in
file header, prove everything in that file (no sorry). If an interface
lemma from another module is needed but not yet available, define your
file to import it and report the exact statement needed — coordinator
will sequence. Prefer self-contained files importing only Basic/Prelim/
Flow as specified.
