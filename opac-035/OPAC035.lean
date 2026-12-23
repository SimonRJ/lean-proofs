module

public import Banff.Main

@[expose] public section

/-!
# OPAC-035: Are Banff quivers in class P?

Ervin–Jackson, *Answering two OPAC problems involving Banff quivers*,
Algebraic Combinatorics 7 (2024), 853–860 (Corollary 3.4): every nonempty
Banff quiver belongs to class `P`.

The shared formalisation lives in
[lean-proofs/opac-034](https://github.com/SimonRJ/lean-proofs/tree/main/opac-034),
which this project depends on; see that folder's README for statement fidelity
and the proof outline. This file re-exports the OPAC-035 theorem under its own name.
Nonemptiness is explicit: the empty quiver is Banff but is not in `P`
(the literature implicitly takes quivers to have `n ≥ 1` vertices).
-/

/-- **OPAC-035**: every nonempty Banff quiver is in class `P`. -/
theorem opac035_banff_subset_classP {W : Type} [Fintype W] [Nonempty W]
    {R : Banff.ClusterQuiver W} (h : Banff.IsBanff W R) :
    Banff.IsClassP W R :=
  Banff.banff_subset_classP h
