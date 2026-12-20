"""Write OPAC001/CascSeven.lean: the first m = 7 cross-size families and the combined rule."""
FAMS = [
  # name, doc, keys, np, A (positions using the first phi/psi), phiA, psiA, phiB, psiB
  ('famM1', 'Family M1 as a `Fam`: the Durfee-3 trio `T₃(u, 0)` with the Durfee-2 piece.',
   [10203, 2000003, 60302, 90402, 70302, 90502, 1000003], 1, [0, 1, 6],
   'fl [0, p 0, 0]', 'fl [t 1]', 'fl [0, p 0]', 'fl [t 1]'),
  ('famF1', '`G(t₁ + 1, t₂)` with `T₃(t₁, t₂ + 1)` (one block of 2s traded for one block of 3s).',
   [10203, 2000003, 9000103, 6000103, 9000203, 7000103, 1000003], 2, [0, 1, 6],
   'fl [0, p 0, p 1 + 1]', 'fl [t 1, t 2 - 1]', 'fl [0, p 0 + 1, p 1]', 'fl [t 1 - 1, t 2]'),
  ('famF2', '`G(0, t₂)` with the Durfee-4 trio `T₄(t₂)`.',
   [20104, 2000004, 9000103, 6000103, 9000203, 7000103, 1000004], 1, [0, 1, 6],
   'fl [0, 0, p 0, 0]', 'fl [t 2]', 'fl [0, 0, p 0]', 'fl [t 2]'),
  ('famF3', 'Corner size 26: the Durfee-4 defect with the Durfee-5 defect at `t₄ = 0`.',
   [102020104, 205, 102020204, 205000004, 201000604, 202000904, 105], 2, [1, 6],
   'fl [0, 0, p 0, p 1, 0]', 'fl [t 2, t 3]', 'fl [0, 0, p 0, p 1]', 'fl [t 2, t 3]'),
  ('famF4a', 'Corner size 33, first cycle.',
   [20000000705, 20000010205, 902000304, 901020004, 901000504, 902020004, 10000020105], 2, [0, 1, 6],
   'fl [0, 0, p 0, p 1, 0]', 'fl [t 2, t 3]', 'fl [0, 0, p 0, p 1]', 'fl [t 2, t 3]'),
  ('famF4b', 'Corner size 33, second cycle.',
   [20001000005, 20000020105, 20002000005, 902010004, 902000404, 20000000605, 20000010105], 2, [0, 1, 2, 5, 6],
   'fl [0, 0, p 0, p 1, 0]', 'fl [t 2, t 3]', 'fl [0, 0, p 0, p 1]', 'fl [t 2, t 3]'),
]
TOP = [1401, 1301, 1201, 1101, 1001, 202, 90302, 102, 80302]
out = ['''/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The first cross-size cycle families for `m = 7`, and the combined rule

After `starPerm7`, the top cycle and the same-size cycles (Durfee size ≤ 5), the leftovers form
a boundary-splitting cascade. `G` is the Durfee-3 defect with remainders `(1, 0, 3)` and ranks
`2, 3, 4, 5`; `T₃` and `T₄` are the trios with ranks `0, 1, 6` at Durfee sizes 3 and 4.

* `famM1`: `T₃(u, 0)` with the Durfee-2 piece (family M1, now as a `Fam`);
* `famF1`: `G(t₁ + 1, t₂)` with `T₃(t₁, t₂ + 1)`;
* `famF2`: `G(0, t₂)` with `T₄(t₂)`;
* `famF3`, `famF4a`, `famF4b`: the Durfee-4 and Durfee-5 defects of corner sizes 26 and 33, the
  Durfee-5 points taken with no blocks of part size 5.

`casc7 k` joins all of these with `starPerm7`, the top cycle and the same-size cycles. It matches
every partition of `7k + 5` for `n ≤ 33` (checked by computer; Lean proves it is a permutation of
order 7 with rank +1 on its domain, for every `k`).
-/
import OPAC001.CrossFamSeven

namespace OPAC001
namespace InertSeven

/-! ### The top cycle's region codes -/

def topCodes : List ℕ := ''' + repr(TOP) + '''

set_option maxRecDepth 10000 in
theorem top7_code {k : ℕ} {p : Nat.Partition (7 * k + 5)} (hp : p ∈ topCycle7 k) :
    codeOf (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) ∈ topCodes := by
  simp only [topCycle7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  have hhook : ∀ j (hj : j ≤ 4), codeOf (durf (sortedParts (hook7 k j hj)))
      (armOf (sortedParts (hook7 k j hj))) (legOf (sortedParts (hook7 k j hj))) ∈ topCodes := by
    intro j hj
    unfold hook7
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_hookA _ _), legOf_dlist _ (supp_hookB _)]
    rw [codeOf_congr (a' := fl [4 - j]) (b' := fl [j]) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp only [hookA_zero, hookB_zero, fl, List.getD_cons_zero]; omega)]
    interval_cases j <;> decide
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hhook _ _
  · unfold part1
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (show Supp 2 (p1A k) from supp_f2 _ _),
      legOf_dlist _ (show Supp 2 (p1B k) from supp_f2 _ _)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [codeOf_congr (a' := fl [1, 0]) (b' := fl [0, 0]) (fun i hi => by
        interval_cases i <;> simp [p1A, p1B, fl, h] <;> omega)]
      decide
    · rw [codeOf_congr (a' := fl [0, 3]) (b' := fl [2, 0]) (fun i hi => by
        interval_cases i <;> simp [p1A, p1B, fl, h] <;> omega)]
      decide
  · exact hhook _ _
  · exact hhook _ _
  · exact hhook _ _
  · exact hhook _ _
  · unfold part6
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (show Supp 2 (p6A k) from supp_f2 _ _),
      legOf_dlist _ (show Supp 2 (p6B k) from supp_f2 _ _)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [codeOf_congr (a' := fl [0, 0]) (b' := fl [1, 0]) (fun i hi => by
        interval_cases i <;> simp [p6A, p6B, fl, h] <;> omega)]
      decide
    · rw [codeOf_congr (a' := fl [0, 2]) (b' := fl [2, 1]) (fun i hi => by
        interval_cases i <;> simp [p6A, p6B, fl, h] <;> omega)]
      decide

theorem not_top_of_famDom {F : Fam} (hk : ∀ i < 7, F.key i ∉ topCodes) {k : ℕ}
    {p : Nat.Partition (7 * k + 5)} (h : FamDom F p) : p ∉ topCycle7 k := fun ht => by
  obtain ⟨i, hi, hpc⟩ := h
  exact hk i hi (hpc.2.2.1 ▸ top7_code ht)
''']
for name, doc, keys, np, A, phiA, psiA, phiB, psiB in FAMS:
    cond = ' ∨ '.join(f'i = {a}' for a in A)
    out.append(f'''
/-- {doc} -/
def {name} : Fam where
  key := fun i => {keys}.getD i 0
  np := {np}
  phi := fun i p => if {cond} then {phiA} else {phiB}
  psi := fun i t => if {cond} then {psiA} else {psiB}

set_option maxRecDepth 10000 in
theorem {name}_good : {name}.Good where
  key := by decide +kernel
  dist := by decide
  rank := by decide +kernel
  psi_phi := by
    intro i hi p hp
    interval_cases i
    all_goals
      refine fl_ext hp rfl ?_
      intro j hj
      simp only [{name}] at hj
      interval_cases j <;> simp [{name}, fl] <;> omega
  supp_psi := by
    intro i hi t
    simp only [{name}]; split_ifs <;> exact supp_fl' _ _ rfl
  supp_phi := by
    intro i hi p
    interval_cases i <;> exact supp_fl' _ _ (by simp [{name}, Fam.dd, dig])
  low_phi := by
    intro i hi p j hl
    rcases Nat.lt_or_ge j 7 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {{decide := true}}) [{name}, InertFive.Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, {name}, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

set_option maxRecDepth 100000 in
theorem {name}_notSame : ∀ i < 7, {name}.key i ∉ keys := by
  intro i hi
  interval_cases i <;> exact not_key_of_look (by decide +kernel)

theorem {name}_notTop : ∀ i < 7, {name}.key i ∉ topCodes := by decide
''')
# disjointness tactic between families
def disj(f, g):
    return f'''famDom_disj {f}_good {g}_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [{f}, {g}, fl] at e1 e2 <;> omega)) h'''
out.append('''
/-! ### The combined rule -/

/-- `starPerm7`, the top cycle and the same-size cycles. -/
def casc0 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (base7 k).union (sameRP _) fun p hs hb => by
    rcases hb with h | h
    · exact not_sd7_of_sameDom hs h
    · exact top7_not_same h hs
''')
prev = ['SameDom p']
dom = '((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p)'
names = [f[0] for f in FAMS]
for i, name in enumerate(names):
    lines = [f'      have hs := not_sd7_of_famDom h',
             f'      have ht := not_top_of_famDom {name}_notTop h',
             f'      have hm := not_sameDom_of_famDom {name}_notSame h']
    for j, other in enumerate(names[:i]):
        lines.append(f'      have h{j} : ¬ FamDom {other} p := {disj(name, other)}')
    body = '\n'.join(lines)
    out.append(f'''
/-- The rule up to `{name}`. -/
def casc{i + 1} (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (casc{i} k).union (famRP {name}_good _) fun p h hr => by
{body}
      change {dom} at hr
      tauto
''')
    dom = f'({dom} ∨ FamDom {name} p)'
n = len(names)
out.append(f'''
/-- **The combined `m = 7` rule** on the partitions of `7k + 5`. -/
def casc7 (k : ℕ) : RankPermM 7 (7 * k + 5) := casc{n} k

/-- **For every `n = 7k + 5`:** the combined rule is a permutation of order 7 that raises the
rank by 1 modulo 7 on what it moves; those partitions are equidistributed. -/
theorem casc7_equidistributed (k : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {{p : Nat.Partition (7 * k + 5) // (casc7 k).dom p}} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {{p : Nat.Partition (7 * k + 5) // (casc7 k).dom p}} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card :=
  (casc7 k).equidistributed x y

theorem casc7_pow (k : ℕ) : (casc7 k).perm ^ 7 = 1 := (casc7 k).pow

end InertSeven
end OPAC001
''')
open('/home/claude/opac-001/OPAC001/CascSeven.lean', 'w').write(''.join(out))
print('written')
