/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Coverage of the `m = 7` rule for small `n`: the list-level condition

`casc7_total`: for `n = 7k + 5 ≤ 33` the combined rule `casc7` moves **every** partition of `n`,
so for these `n` it is a complete rank-cycling permutation of order 7.

The proof enumerates all partitions with the verified list enumeration `gen` and checks, by a
kernel computation (`decide +kernel`, no `native_decide`), that each one is moved by starPerm,
by the top cycle, by a same-size cycle or by one of the six cross-size families.
For same-size cycles the region code is looked up in `codes7`, a short list of table keys in table
order; `codes7_isSub` checks once that it is a sublist of the key list.

This is a statement about finitely many `n`. It is **not** a proof for all `n`; OPAC-001 remains
open.
-/
import OPAC001.CascSeven
import OPAC001.Enumerate
import OPAC001.Density

namespace OPAC001

theorem sortedParts_mem_gen {n : ℕ} (p : Nat.Partition n) : sortedParts p ∈ gen n n n := by
  refine mem_gen_of_valid n n n _ ⟨sortedParts_sorted p,
    fun x hx => ⟨sortedParts_pos p x hx, ?_⟩, sortedParts_sum p⟩ le_rfl
  rw [← sortedParts_sum p]; exact List.le_sum_of_mem hx

theorem sortedParts_injective {n : ℕ} {p q : Nat.Partition n}
    (h : sortedParts p = sortedParts q) : p = q :=
  Nat.Partition.ext (by rw [← coe_sortedParts p, h, coe_sortedParts])

/-- Splitting an enumeration by its largest part: to check `P` on `gen (f + 1) k n` it suffices
to check `P (j :: t)` for each largest part `j` and each `t ∈ gen f j (n - j)`. -/
theorem gen_split {P : List ℕ → Prop} {f k n : ℕ} (hn : n ≠ 0)
    (h : ∀ j, 1 ≤ j → j < 1 + min k n → ∀ t ∈ gen f j (n - j), P (j :: t)) :
    ∀ l ∈ gen (f + 1) k n, P l := by
  intro l hl
  simp only [gen, hn, if_false, List.mem_flatMap, List.mem_range'_1, List.mem_map] at hl
  obtain ⟨j, ⟨hj1, hj2⟩, t, ht, rfl⟩ := hl
  exact h j hj1 hj2 t ht

namespace InertSeven

/-- Region codes of same-size table keys met by partitions of `n ≤ 33`, in table order. -/
def codes7 : List ℕ := [7000203, 1090103, 1060103, 1090203, 1070103, 2090203, 1080103, 8000103, 2080103, 8000203, 2090103, 2060103, 6000203, 2070103, 8080303, 9090503, 8090303, 8060303, 9090303, 8070303, 8090503, 9070303, 12001803, 9080303, 13001803, 12001603, 9060303, 12001703, 13002003, 13001703, 12001503, 14001703, 13001503, 12002003, 13001603, 14001903, 14001603, 14002003, 16010003, 16000403, 14001803, 14001503, 18010003, 18000403, 16000303, 19000403, 17000303, 17010003, 17000403, 20000503, 19000303, 19010003, 20000303, 20010003, 20000403, 18000303, 10204, 804, 20204, 904, 604, 10104, 704, 1030904, 180004, 150004, 190004, 160004, 200004, 170004, 1040804, 3020504, 1040904, 1030704, 1050904, 1030804, 3010504, 1050704, 4010504, 1050804, 1040604, 2050804, 1040704, 3020404, 2040704, 4020404, 2040804, 3030004, 3010404, 1050604, 4010404, 2050604, 5010404, 2050704, 4020504, 3020304, 2040604, 4020304, 3050004, 5020304, 3010304, 5010504, 4010304, 3040004, 5010304, 4040004, 101000904, 4050004, 5020404, 5050004, 4030004, 101000804, 5030004, 102000804, 5040004, 6000104, 9000204, 5020504, 102000704, 7000204, 105000004, 8000204, 100021004, 100021404, 6000204, 104000004, 8000104, 201000804, 9000104, 102000904, 101000704, 7000104, 201000704, 100021204, 202000704, 100021304, 201000904, 102000604, 100021104, 202000604, 101020204, 204000004, 101000604, 202000804, 103000004, 101020104, 203000004, 1181204, 1201404, 1191204, 1171104, 1201204, 1171204, 1191404, 1191104, 5200204, 1201104, 3160204, 3200204, 1181104, 5190204, 3180204, 12050104, 3190204, 3170104, 4200104, 3170204, 11050104, 3190104, 13040104, 3200104, 13050104, 10050104, 3180104, 12040104, 4180104, 108020404, 4190104, 14040104, 11040104, 4170104, 107020404, 14050204, 500031804, 10040104, 108020504, 106020404, 14050104, 401030504, 212000104, 500041704, 213000104, 210000104, 214000104, 211000104, 402030404, 500042004, 500051604, 301030404, 500041804, 301030504, 500032004, 500031704, 500051904, 501030504, 401030304, 500051704, 401030404, 500051804, 500041604, 502050504, 501040404, 500031504, 501040504, 402030304, 501050504, 500051504, 701000504, 501050304, 500052004, 501050404, 500031604, 502050404, 501030404, 702000404, 502030404, 601010004, 502040404, 500041504, 601000504, 501040304, 800001704, 502040304, 700010604, 502050304, 501030304, 701000404, 502030304, 801000404, 800010804, 800001804, 601000404, 602010004, 702000304, 700010804, 802000304, 802010004, 801000504, 700030104, 700010704, 800001604, 702010004, 900001604, 900002004, 802000404, 701000304, 701010004, 800030104, 800002004, 900020904, 900010704, 900001704, 800001504, 800010604, 801000304, 800010704, 900030104, 900020604, 900040104, 900010804, 900001804, 900001504, 801010004, 901000304, 901010004, 901000404, 900020704, 900050104, 900020804, 900010604, 41205, 1010905, 41305, 41005, 51305, 41105, 1010805, 51105, 1020805, 51205, 1020905, 1010705, 51005, 1020705, 1040205, 2010805, 1010605, 1030105, 1020605, 1030205, 2010705, 1050105, 2020705, 1050205, 2010905, 2010605, 1040105, 2020605, 2030205, 4020005, 2040205, 2020805, 2050205, 2020905, 3020005, 2040105, 5010005, 2050105, 3000305, 3010005, 2030105, 4010005, 3000505, 100001305, 4000505, 5020005, 5000505, 3000405, 100001205, 4000405, 102000205, 5000405, 100001405, 100001105, 4000305, 101000205, 5000305, 200001205, 100001005, 200001305, 101000105, 100020305, 102000105, 100020405, 201000205, 100020505, 202000205, 200001005, 200001405, 200001105, 10000000805, 202000105, 10000000905, 10000000605, 10000010105, 10000000705, 201000105, 10002000005, 10000020205, 20000000805, 20000020205, 20000000905, 10001000005, 10000010205]

theorem codes7_isSub : codes7.isSublist keys = true := by decide +kernel

theorem mem_keys_of_codes7 {x : ℕ} (h : x ∈ codes7) : x ∈ keys :=
  (List.isSublist_iff_sublist.1 codes7_isSub).subset h

/-- Same-size membership through the short list `codes7`. -/
def SameW (l : List ℕ) : Prop :=
  durf l ≤ 9 ∧ Res7 (durf l) (armOf l) (legOf l) ∧ codeOf (durf l) (armOf l) (legOf l) ∈ codes7

instance : DecidablePred SameW := fun l => by unfold SameW; infer_instance

/-- The sorted parts of the seven partitions of the top cycle. -/
def topLs (k : ℕ) : List (List ℕ) :=
  [dlist 1 (hookA (7 * k + 5) 2) (hookB 2), dlist 2 (p1A k) (p1B k),
    dlist 1 (hookA (7 * k + 5) 1) (hookB 1), dlist 1 (hookA (7 * k + 5) 4) (hookB 4),
    dlist 1 (hookA (7 * k + 5) 0) (hookB 0), dlist 1 (hookA (7 * k + 5) 3) (hookB 3),
    dlist 2 (p6A k) (p6B k)]

theorem top_of_topLs {k : ℕ} {p : Nat.Partition (7 * k + 5)} (h : sortedParts p ∈ topLs k) :
    p ∈ topCycle7 k := by
  simp only [topLs, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [topCycle7, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl (sortedParts_injective (h.trans (sortedParts_ofData _).symm))
  · exact Or.inr (Or.inl (sortedParts_injective (h.trans (sortedParts_ofData _).symm)))
  · exact Or.inr (Or.inr (Or.inl (sortedParts_injective (h.trans (sortedParts_ofData _).symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (sortedParts_injective (h.trans (sortedParts_ofData _).symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (sortedParts_injective (h.trans (sortedParts_ofData _).symm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (sortedParts_injective (h.trans (sortedParts_ofData _).symm)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (sortedParts_injective (h.trans (sortedParts_ofData _).symm)))))))

/-- The list-level coverage condition. -/
def CovL (k : ℕ) (l : List ℕ) : Prop :=
  ¬ Res7 (durf l) (armOf l) (legOf l) ∨ SameW l ∨ l ∈ topLs k ∨ InFam famM1 l ∨
    InFam famF1 l ∨ InFam famF2 l ∨ InFam famF3 l ∨ InFam famF4a l ∨ InFam famF4b l

instance (k : ℕ) : DecidablePred (CovL k) := fun l => by unfold CovL; infer_instance

theorem dom_of_covL {k : ℕ} (p : Nat.Partition (7 * k + 5)) (h : CovL k (sortedParts p)) :
    (casc7 k).dom p := by
  have hp : sortedParts p =
      dlist (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) :=
    (dlist_sortedParts p).symm
  show ((((((((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p) ∨ FamDom famM1 p) ∨ FamDom famF1 p) ∨
    FamDom famF2 p) ∨ FamDom famF3 p) ∨ FamDom famF4a p) ∨ FamDom famF4b p)
  rcases h with h | h | h | h | h | h | h | h | h
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_)))))))
    exact Decidable.not_not.1 fun hs => h ((not_sd7_iff p hp (armOf_supp _) (legOf_supp _)).1 hs)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨h.1, h.2.1, mem_keys_of_codes7 h.2.2⟩))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (top_of_topLs h))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end InertSeven

end OPAC001
