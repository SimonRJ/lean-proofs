fams = [
 ("famI","(i): `R2(u)` with `Q1(2u)`", [2,81,61,91,71], 1, "i = 0", "fl [0, p 0]", "fl [2 * p 0]", "fl [t 1]", "fl [t 0 / 2]"),
 ("famII","(ii): `R3(u, 0)` with `Q1(2u + 1)`", [3,81,61,91,71], 1, "i = 0", "fl [0, p 0, 0]", "fl [2 * p 0 + 1]", "fl [t 1]", "fl [t 0 / 2]"),
 ("famIII","(iii): `R3(2w, v + 1)` with `Q4(v, w)`", [3,20404,20244,20134,20304], 2, "i = 0", "fl [0, 2 * p 1, p 0 + 1]", "fl [0, 0, p 0, p 1]", "fl [t 2 - 1, t 1 / 2]", "fl [t 2, t 3]"),
 ("famV","(v): `R3(2w + 1, v + 1)` with `Q5(v, w, 0)`", [3,20185,20165,20285,20175], 2, "i = 0", "fl [0, 2 * p 1 + 1, p 0 + 1]", "fl [0, 0, p 0, p 1, 0]", "fl [t 2 - 1, t 1 / 2]", "fl [t 2, t 3]"),
 ("famVI","(vi): `R5(y3 + 1, y4, y5)` with `Q5(y3, y4, y5 + 1)`", [420295,20185,20165,20285,20175], 3, "i = 0", "fl [0, 0, p 0 + 1, p 1, p 2]", "fl [0, 0, p 0, p 1, p 2 + 1]", "fl [t 2 - 1, t 3, t 4]", "fl [t 2, t 3, t 4 - 1]"),
 ("famVII","(vii): `R5(0, z4, z5)` with `Q6a(0, z4, z5, 0)`", [420295,1196,1176,1296,1186], 2, "i = 0", "fl [0, 0, 0, p 0, p 1]", "fl [0, 0, 0, p 0, p 1, 0]", "fl [t 3, t 4]", "fl [t 3, t 4]"),
 ("famVIII","(viii): `P5(2k, y4, y5)` with `N6a(0, y4, y5, k)`", [101196,820295,101296,101186,720295], 3, "i = 1 ∨ i = 4", "fl [0, 0, 2 * p 0, p 1, p 2]", "fl [0, 0, 0, p 1, p 2, p 0]", "fl [t 2 / 2, t 3, t 4]", "fl [t 5, t 3, t 4]"),
 ("famIX","(ix): `N5(2k, y4, y5)` with `P6a(0, y4, y5, k)`", [823405,2011196,625505,925505,1021186], 3, "i = 1 ∨ i = 4", "fl [0, 0, 0, p 1, p 2, p 0]", "fl [0, 0, 2 * p 0, p 1, p 2]", "fl [t 5, t 3, t 4]", "fl [t 2 / 2, t 3, t 4]"),
 ("famX","(x): `P6b(w)` with `N6a(w1 + 1, ...)`", [101196,1021196,101296,101186,1011196], 4, "i = 1 ∨ i = 4", "fl [p 0, 0, 0, p 1, p 2, p 3]", "fl [p 0 + 1, 0, 0, p 1, p 2, p 3]", "fl [t 0, t 3, t 4, t 5]", "fl [t 0 - 1, t 3, t 4, t 5]"),
 ("famXI","(xi): `N6c(w)` with `P6a(w1 + 1, ...)`", [2023596,2011196,2024596,1023596,1021186], 4, "i = 1 ∨ i = 4", "fl [p 0 + 1, 0, 0, p 1, p 2, p 3]", "fl [p 0, 0, 0, p 1, p 2, p 3]", "fl [t 0 - 1, t 3, t 4, t 5]", "fl [t 0, t 3, t 4, t 5]"),
 ("famXII","(xii): `R6c(w)` with `Q6a(w1 + 3, ...)`", [2024496,1196,1176,1296,1186], 4, "i = 0", "fl [p 0, 0, 0, p 1, p 2, p 3]", "fl [p 0 + 3, 0, 0, p 1, p 2, p 3]", "fl [t 0, t 3, t 4, t 5]", "fl [t 0 - 3, t 3, t 4, t 5]"),
 ("famXIII","(xiii): `R6f(w)` with `Q6e(w1 + 2, ...)`", [2825596,2124596,1123596,2125596,2124586], 4, "i = 0", "fl [p 0, 0, 0, p 1, p 2, p 3]", "fl [p 0 + 2, 0, 0, p 1, p 2, p 3]", "fl [t 0, t 3, t 4, t 5]", "fl [t 0 - 2, t 3, t 4, t 5]"),
 ("famA0","(A, t1 = 0): `R7(0, t4, t5, t6, 0)` with `Q6a(1, t4, t5, t6)`", [7,1196,1176,1296,1186], 3, "i = 0", "fl [0, 0, 0, p 0, p 1, p 2, 0]", "fl [1, 0, 0, p 0, p 1, p 2]", "fl [t 3, t 4, t 5]", "fl [t 3, t 4, t 5]"),
 ("famA1","(A, t1 = 1): `R7(1, t4, t5, t6, 0)` with `Q6a(2, t4, t5, t6)`", [7,1196,1176,1296,1186], 3, "i = 0", "fl [1, 0, 0, p 0, p 1, p 2, 0]", "fl [2, 0, 0, p 0, p 1, p 2]", "fl [t 3, t 4, t 5]", "fl [t 3, t 4, t 5]"),
 ("famB","(B): `R7c(0, t4, t5, t6, 0)` with `Q6a(0, t4, t5, t6 + 1)`", [2121597,1196,1176,1296,1186], 3, "i = 0", "fl [0, 0, 0, p 0, p 1, p 2, 0]", "fl [0, 0, 0, p 0, p 1, p 2 + 1]", "fl [t 3, t 4, t 5]", "fl [t 3, t 4, t 5 - 1]"),
 ("famC0","(C, t1 = 0): `R7(3, t4, t5, t6, 0)` with `Q6e(0, t4, t5, t6)`", [7,2124596,1123596,2125596,2124586], 3, "i = 0", "fl [3, 0, 0, p 0, p 1, p 2, 0]", "fl [0, 0, 0, p 0, p 1, p 2]", "fl [t 3, t 4, t 5]", "fl [t 3, t 4, t 5]"),
 ("famC1","(C, t1 = 1): `R7(4, t4, t5, t6, 0)` with `Q6e(1, t4, t5, t6)`", [7,2124596,1123596,2125596,2124586], 3, "i = 0", "fl [4, 0, 0, p 0, p 1, p 2, 0]", "fl [1, 0, 0, p 0, p 1, p 2]", "fl [t 3, t 4, t 5]", "fl [t 3, t 4, t 5]"),
 ("famD","(D): `P5(2k + 1, y4, y5)` with `N7(0, y4, y5, k, 0)`", [10001197,820295,10001297,10001187,720295], 3, "i = 1 ∨ i = 4", "fl [0, 0, 2 * p 0 + 1, p 1, p 2]", "fl [0, 0, 0, p 1, p 2, p 0, 0]", "fl [t 2 / 2, t 3, t 4]", "fl [t 5, t 3, t 4]"),
 ("famE","(E): `N5(2k + 1, y4, y5)` with `P7a(0, y4, y5, k, 0)`", [823405,2022497,625505,925505,2022487], 3, "i = 1 ∨ i = 4", "fl [0, 0, 0, p 1, p 2, p 0, 0]", "fl [0, 0, 2 * p 0 + 1, p 1, p 2]", "fl [t 5, t 3, t 4]", "fl [t 2 / 2, t 3, t 4]"),
]
R7,R7c,R7c2=7,2121597,1221597
N7={0:10001197,2:10001297,3:10001187}; P7a={1:2022497,4:2022487}
Q7={1:100197,2:100177,3:100297,4:100187}
P7b={1:2021597,4:2021587}; E74={2:2122597,3:1121597}
Q79={1:22023597,2:11023597,3:12025597,4:22023587}; P79={1:12024597,4:12024587}
E84={2:12125597,3:11223597}; N89={0:12525597,2:22525597,3:12425597}; P94={1:12925597,4:11623597}; R99=60822597
def g7(name, desc, spec, mode):
    keys=[spec[r][0] for r in range(5)]
    phis=[];psis=[]
    for r in range(5):
        o=spec[r][1]
        a="p 0" if o==0 else "p 0 + %d"%o
        b="t 0" if o==0 else "t 0 - %d"%o
        if mode=='any':
            phis.append("fl [%s, 0, 0, p 1, p 2, p 3, p 4]"%a); psis.append("fl [%s, t 3, t 4, t 5, t 6]"%b)
        elif mode=='pos':
            phis.append("fl [%s, 0, 0, p 1, p 2, p 3, p 4 + 1]"%a); psis.append("fl [%s, t 3, t 4, t 5, t 6 - 1]"%b)
        else:
            phis.append("fl [%s, 0, 0, p 1, p 2, p 3, 0]"%a); psis.append("fl [%s, t 3, t 4, t 5]"%b)
    return (name,desc,keys,{'any':5,'pos':5,'zero':4}[mode],phis,psis)
Qs=lambda o:{r:(Q7[r],o) for r in range(1,5)}
gfams=[
 g7("famG1","(G1, t7 ≥ 1): `R7(s + 2)` with `Q7(s)`",{0:(R7,2),**Qs(0)},'pos'),
 g7("famG1p","(G1', t7 = 0): `R7(s + 5)` with `Q7(s + 3)`",{0:(R7,5),**Qs(3)},'zero'),
 g7("famG2","(G2, t7 ≥ 1): `N7(s + 1)` with `P7a(s)`",{0:(N7[0],1),1:(P7a[1],0),2:(N7[2],1),3:(N7[3],1),4:(P7a[4],0)},'pos'),
 g7("famG2p","(G2', t7 = 0): `N7(s + 2)` with `P7a(s + 1)`",{0:(N7[0],2),1:(P7a[1],1),2:(N7[2],2),3:(N7[3],2),4:(P7a[4],1)},'zero'),
 g7("famG3","(G3, t7 ≥ 1): `R7c(s)`, `P7b(s + 1)`, `E74(s)`",{0:(R7c,0),1:(P7b[1],1),2:(E74[2],0),3:(E74[3],0),4:(P7b[4],1)},'pos'),
 g7("famG3p","(G3', t7 = 0): `R7c(s + 1)`, `P7b(s + 2)`, `E74(s + 1)`",{0:(R7c,1),1:(P7b[1],2),2:(E74[2],1),3:(E74[3],1),4:(P7b[4],2)},'zero'),
 g7("famG4","(G4): `R7c'(s + 1)` with `Q79(s)`",{0:(R7c2,1),**{r:(Q79[r],0) for r in range(1,5)}},'any'),
 g7("famG5","(G5): `N89(s)`, `P79(s + 2)`, `E84(s + 1)`",{0:(N89[0],0),1:(P79[1],2),2:(E84[2],1),3:(E84[3],1),4:(P79[4],2)},'any'),
 g7("famG6","(G6): `R99(s)`, `P94(s + 1)`, `N89(s + 2)`",{0:(R99,0),1:(P94[1],1),2:(N89[2],2),3:(N89[3],2),4:(P94[4],1)},'any'),
 ("famG1pp","(G1'', t7 = 0): `R7(2, t4, t5, t6, 0)` with `Q7(0, t4, t5, t6, 0)`",[R7]+[Q7[r] for r in range(1,5)],3,
   ["fl [2, 0, 0, p 0, p 1, p 2, 0]"]+["fl [0, 0, 0, p 0, p 1, p 2, 0]"]*4, ["fl [t 3, t 4, t 5]"]*5),
]
def nest(es, v):
    return "if %s = 0 then %s else if %s = 1 then %s else if %s = 2 then %s else if %s = 3 then %s else %s"%(v,es[0],v,es[1],v,es[2],v,es[3],es[4])
import json
gfams += [tuple(f) for f in json.load(open('/home/claude/work/d8fams.json'))]
for (name,desc,keys,np,phis,psis) in gfams:
    fams.append((name,desc,keys,np,None,phis,psis,None,None))

out=['''/-
The twelve cross-size cycle families (cascade steps (i)–(xiii)) as `Fam`s, and the rule
`starPerm` + same-size cycles + these families (draft, local only). Generated by
`scripts/gen_fams.py`.
-/
import OPAC001.CrossFam
import OPAC001.SameCycles7
import OPAC001.SameCycles8

namespace OPAC001
namespace InertFive

theorem fl_ext {l : List ℕ} {n : ℕ} {p : ℕ → ℕ} (hp : Supp n p) (hn : l.length = n)
    (h : ∀ j < n, l.getD j 0 = p j) : fl l = p := by
  funext j
  by_cases hj : j < n
  · exact h j hj
  · rw [hp j (by omega)]; exact List.getD_eq_default _ _ (by omega)

theorem supp_fl' (l : List ℕ) (n : ℕ) (h : l.length = n) : Supp n (fl l) := h ▸ supp_fl l

theorem not_sameDom7_of_famDom {F : Fam} (hk : ∀ i < 5, F.key i ∉ Seven.keys) {n : ℕ}
    {p : Nat.Partition n} (h : FamDom F p) : ¬ Seven.SameDom p := by
  obtain ⟨i, hi, hpc⟩ := h
  intro hs
  exact hk i hi (hpc.2.2.1 ▸ hs.2.2)

theorem not_sameDom8_of_famDom {F : Fam} (hk : ∀ i < 5, F.key i ∉ Eight.keys) {n : ℕ}
    {p : Nat.Partition n} (h : FamDom F p) : ¬ Eight.SameDom p := by
  obtain ⟨i, hi, hpc⟩ := h
  intro hs
  exact hk i hi (hpc.2.2.1 ▸ hs.2.2)

theorem keys_disj {F G : Fam} (hF : F.Good) (hG : G.Good) (h : ∀ i < 5, ∀ j < 5, F.key i ≠ G.key j)
    {n : ℕ} {p : Nat.Partition n} (hf : FamDom F p) : ¬ FamDom G p :=
  famDom_disj hF hG (fun i hi j hj hk => absurd hk (h i hi j hj)) hf
''']
for name,desc,keys,np,cond,phiA,phiB,psiA,psiB in fams:
    if cond is None:
        phidef=nest(phiA,'i'); psidef=nest(phiB,'i')
    else:
        phidef="if %s then %s else %s"%(cond,phiA,phiB); psidef="if %s then %s else %s"%(cond,psiA,psiB)
    same8proof = "by decide +kernel" if any(k%10==8 for k in keys) else "by\n  intro i hi h\n  have h8 := (Eight.good_keys _ h).1\n  interval_cases i <;> exact absurd h8 (by decide)"
    out.append(f'''
/-- Step {desc}. -/
def {name} : Fam where
  key := fun i => {keys}.getD i 0
  np := {np}
  phi := fun i p => {phidef}
  psi := fun i t => {psidef}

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
    rcases Nat.lt_or_ge j 8 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {{decide := true}}) [{name}, Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, {name}, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

theorem {name}_notSame : ∀ i < 5, {name}.key i ∉ keys := by decide +kernel

theorem {name}_notSame7 : ∀ i < 5, {name}.key i ∉ Seven.keys := by decide +kernel

theorem {name}_notSame8 : ∀ i < 5, {name}.key i ∉ Eight.keys := {same8proof}
''')
# union chain
out.append('''
/-! ### Everything together -/
''')
prev="starSameRP k"
domstr="(SD5 p ∨ SameDom p)"
names=[f[0] for f in fams]
for idx,(name,*_r) in enumerate(fams):
    keysA=set(fams[idx][2])
    facts=[f"have hs := not_sd5_of_famDom h", f"have hm := not_sameDom_of_famDom {name}_notSame h"]
    for j in range(idx):
        other=fams[j][0]; keysB=set(fams[j][2])
        if keysA & keysB:
            facts.append(f"""have h{j} : ¬ FamDom {other} p := famDom_disj {name}_good {other}_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e0 := congrFun heq 0; have e1 := congrFun heq 1; have e2 := congrFun heq 2
             have e3 := congrFun heq 3; have e4 := congrFun heq 4; have e5 := congrFun heq 5
             have e6 := congrFun heq 6; have e7 := congrFun heq 7
             simp [{name}, {other}, fl] at e0 e1 e2 e3 e4 e5 e6 e7 <;> omega)) h""")
        else:
            facts.append(f"have h{j} : ¬ FamDom {other} p := keys_disj {name}_good {other}_good (by decide) h")
    body="\n      ".join(facts)
    out.append(f'''/-- The rule with families up to step {name}. -/
def cas{idx} (k : ℕ) : RankPerm5 (5 * k + 4) :=
  ({prev}).union (famRP {name}_good _) fun p h hr => by
      {body}
      change {domstr} at hr
      tauto
''')
    prev=f"cas{idx} k"
    domstr=f"({domstr} ∨ FamDom {name} p)"
lastc=f"cas{len(fams)-1}"
haves="\n  ".join(f"have h{j} : ¬ FamDom {f[0]} p := fun hf => not_sameDom7_of_famDom {f[0]}_notSame7 hf h" for j,f in enumerate(fams))
out.append(f'''/-- Add the 1,599 same-size cycles at Durfee size 7. -/
def casAll (k : ℕ) : RankPerm5 (5 * k + 4) :=
  ({lastc} k).union (Seven.sameRP _) fun p h hr => by
  have hs := Seven.not_sd5_of_sameDom h
  have hm : ¬ SameDom p := fun hm => by
    have h' : Seven.SameIn (sortedParts p) := h
    have hm' : SameIn (sortedParts p) := hm
    unfold Seven.SameIn at h'
    unfold SameIn at hm'
    obtain ⟨h1, -⟩ := h'
    obtain ⟨h2, -⟩ := hm'
    omega
  {haves}
  change {domstr} at hr
  tauto

''')
haves8="\n  ".join(f"have h{j} : ¬ FamDom {f[0]} p := fun hf => not_sameDom8_of_famDom {f[0]}_notSame8 hf h" for j,f in enumerate(fams))
out.append(f'''/-- Add the 14,824 same-size cycles at Durfee size 8. -/
def casAll8 (k : ℕ) : RankPerm5 (5 * k + 4) :=
  (casAll k).union (Eight.sameRP _) fun p h hr => by
  have h' : Eight.SameIn (sortedParts p) := h
  have hs := Eight.not_sd5_of_sameDom h
  have hm : ¬ SameDom p := fun hm => by
    have hm' : SameIn (sortedParts p) := hm
    unfold Eight.SameIn at h'
    unfold SameIn at hm'
    obtain ⟨h1, -⟩ := h'
    obtain ⟨h2, -⟩ := hm'
    omega
  have h7 : ¬ Seven.SameDom p := fun hm => by
    have hm' : Seven.SameIn (sortedParts p) := hm
    unfold Eight.SameIn at h'
    unfold Seven.SameIn at hm'
    obtain ⟨h1, -⟩ := h'
    obtain ⟨h2, -⟩ := hm'
    omega
  {haves8}
  change ({domstr} ∨ Seven.SameDom p) at hr
  tauto

''')
out.append(f'''/-- **For every `n = 5k + 4`:** `starPerm`, the same-size region cycles (Durfee 3 to 7), the
twelve cross-size families (i)–(xiii), the Durfee 6/7 families A–E and the Durfee 7 families
G1–G6 together are an explicit permutation of order 5 that raises Dyson's rank by 1 modulo 5 on
every partition it moves; so those partitions are equidistributed. -/
theorem cascade_equidistributed (k : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {{p : Nat.Partition (5 * k + 4) // (casAll8 k).dom p}} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {{p : Nat.Partition (5 * k + 4) // (casAll8 k).dom p}} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card :=
  (casAll8 k).equidistributed x y

theorem cascade_pow (k : ℕ) : (casAll8 k).perm ^ 5 = 1 := (casAll8 k).pow

end InertFive
end OPAC001
''')
open('OPAC001/CrossFams.lean','w').write("".join(out))
