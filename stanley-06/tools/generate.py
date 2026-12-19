# Regenerates cert.json + CheckerV4.lean (see report). Deterministic seeds.
import itertools, json, random
from collections import defaultdict, deque
facets=[{1,3,7,9},{1,4,7,9},{4,7,8,9},{6,7,8,9},{3,6,7,9},{3,6,7,8},{3,5,7,8},{3,5,6,8},{1,4,7,8},{0,1,7,8},{0,1,4,8},{0,1,2,7},{1,2,3,7},{2,3,5,7},
{1,3,10,12},{1,4,10,12},{4,10,11,12},{6,10,11,12},{3,6,10,12},{3,6,10,11},{3,5,10,11},{3,5,6,11},{1,4,10,11},{0,1,10,11},{0,1,4,11},{0,1,2,10},{1,2,3,10},{2,3,5,10},
{1,3,13,15},{1,4,13,15},{4,13,14,15},{6,13,14,15},{3,6,13,15},{3,6,13,14},{3,5,13,14},{3,5,6,14},{1,4,13,14},{0,1,13,14},{0,1,4,14},{0,1,2,13},{1,2,3,13},{2,3,5,13}]
def mask(s):
    m=0
    for v in s: m|=1<<v
    return m
facet_masks=[mask(f) for f in facets]
faces=set()
for F in facet_masks:
    sub=F
    while True:
        faces.add(sub)
        if sub==0: break
        sub=(sub-1)&F
faces=sorted(faces, key=lambda m:(bin(m).count('1'),m))
def pc(m): return bin(m).count('1')
def verts(m): return [v for v in range(16) if m>>v&1]
def isface(m): return any(m & ~F ==0 for F in facet_masks)
def link_faces(a): return [m for m in faces if m&a==0 and isface(m|a)]
def collapse_matching(link, rng=None):
    remaining=set(link); pairs=[]
    while remaining:
        maximal=[m for m in remaining if not any(m!=n and m&~n==0 for n in remaining)]
        cands=[]
        for sigma in maximal:
            for v in verts(sigma):
                tau=sigma^(1<<v)
                if tau not in remaining: continue
                if sum(1 for n in maximal if tau&~n==0)==1: cands.append((tau,sigma,v))
        if not cands: return None
        tau,sigma,v=rng.choice(cands) if rng else min(cands)
        pairs.append((tau,sigma,v)); remaining.remove(tau); remaining.remove(sigma)
    return pairs
def matching_dict(pairs):
    move={}
    for tau,sigma,v in pairs: move[tau]=v; move[sigma]=v
    return move
def sign(tau,v): return -1 if pc(tau & ((1<<v)-1))%2 else 1
def gradient_steps(link, move, K):
    linkset=set(link); steps=defaultdict(set)
    for s in link:
        if pc(s)>K: continue
        v=move[s]
        if not (s>>v&1):
            rho=s|(1<<v)
            for u in verts(rho):
                if u!=v: steps[s].add(rho^(1<<u))
        for x in verts(s):
            tau0=s^(1<<x); w=move.get(tau0)
            if w is not None and not (tau0>>w&1):
                tau=tau0|(1<<w)
                if tau!=s and tau in linkset: steps[s].add(tau)
    return steps
def ranks_from_steps(link, move, K):
    steps=gradient_steps(link,move,K); rank={}; state={}
    def dfs(s):
        if s in rank: return rank[s]
        if state.get(s)==1: raise ValueError("cycle")
        state[s]=1; r=0
        for t in steps.get(s,()): r=max(r,dfs(t)+1)
        state[s]=2; rank[s]=r; return r
    for s in link:
        if pc(s)<=K: dfs(s)
    return rank, steps
def boundary_matrix(link,n):
    rows=[m for m in link if pc(m)==n]; cols=[m for m in link if pc(m)==n+1]
    ridx={m:i for i,m in enumerate(rows)}; D=[[0]*len(cols) for _ in rows]
    for j,rho in enumerate(cols):
        for v in verts(rho):
            tau=rho^(1<<v)
            if tau in ridx: D[ridx[tau]][j]=sign(tau,v)
    return D
def h0_matrix(link,move,n):
    rows=[m for m in link if pc(m)==n+1]; cols=[m for m in link if pc(m)==n]
    ridx={m:i for i,m in enumerate(rows)}; H=[[0]*len(cols) for _ in rows]
    for j,s in enumerate(cols):
        v=move[s]
        if not (s>>v&1):
            rho=s|(1<<v)
            if rho in ridx: H[ridx[rho]][j]=sign(s,v)
    return H
def matmul(A,B):
    if not A or not B: return [[0]*(len(B[0]) if B else 0) for _ in A]
    n=len(A); k=len(B); m=len(B[0]) if B else 0; C=[[0]*m for _ in range(n)]
    for i in range(n):
        for t in range(k):
            a=A[i][t]
            if a:
                for j in range(m):
                    if B[t][j]: C[i][j]+=a*B[t][j]
    return C
def matadd(A,B,s=1): return [[a+s*b for a,b in zip(ra,rb)] for ra,rb in zip(A,B)]
def ident(n): return [[1 if i==j else 0 for j in range(n)] for i in range(n)]
def contraction(link,move,K):
    out={}
    for n in range(K+1):
        cols=[m for m in link if pc(m)==n]; N=len(cols); H=h0_matrix(link,move,n)
        A=ident(N)
        if N:
            A=matadd(A,matmul(boundary_matrix(link,n),H),-1)
            if n>=1: A=matadd(A,matmul(h0_matrix(link,move,n-1),boundary_matrix(link,n-1)),-1)
        S=[[0]*N for _ in range(len(H))]; P=ident(N)
        for k in range(300):
            S=matadd(S,matmul(H,P)); P=matmul(A,P)
            if all(x==0 for row in P for x in row): nilp=k+1; break
        lhs=matmul(boundary_matrix(link,n),S)
        if n>=1: lhs=matadd(lhs,matmul(Sprev,boundary_matrix(link,n-1)))
        out[n]=dict(dim_in=N,dim_out=len(H),nnz=sum(1 for row in S for x in row if x),
                    maxcoeff=max([abs(x) for row in S for x in row],default=0),
                    nilpotency=nilp,identity_ok=(lhs==ident(N)))
        Sprev=S
    return out
def best_collapse(link,K,trials=40):
    best=None
    for trial in range(trials):
        rng=random.Random(1000+trial)
        p=collapse_matching(link,rng=rng) if trial else collapse_matching(link)
        if p is None: continue
        mv=matching_dict(p)
        try: rk,st=ranks_from_steps(link,mv,K)
        except ValueError: continue
        stats=contraction(link,mv,K)
        if not all(v['identity_ok'] for v in stats.values()): continue
        cand=(max(rk.values()),sum(v['nnz'] for v in stats.values()),trial)
        if best is None or cand<best[0]: best=(cand,mv,rk,stats)
    return best
cert={}; summary={}
for a in faces:
    pa=pc(a)
    if pa>3: continue
    K=3-pa; link=link_faces(a)
    if pa<=1:
        cand,mv,rk,stats=best_collapse(link,K,trials=40 if pa==0 else 25)
        for m in link:
            if pc(m)<=K+1: cert[(a,m)]=(mv[m],rk.get(m,0))
        summary[a]=dict(kind='collapse',K=K,linkfaces=len(link),rankmax=cand[0],s_nnz=cand[1],
                        s_maxcoeff=max(v['maxcoeff'] for v in stats.values()))
    elif pa==2:
        vset=[verts(m)[0] for m in link if pc(m)==1]; adj=defaultdict(list)
        for m in link:
            if pc(m)==2:
                x,y=verts(m); adj[x].append(y); adj[y].append(x)
        best=None
        for root in vset:
            parent={root:None}; depth={root:0}; dq=deque([root])
            while dq:
                x=dq.popleft()
                for y in adj[x]:
                    if y not in parent: parent[y]=x; depth[y]=depth[x]+1; dq.append(y)
            if len(parent)!=len(vset): continue
            cand=(max(depth.values()),sum(depth.values()),root)
            if best is None or cand<best[0]: best=(cand,root,parent,depth)
        assert best
        cand,root,parent,depth=best; outside=verts(a)[0]
        tree_edges={mask({x,parent[x]}) for x in vset if x!=root}
        for m in link:
            if pc(m)==0: cert[(a,m)]=(root,0)
            elif pc(m)==1:
                v=verts(m)[0]; cert[(a,m)]=(root if v==root else parent[v],depth[v])
            elif pc(m)==2:
                if m in tree_edges:
                    child=[x for x in verts(m) if parent[x] in verts(m) and x!=root][0]
                    cert[(a,m)]=(parent[child],0)
                else: cert[(a,m)]=(outside,0)
        summary[a]=dict(kind='tree',K=K,linkfaces=len(link),vertices=len(vset),
                        edges=sum(1 for m in link if pc(m)==2),rankmax=cand[0],
                        s_nnz=1+sum(depth.values()),s_maxcoeff=1)
    else:
        verts_link=[verts(m)[0] for m in link if pc(m)==1]; assert verts_link
        root=verts_link[0]; outside=verts(a)[0]
        for m in link:
            if pc(m)==0: cert[(a,m)]=(root,0)
            elif pc(m)==1:
                v=verts(m)[0]; cert[(a,m)]=(v if v==root else outside,0)
        summary[a]=dict(kind='root',K=K,linkfaces=len(link),vertices=len(verts_link),
                        rankmax=0,s_nnz=1,s_maxcoeff=1)
print("cert entries",len(cert))
for pa in range(4):
    ss=[summary[a] for a in summary if pc(a)==pa]
    print(f"|a|={pa} count={len(ss)} entries={sum(1 for (a,m) in cert if pc(a)==pa)} rankmax={max(s['rankmax'] for s in ss)} s_nnz_total={sum(s['s_nnz'] for s in ss)} s_maxcoeff={max(s['s_maxcoeff'] for s in ss)}")
def moveOf(a,m): return cert.get((a,m),(0,0))[0]
def rankOf(a,m): return cert.get((a,m),(0,0))[1]
for a in faces:
    if pc(a)>3: continue
    K=3-pc(a)
    for m in faces:
        if m&a or not isface(m|a) or pc(m)>K+1: continue
        mv=moveOf(a,m); assert mv<16 and rankOf(a,m)<16
        if pc(m)<=K:
            p=m^(1<<mv); assert p&a==0 and isface(p|a) and moveOf(a,p)==mv
            for u in range(16):
                if not (m>>u&1):
                    rho=m|(1<<u)
                    if not (rho&a) and isface(rho|a):
                        w=moveOf(a,rho)
                        if rho>>w&1:
                            sp=rho^(1<<w)
                            assert (mv==u) if sp==m else (rankOf(a,m)<rankOf(a,sp))
                if (m>>mv&1) and u!=mv and not ((m^(1<<mv))>>u&1):
                    sig=(m^(1<<mv))|(1<<u)
                    if not (sig&a) and isface(sig|a):
                        assert rankOf(a,m)<rankOf(a,sig)
print("checker conditions valid: True")
json.dump({"faces":faces,"facet_masks":facet_masks,
           "cert":[[a,m,mv,rk] for (a,m),(mv,rk) in sorted(cert.items())],
           "summary":{str(a):s for a,s in summary.items()}},open('/tmp/stanley06/cert.json','w'))
# Emit CheckerV4.lean
entries=sorted((a*65536+m,mv*16+rk) for a,m,mv,rk in
               [(a,m,v[0],v[1]) for (a,m),v in cert.items()])
def btree(es):
    if not es: return ".leaf"
    mid=len(es)//2; k,v=es[mid]
    return f"(.node {k} {v} {btree(es[:mid])} {btree(es[mid+1:])})"
upto={k:[m for m in faces if pc(m)<=k] for k in range(5)}
header=f'''import Stanley06.Example
namespace CheckerV4
inductive BTree where
  | leaf
  | node (key val : Nat) (l r : BTree)
def BTree.lookup : BTree -> Nat -> Nat
  | .leaf, _ => 256
  | .node k v l r, x => if x < k then l.lookup x else if x = k then v else r.lookup x
def BTree.entries : BTree -> List (Nat × Nat)
  | .leaf => []
  | .node k v l r => l.entries ++ (k, v) :: r.entries
def faceMasks : List Nat := {faces}
def facetMasks : List Nat := {facet_masks}
def facesUpTo1 : List Nat := {upto[1]}
def facesUpTo2 : List Nat := {upto[2]}
def facesUpTo3 : List Nat := {upto[3]}
def pc (m : Nat) : Nat :=
  let m := m - ((m >>> 1) &&& 21845)
  let m := (m &&& 13107) + ((m >>> 2) &&& 13107)
  let m := (m + (m >>> 4)) &&& 3855
  (m + (m >>> 8)) &&& 63
def isFaceMask (m : Nat) : Bool := facetMasks.any fun F => m ||| F == F
def faceTree : BTree := {btree([(m,1) for m in sorted(faces)])}
def certTree : BTree := {btree(entries)}
def memFace (m : Nat) : Bool := faceTree.lookup m == 1
def inLink (a m : Nat) : Bool := m &&& a == 0 && memFace (m ||| a)
def bit (m u : Nat) : Bool := m >>> u &&& 1 == 1
def verts16 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
def certVal (a m : Nat) : Nat := certTree.lookup (a * 65536 + m)
'''
body='''
def checkFace (K a m : Nat) : Bool :=
  let cv := certVal a m
  let mv := cv / 16
  mv < 16 &&
  (pc m > K ||
    (let p := m ^^^ (1 <<< mv)
     inLink a p && certVal a p / 16 == mv &&
     verts16.all (fun u =>
       (bit m u || bit a u ||
         (let rho := m ||| (1 <<< u)
          let rv := certVal a rho
          rv ≥ 256 || !bit rho (rv / 16) ||
            (let sp := rho ^^^ (1 <<< (rv / 16))
             if sp == m then mv == u else cv % 16 < certVal a sp % 16))) &&
       (!bit m mv || u == mv || bit (m ^^^ (1 <<< mv)) u || bit a u ||
         (let sv := certVal a ((m ^^^ (1 <<< mv)) ||| (1 <<< u))
          sv ≥ 256 || cv % 16 < sv % 16)))))

def checkLink (K : Nat) (ms : List Nat) (a : Nat) : Bool :=
  ms.all fun m => !inLink a m || checkFace K a m

def checkAll : Bool :=
  faceMasks.all fun a =>
    if pc a = 0 then checkLink 3 faceMasks a
    else if pc a = 1 then checkLink 2 facesUpTo3 a
    else if pc a = 2 then checkLink 1 facesUpTo2 a
    else if pc a = 3 then checkLink 0 facesUpTo1 a
    else true

def submasks : Nat -> Nat -> List Nat
  | 0, _ => [0]
  | fuel + 1, m =>
    let ss := submasks fuel (m >>> 1)
    ss.map (· <<< 1) ++ (if m &&& 1 == 1 then ss.map (fun s => s <<< 1 ||| 1) else [])

def checkComplete : Bool :=
  facetMasks.all fun F => (submasks 16 F).all fun m => memFace m && faceMasks.contains m

def checkFaceTreeSound : Bool :=
  faceTree.entries.all fun p => p.2 == 1 && isFaceMask p.1

end CheckerV4
'''
open('/tmp/stanley06/CheckerV4.lean','w').write(header+body)
print("CheckerV4 bytes",len(header+body))
