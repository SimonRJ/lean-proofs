import json
t=json.load(open('table.json'))
def cand2(d,p): return d//2//2 < p+1 <= d//2
def cand3(d,p):
    return d//2//3 < p+1 <= d//2//2 and 3*(p+1)<=d and not (3*(p+1)%2==0 and d//2//2 < 3*(p+1)//2 <= d//2)
def regC(d,code):
    rs=[]
    for j in range(d):
        i=(code//10**j)%10
        r=[0,1,1,2,2,2,3,3,3,3][i]; rs.append(r)
    return d*d+sum((j+1)*r for j,r in enumerate(rs))
def nvec(free,M):  # number of t with sum (j+1) t_j = M over free indices
    ways=[1]+[0]*M
    for j in free:
        w=j+1
        for s in range(w,M+1): ways[s]+=ways[s-w]
    return ways[M]
for n in [24,29,34,39]:
    tot=0
    for d,v in t.items():
        d=int(d); free=[j for j in range(d) if not(cand2(d,j) or cand3(d,j))]
        for cy in v:
            for code in cy:
                C=regC(d,code)
                if n>=C and (n-C)%5==0: tot+=nvec(free,(n-C)//5)
    print(n,tot)
