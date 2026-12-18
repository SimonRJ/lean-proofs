# S_d = sum_{e<=d} z^{e^2}/prod_{i<=e}(1 - e1 z^i + z^{2i})  in Z[e1]/(e1^2 = 1 - e1); extract z^{5c+4}
import sys
D=int(sys.argv[1]); NZ=int(sys.argv[2])   # z-degree bound
def mul(a,b):  # elements (u,v) = u + v e1
    u1,v1=a; u2,v2=b
    # (u1+v1 e)(u2+v2 e)= u1u2 + (u1v2+v1u2) e + v1v2 (1-e)
    return (u1*u2+v1*v2, u1*v2+v1*u2-v1*v2)
def series_inv_factor(S,i):
    # divide series S by (1 - e1 z^i + z^{2i}):  T = S + e1 z^i T - z^{2i} T
    T=[(0,0)]*(NZ+1)
    for k in range(NZ+1):
        u,v=S[k]
        if k>=i:
            a=mul((0,1),T[k-i]); u+=a[0]; v+=a[1]
        if k>=2*i:
            u-=T[k-2*i][0]; v-=T[k-2*i][1]
        T[k]=(u,v)
    return T
tot=[(0,0)]*(NZ+1)
cmax=(NZ-4)//5
for d in range(1,D+1):
    if d*d>NZ: break
    S=[(0,0)]*(NZ+1); S[d*d]=(1,0)
    for i in range(1,d+1): S=series_inv_factor(S,i)
    tot=[(tot[k][0]+S[k][0],tot[k][1]+S[k][1]) for k in range(NZ+1)]
    xs=[tot[5*c+4] for c in range(cmax+1)]
    h=d//2
    # multiply by prod_{i=h+1}^{d} (1-x^i)
    poly=xs[:]
    for i in range(h+1,d+1):
        poly=[(poly[c][0]-(poly[c-i][0] if c>=i else 0), poly[c][1]-(poly[c-i][1] if c>=i else 0)) for c in range(cmax+1)]
    # report nonzero terms up to the bound where reliable
    A=[(c,p[0]) for c,p in enumerate(poly) if p[0]]; B=[(c,p[1]) for c,p in enumerate(poly) if p[1]]
    print("d=%d  A:%s  B:%s"%(d,A[:40],B[:40]), "maxdeg", max([c for c,_ in A+B] or [0]), "bound", cmax)
