import sys; sys.argv=['x']; sys.path.insert(0,'/home/claude/work')
exec(open('cyc.py').read().split('N=int(sys.argv[1])')[0])
def idx(r,c): return r*(r+1)//2+c
def code(reg):
    rs,cs=reg; return sum(10**j*idx(r,c) for j,(r,c) in enumerate(zip(rs,cs)))
by_d={}
for d,C,tup in same:
    if C%5!=4 or d>6: continue
    by_d.setdefault(d,[]).append([code(r) for r in tup])
for d in sorted(by_d): print(d,len(by_d[d]))
import json; json.dump({d:v for d,v in by_d.items()},open('table.json','w'))
lo={str(k):{r:[code(x) for x in v] for r,v in vv.items()} for k,vv in leftover.items() if k[1]%5==4 and k[0]<=6}
json.dump(lo,open('leftover.json','w')); print(lo)
