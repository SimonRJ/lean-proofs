import sys,io,contextlib,json
sys.argv=['x']
src=open('/home/claude/work/lo7.py').read().split("print(\"free7\"")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src)
def code(d,reg):
    rs,cs=reg
    return d+10*sum(10**j*(rs[j]*(rs[j]+1)//2+cs[j]) for j in range(d))
cycles=[[code(7,r) for r in tup] for d,C,tup in same if d==7 and C%5==4]
json.dump(cycles,open('/home/claude/work/table7.json','w'))
print(len(cycles))
