import sys, io, contextlib
sys.argv=['cyc6.py','54']
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(open('cyc6.py').read())
from collections import Counter
names=['i','ii','iii','v','vi','vii','viii','ix','x','xi','xii','xiii']
for n in [24,29,34,39,44,49,54]:
    c=Counter()
    for nm,ps in cycles:
        if nm in names and sum(ps[0])==n: c[nm]+=5
    print(n,[c[x] for x in names])
