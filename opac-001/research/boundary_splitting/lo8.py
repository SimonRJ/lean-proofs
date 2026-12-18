import sys, pickle; sys.argv=['x']
src=open('cyc.py').read().split('# checks')[0]
src=src.replace("D=6","D=8").replace("    if C%5!=4 or d>5: continue","    if True: continue")
src=src.split("LO=lambda")[0]
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(src)
pickle.dump((dict(leftover),[x for x in same if x[1]%5==4]),open('lo8.pkl','wb'))
print("free8",free_sizes(8), "low8", low_info(8))
from collections import Counter
print(Counter(d for d,C,t in same if C%5==4))
for (dd,C),lo in sorted(leftover.items()):
    if dd==8 and C%5==4:
        print(8,C,(C-4)//5,{r:len(v) for r,v in lo.items()})
