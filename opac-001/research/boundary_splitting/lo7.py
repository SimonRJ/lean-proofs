import sys; sys.argv=['x']
src=open('cyc.py').read().split('# checks')[0]
src=src.replace("D=6","D=7").replace("    if C%5!=4 or d>5: continue","    if True: continue")
src=src.split("LO=lambda")[0]
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(src)
print("free7",free_sizes(7), "free6",free_sizes(6))
for d in (5,6,7):
    for (dd,C),lo in sorted(leftover.items()):
        if dd==d and C%5==4:
            print(d,C,{r:[(rs,cs) for rs,cs in v] for r,v in lo.items()})
