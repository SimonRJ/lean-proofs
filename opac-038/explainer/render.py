#!/usr/bin/env python3
"""Render a silent visual introduction to Theorem A of Watts, 15 Dec 2026.

Requires Python 3.10+, Pillow 10+ and FFmpeg with libx264. From this folder run
    python render.py                # film, transcript and poster
    python render.py --proofs       # additional proof sheets, no encoding

Font search order: ./fonts, /usr/share/fonts/truetype/artifacts, then DejaVu.
Use the regular and bold static TTFs for DM Sans, DM Mono, Fraunces and Inter,
named as below. The fallback is approximate. All diagrams are drawn from code.
"""
import math, os, sys, subprocess
from functools import lru_cache
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont
os.chdir(Path(__file__).resolve().parent)
W,H,FPS=1280,720,24
N='#17263b'; C='#faf8f1'; B='#2349bd'; R='#d74a31'
P='#dfe7fc'; F='#f9dacf'; G='#526078'; K='#b5c8ff'; Y='#ff9578'
L='#c8cbd1'; D='#344761'; A='#fceece'
FACES={'b':'dm-sans/DMSans_700Bold','s':'dm-sans/DMSans_400Regular',
       't':'fraunces/Fraunces_400Regular','i':'fraunces/Fraunces_400Regular_Italic',
       'm':'dm-mono/DMMono_400Regular','n':'inter/Inter_700Bold'}
@lru_cache(None)
def font(f,size):
    face=FACES[f]+'.ttf'
    for path in [Path('fonts')/Path(face).name,Path('fonts')/face,
                 Path('/usr/share/fonts/truetype/artifacts')/face]:
        if path.exists():return ImageFont.truetype(str(path),size)
    return ImageFont.truetype('DejaVu'+dict(t='Serif',i='Serif-Italic',m='SansMono',
          n='Sans-Bold',b='Sans-Bold',s='Sans')[f]+'.ttf',size)
def smooth(v):
    u=min(1,max(0,v));return u*u*(3-2*u)
def rise(t,start=0,dur=.6):return smooth((t-start)/dur)
def blend(a,b,k):
    if k<=0:return a
    if k>=1:return b
    return '#'+''.join('%02x'%round((1-k)*int(a[i:i+2],16)+k*int(b[i:i+2],16)) for i in (1,3,5))
def line(x,y,u,v,c,width=2):draw.line((round(x),round(y),round(u),round(v)),fill=c,width=width)
def rect(x,y,w,h,c,r=0):
    if h<1 or w<1:return
    draw.rounded_rectangle([round(x),round(y),round(x+w)-1,round(y+h)-1],radius=r,fill=c)
def dot(x,y,r,c):
    draw.ellipse([round(x-r),round(y-r),round(x+r),round(y+r)],fill=c)
def tx(x,y,s,size=36,c=None,f='s',a='mm',k=1,mw=1170):
    if k<=0:return
    if c is None:c=ink
    ff=font(f,size)
    if ff.getlength(s)>mw:ff=font(f,int(size*mw/ff.getlength(s)))
    draw.text((round(x),round(y+20*(1-k))),s,anchor=a,font=ff,fill=blend(bg,c,k))
def title(s,t):tx(640,141,s,61,f='t',k=rise(t,0,.65))
def note(s,t,e):tx(640,604,s,36,f='b',k=rise(t,e))
def base(idx,t,glob,dur):
    global im,draw,bg,ink,soft,accent
    dark=idx in (0,3,8);bg,ink,soft,accent=(N,C,K,Y) if dark else (C,N,G,B)
    im=Image.new('RGB',(W,H),bg);draw=ImageDraw.Draw(im)
    tx(66,52,'OPAC–038',24,ink,'m','lm')
    line(225,52,275,52,accent,3)
    tx(298,52,scenes[idx][1].upper(),23,soft,'m','lm')
    tx(1214,52,f'{idx+1:02d} / 09',23,soft,'m','rm')
    for j,(sec,*_) in enumerate(scenes):
        x=66+j*128
        rect(x,668,120,4,D if dark else L)
        rect(x,668,120*(1 if j<idx else t/dur if j==idx else 0),4,Y if dark else B)
def pattern(t):
    # Typographic ornament, not a table of numeric data.
    for j,ss in enumerate(['++−+','−+−−','+−+−','−−++']):
        for i,s in enumerate(ss):
            k=rise(t,.07*(i+j),.7);u=3.6*math.sin(t*1.8+j*.9+i*.6)
            x=784+108*i; y=202+j*108+u
            r=49*k
            c=R if s=='−' else (B if (i+j)%3 else '#4266cd')
            rect(x-r,y-r,2*r,2*r,c,round(11*k))
            rect(x-22*k,y-4*k,44*k,8*k,C)
            if s=='+':rect(x-4*k,y-22*k,8*k,44*k,C)
def opening(t):
    pattern(t)
    tx(67,247,'Can any row',96,C,'t','lm',rise(t,.02),625)
    tx(67,361,'beat sign?',105,Y,'i','lm',rise(t,.32),622)
    tx(73,478,'Counting negative entries',36,C,'s','lm',rise(t,.95),620)
    tx(73,551,'SIMON WATTS    /    CC BY 4.0',24,K,'m','lm',rise(t,1.28))
def circle_logo(x,y,r,letter,c,tc):
    # Supersampled disks with crisp antialiasing.
    logo=badge(int(r),letter,c,tc)
    im.paste(logo,(round(x)-int(r),round(y)-int(r)),logo)
@lru_cache(100)
def badge(r,letter,c,tc):
    s=2*r*3
    lay=Image.new('RGBA',(s,s));d=ImageDraw.Draw(lay)
    d.ellipse([0,0,s-1,s-1],fill=c)
    d.text((s/2,s/2),letter,font=font('b',int(s*.51)),fill=tc,anchor='mm')
    return lay.resize((2*r,2*r),Image.Resampling.LANCZOS)
def point(cx,cy,r,a):
    return cx+r*math.cos(a),cy+r*math.sin(a)
def shuffle(t):
    title('Three objects, six shuffles.',t)
    for j,(x,name,count) in enumerate([(248,'Stay put','1 way'),(640,'Swap two','3 ways'),(1032,'Cycle all three','2 ways')]):
        k=rise(t,.25+j*.22,.6)
        if k==0:continue
        cy=337+30*(1-k)
        # One representative shuffle, then reset by applying it again.
        nodes=[point(x,cy,99,-math.pi/2+i*math.tau/3) for i in range(3)]
        steps=sum(rise(t,1.65+.26*j+h*1.35,.92) for h in range(6))
        if j==1:
            xc,yc=x,nodes[1][1]
            nodes[1]=point(xc,yc,85.74,math.pi*steps)
            nodes[2]=point(xc,yc,85.74,math.pi*(steps+1))
            for ii in (1,2):nodes[ii]=(nodes[ii][0],yc+.61*(nodes[ii][1]-yc))
        if j==2:nodes=[point(x,cy,99,-math.pi/2+(i+steps)*math.tau/3) for i in range(3)]
        if j:
            xx,yy,r=(xc,yc,85.74) if j==1 else (x,cy,99)
            ry=r*.61 if j==1 else r
            draw.ellipse([xx-r,yy-ry,xx+r,yy+ry],outline=L,width=3)
        for i,(xx,yy) in enumerate(nodes):
            circle_logo(xx,yy,max(1,round(37*k)),str(i+1),[B,N,R][i],C)
        tx(x,495,name,39,N,'b',k=k)
        tx(x,545,count,31,G,'s',k=rise(t,2.6+j*.3))
        if j<2:line(x+196,216,x+196,541,blend(bg,L,k),2)
    note('Each kind of shuffle gets one column in a table.',t,4.2)
def grid(t):
    title('The character table for three objects',t)
    for j,s in enumerate(['Stay put','Swap two','Cycle all three','Negatives']):
        tx([430,651,892,1130][j],240,s,30,B if j==3 else G,'b',k=rise(t,.3+j*.12))
    matrix=[(1,1,1),(2,0,-1),(1,-1,1)]
    for i,(row,name) in enumerate(zip(matrix,('Trivial','Standard','Sign'))):
        y=314+i*91
        tx(276,y,name,36,N,'b','rm',rise(t,.7+.25*i))
        for j,v in enumerate(row):
            k=rise(t,.8+.26*i+.12*j,.52)
            x=[430,651,892][j]; w=[208,216,246][j]
            neg=rise(t,2.5+.5*i) if v<0 else 0
            cell=blend('#e5e8ee',R,neg)
            rect(x-w/2,y-39+30*(1-k),w,78,blend(C,cell,k),7)
            tx(x,y+10*(1-k),str(v).replace('-','−'),40,blend(N,C,neg),'n',k=k)
        tx(1130,y,str(sum(x<0 for x in row)),47,R if i else G,'b',k=rise(t,3.8+.35*i))
    if t<5.9:tx(640,604,'Count each entry below zero once.',36,N,'b',k=rise(t,1.55)*(1-rise(t,5.25)))
    else:note('The sign row ties for first with one negative.',t,5.9)
def question(t):
    tx(640,164,'Samuel F. Hopkins asked',37,K,'s',k=rise(t,.04))
    tx(640,274,'Does the sign row always',75,C,'t',k=rise(t,.46))
    tx(640,360,'win or tie after some size?',75,C,'t',k=rise(t,.7))
    k=rise(t,1.75,1)
    line(100,511,100+1070*k,511,K,3)
    if k==1:
        line(1150,497,1170,511,K,3);line(1150,525,1170,511,K,3)
    for i,s in enumerate(['3','4','5','6','7','8','9','10','11','12','…']):
        v=rise(t,1.9+.088*i,.45)
        x=137+93*i;dot(x,511,7*v,Y);tx(x,564,s,34,C,'m',k=v)
    tx(640,619,'Number of objects',30,K,'s',k=rise(t,3.1))
def bound(t):
    title('The sign row has a ceiling.',t)
    tx(640,238,'An odd number of swaps gives −1. An even number gives +1.',35,N,'s',k=rise(t,.55))
    x=100;w=1080
    tx(640,348,'At most 50% negative',57,R,'b',k=rise(t,1.55))
    k=rise(t,1.1,.45)
    rect(x,407,w,63,blend(C,'#e2e5ed',k),5)
    rect(x,407,w*.5*rise(t,1.56,1.45),63,R,5)
    line(640,391,640,486,blend(C,N,k),4)
    for i,n in enumerate(['0%','50%','100%']):tx(x+w*i/2,520,n,30,G,'m',k=k)
    note('Odd shuffle types never outnumber even ones.',t,3.4)
def blocks(t):
    title('A rival row, built in blocks',t)
    tx(640,222,'Each way to split the total into parts labels a row.',37,N,'s',k=rise(t,.4))
    for j,n in enumerate([7,7,7,4,4,1]):
        col=[B,B,B,'#607ecf','#607ecf',R][j]
        for i in range(n):
            k=rise(t,1+j*.34+i*.067+(j==5)*.45,.62)
            x=221+46*i;y=300+46*j
            rect(x-21*k,y-21*k+18*(1-k),42*k,42*k,col,4)
    for j,(y,length,label,c) in enumerate([(345,121,'Three rows of 7',B),(460,77,'Two rows of 4','#435eaa'),(530,35,'One last square',R)]):
        k=rise(t,[1.94,2.85,3.6][j])
        x=[541,401,264][j];clr=blend(C,c,k)
        line(x,y-length/2,x,y+length/2,clr,3)
        line(x,y,x+(667-x)*k,y,clr,3)
        tx(694,y,label,39,c,'b','lm',k)
    tx(640,611,'Example shape only. The proof uses much larger sizes.',32,G,'s',k=rise(t,4.75))
def why(t):
    title('What makes an entry negative?',t)
    tx(640,229,'Start by counting fixed points, the objects that stay put.',36,N,'s',k=rise(t,.45))
    if t<5.3:
        k=rise(t,.75)*(1-rise(t,4.65))
        for j in range(5):
            x=252+194*j; y=366
            angle=math.pi*rise(t,1.65,1.4)
            if j in (1,2):
                x,y=point(543,366,97,angle+math.pi*(2-j))
            selected=j in (0,3,4)
            if k>0:circle_logo(x,y,max(1,round(k*53)),str(j+1),R if selected else B,C)
            if selected:rect(x-44,448,88*rise(t,2.75),5,blend(C,R,k))
        tx(640,545,'This swap leaves three objects in place.',37,N,'b',k=rise(t,2.48)*(1-rise(t,4.65)))
    else:
        tx(640,323,'For almost all columns, the test is',35,G,'s',k=rise(t,5.3))
        tx(640,412,'fixed point count  <  B / A',60,B,'b',k=rise(t,5.72))
        tx(640,511,'A and B come from the row and the shuffle type.',34,G,'s',k=rise(t,6.5))
        note('This inequality forces the entry below zero.',t,7.65)
def compare(t):
    title('For every sufficiently large size',t)
    x=97; w=1086
    for i,(s,frac,label,c) in enumerate([('Sign row',.5,'Below 50%',B),('Block row',.559,'At least 55.9%',R)]):
        y=298+166*i
        k=rise(t,.6+1.3*i,.6);u=rise(t,.95+1.3*i,1.25)
        tx(x,y-50,s,39,N,'b','lm',k)
        tx(x+w,y-50,label,43,c,'b','rm',k)
        rect(x,y,w,57,blend(C,'#e2e5ed',k),6)
        rect(x,y,w*frac*u,57,c,6)
    k=rise(t,3.6)
    for y in range(279,542,15):line(640,y,640,y+8,blend(C,N,k),3) if k else None
    note('A lead of more than 5.9 percentage points.',t,4.15)
def end(t):
    tx(640,193,'The sign row loses.',88,Y,'t',k=rise(t,.04))
    tx(640,313,'Once the number of objects is large enough,',48,C,'s',k=rise(t,.55))
    tx(640,375,'a block row beats sign at every size.',48,C,'s',k=rise(t,.84))
    tx(640,478,'Its share of negative entries approaches 55.993458…%.',37,K,'s',k=rise(t,2.75))
    tx(640,596,'THEOREM A     /     LEAN 4     /     SIMON WATTS     /     CC BY 4.0',26,C,'m',k=rise(t,4.15))
scenes=[
(5,'In motion',opening,'Can any row beat sign? Counting negative entries. Simon Watts.'),
(9,'Shuffles',shuffle,'Three objects, six shuffles. Stay put (1 way), swap two (3 ways), or cycle all three (2 ways). Each kind of shuffle gets one column in a table.'),
(9,'Counting',grid,'The character table for three objects. Read the columns in order, stay put, swap two, cycle all three. The trivial row reads 1, 1, 1. The standard row reads 2, 0, −1. The sign row reads 1, −1, 1. Count each entry below zero once. The sign row ties for first with one negative.'),
(7,'The question',question,'Samuel F. Hopkins asked whether the sign row always wins or ties after some size. The size is the number of objects.'),
(8,'The benchmark',bound,'The sign row has a ceiling. An odd number of swaps gives −1. An even number gives +1. Odd shuffle types never outnumber even ones. At most 50% of the sign row is negative.'),
(9,'The construction',blocks,'A rival row, built in blocks. Each way to split the total into parts labels a row. Picture three rows of 7 squares, two rows of 4 and one last square. This is an example shape only. The proof uses much larger sizes.'),
(12,'Inside the proof',why,'What makes an entry negative? Start by counting fixed points, the objects that stay put. Swapping two objects out of five leaves three in place. For almost all columns, the test is whether the fixed point count is less than B divided by A. A and B come from the row and the shuffle type. This inequality forces the entry below zero.'),
(8,'The comparison',compare,'For every sufficiently large size, the sign row is less than 50% negative, and the block row is at least 55.9% negative. A lead of more than 5.9 percentage points.'),
(9,'The disproof',end,'The sign row loses. Once the number of objects is large enough, a block row beats sign at every size. Its share of negative entries approaches 55.993458…%. Theorem A, Lean 4, Simon Watts.')]
def frame(j,t,elapsed):
    sec,name,func,s=scenes[j]
    base(j,t,elapsed+t,sec);func(t)
    return im
def run():
    elapsed=0;lines=['OPAC-038 in motion','Counting negative entries','A visual introduction to Theorem A','Simon Watts  ·  15 December 2026','Silent film. Text and descriptions of the mathematical diagrams.','']
    frame(0,3.35,0).save('poster.jpg',quality=95,subsampling=0,optimize=True)
    preview='--proofs' in sys.argv
    if not preview:
        p=subprocess.Popen(['ffmpeg','-loglevel','error','-y','-f','rawvideo','-pix_fmt','rgb24','-s','1280x720','-r',str(FPS),'-i','-','-an','-c:v','libx264','-pix_fmt','yuv420p','-threads','4','-preset','fast','-crf','19','-movflags','+faststart','-metadata','title=OPAC-038 in motion — Counting negative entries','-metadata','artist=Simon Watts','-metadata','copyright=© 2026 Simon Watts, CC BY 4.0','explainer.mp4'],stdin=subprocess.PIPE)
    for j,(sec,name,func,s) in enumerate(scenes):
        print('Rendering',name,flush=True)
        lines+=[f'{elapsed//60:02d}:{elapsed%60:02d}  {name}',s,'']
        if preview:
            for m,t in enumerate([sec-1]+([3.86] if j in (2,6) else [])):
                frame(j,t,elapsed).resize((640,360),Image.Resampling.LANCZOS).save(f'proof{j}{m}.png')
        else:
            for i in range(sec*FPS):
                p.stdin.write(frame(j,i/FPS,elapsed).tobytes())
        elapsed+=sec
    if not preview:
        p.stdin.close()
        if p.wait():raise RuntimeError('FFmpeg failed')
    lines+=['Mathematical note','A column corresponds to a conjugacy class of permutations. Each class counts once. In the proof, Dχ = f₁A − B, where D and A are positive for the selected columns and f₁ is the fixed point count. See Theorem A on page 1 and equation (2) on page 3 of A disproof of OPAC-038 by blocks of equal parts. For almost all columns, B/A divided by √n approaches 16/25. The limiting fraction of negatives is θ = 1 − exp(−16π/(25√6)) = 0.559934584… . That limit exceeds 0.559, so 55.9% is an eventual lower bound. For n ≥ 3, the sign row is strictly below half. Every odd n is itself a partition into distinct odd parts, and each even n ≥ 4 admits the parts n − 1 and 1. This makes q(n) positive in the sign count (p(n) − q(n))/2. The displayed bars mark the two bounds. Theorem A holds independently of Proposition 2. The proposed improvement to 1 − 1/e for the lower limits of the maxima depends on the full range of Proposition 2.','','Provenance','Simon Watts directed and verified the research. He used OpenAI’s ChatGPT to generate the construction, arguments, Lean source, manuscript and this visual explanation.','Film, poster and transcript © 2026 Simon Watts. Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). https://creativecommons.org/licenses/by/4.0/']
    Path('transcript.txt').write_text('\n'.join(lines)+'\n',encoding='utf8')
if __name__=='__main__':run()
