import pickle,json
leftover,same=pickle.load(open('lo8.pkl','rb'))
def code(d,reg):
    rs,cs=reg
    return d+10*sum(10**j*(rs[j]*(rs[j]+1)//2+cs[j]) for j in range(d))
cycles=[[code(8,r) for r in tup] for d,C,tup in same if d==8 and C%5==4]
json.dump(cycles,open('table8.json','w')); print(len(cycles))
