import subprocess,sys
def cd(a,b): return -((-a)//b)
def crude(P,C,N,SL):
    best=0
    for n in range(1,N):
        lo=max([n]+[cd(p*n-m,c) for p,c,m in SL])
        best=max(best,P*n-C*lo)
    return best
def run(P,C,N,D,SL,f):
    args=['./cert','0','0',str(P),str(C),str(N),str(len(D))]+[str(d) for d in D]+[str(len(SL))]+[str(x) for s in SL for x in s]+[f]
    r=subprocess.run(args,capture_output=True,text=True); return r.stdout.strip()
LOG=[]
def chain(levels,tag,maxlev):
    SL=[]
    for i,(D,P,C,Nguess) in enumerate(levels[:maxlev]):
        # find smallest infeasible N starting from Nguess-2
        N=max(1,Nguess-3)
        while True:
            out=run(P,C,N,D,SL,f'{tag}{i+1}.cert')
            if out.startswith('INFEASIBLE'): break
            if out.startswith('empty'): break
            N+=1
            if N>Nguess+40: print('fail',i+1); return
        M=crude(P,C,N,SL)
        print(tag,i+1,'P/C',P,C,'infeasible at N',N,out,'crude M',M,flush=True)
        LOG.append(dict(tag=f'{tag}{i+1}',D=D,P=P,C=C,N=N,SLs=list(SL),M=M)); SL.append((P,C,M))
G=[1,4,17,72,305,1292,5473,23184]
fr=[(1,2),(2,5),(7,18),(28,73),(117,306),(494,1293),(2091,5474),(8856,23185)]
levelsG=[(G[:k+1],fr[k][1],fr[k][0],fr[k][0]) for k in range(8)]
fib=[1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,1597,2584,4181,6765,10946,17711,28657,46368]
F3=[3,8,34,144,610,2584,10946,46368]
ffr=[(1,4),(1,5),(7,36),(14,73),(117,612),(494,2586),(2091,10948),(8856,46370)]
levelsF=[([f for f in fib if f<=F3[k]],ffr[k][1],ffr[k][0],[1,2,7,28,118,496,2093,8860][k]) for k in range(8)]
which=sys.argv[1]; m=int(sys.argv[2])
chain(levelsG if which=='G' else levelsF, which, m)
import json; json.dump(LOG,open(f'levels_{which}.json','w'))
