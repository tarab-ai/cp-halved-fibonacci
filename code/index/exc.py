import subprocess,sys,json,os,time
def cd(a,b): return -((-a)//b)
def crude_n(P,C,n,SL): return P*n - C*max([n]+[cd(p*n-m,c) for p,c,m in SL])
def run(P,C,N,D,SL,f,T=0):
    args=['./cert','0',str(T),str(P),str(C),str(N),str(len(D))]+[str(d) for d in D]+[str(len(SL))]+[str(x) for s in SL for x in s]+[f]
    return subprocess.run(args,capture_output=True,text=True).stdout.strip()
def steps(f): return sum(1 for _ in open(f))
def level(tag,D,P,C,N,SL,Psi,outdir,parallel=4):
    os.makedirs(outdir,exist_ok=True)
    exc=[n for n in range(1,N) if crude_n(P,C,n,SL)>Psi]
    from concurrent.futures import ThreadPoolExecutor
    def job(n):
        f=f'{outdir}/{tag}_d{n}.cert'; out=run(P,C,n,D,SL,f,Psi+1)
        return n, ('INFEASIBLE' in out), (steps(f) if 'INFEASIBLE' in out else 0)
    t0=time.time()
    with ThreadPoolExecutor(parallel) as ex: res=list(ex.map(job,exc))
    fails=[n for n,ok,_ in res if not ok]; tot=sum(s for _,_,s in res)
    print(tag,'Psi',Psi,'exc',len(exc),'fails',fails[:10],len(fails),'steps',tot,'time',int(time.time()-t0),flush=True)
    return exc,fails,tot
if __name__=='__main__':
    fam=sys.argv[1]
    fib=[1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,1597,2584,4181,6765,10946,17711,28657,46368]
    if fam=='F':
        base=[(4,1,0),(5,1,1),(36,7,13),(73,14,53)]
        L=[('F5',[f for f in fib if f<=610],612,117,118,int(sys.argv[2])),
           ('F6',[f for f in fib if f<=2584],2586,494,496,int(sys.argv[3])),
           ('F7',[f for f in fib if f<=10946],10948,2091,2093,int(sys.argv[4]))]
    else:
        base=[(2,1,0),(5,2,1),(18,7,6),(73,28,50)]
        G=[1,4,17,72,305,1292,5473]
        L=[('G5',G[:5],306,117,118,int(sys.argv[2])),('G6',G[:6],1293,494,495,int(sys.argv[3])),('G7',G[:7],5474,2091,2092,int(sys.argv[4]))]
    SL=list(base); summary=[]
    for tag,D,P,C,N,Psi in L:
        exc,fails,tot=level(tag,D,P,C,N,SL,Psi,f'exc_{fam}')
        summary.append(dict(tag=tag,D=D,P=P,C=C,N=N,SLs=list(SL),Psi=Psi,exc=exc,fails=fails,steps=tot))
        SL.append((P,C,Psi))
    json.dump(summary,open(f'exc_{fam}.json','w'))
