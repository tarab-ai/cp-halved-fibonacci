# Python mirror of IndexCert.run / go, to compute intermediate states.
def mk(D,P,C,N,SLs,CAP=None):
    Ds=set(D)
    def lo(n):
        acc=n
        for p,c,m in SLs: acc=max(acc,(max(p*n-m,0)+c-1)//c)
        return acc
    def hi(n): return max(P*n-1,0)//C
    LO=[lo(n) for n in range(N+1)]; HI=[hi(n) for n in range(N+1)]
    if CAP is not None: HI[N]=min(HI[N],CAP)
    def confl(a,va,b,vb):
        if a<b: return not (va<vb and (vb-va) not in Ds)
        if b<a: return not (vb<va and (va-vb) not in Ds)
        return va!=vb
    def revOK(E,a,o,b):
        for o2 in range(max(HI[b]+1-LO[b],0)):
            if confl(a,LO[a]+o,b,LO[b]+o2): continue
            if (E>>(b*16+o2))&1: continue
            return False
        return True
    def wiped(E,c):
        return all((E>>(c*16+o2))&1 for o2 in range(max(HI[c]+1-LO[c],0)))
    def step(i,E,st):
        t=i%4; r=i//4
        if t==0:
            a=r//65536//16; o=r//65536%16; b=r%65536
            assert a<=N and b<=N and revOK(E,a,o,b), ('rev',a,o,b)
            return E|(1<<(a*16+o)), st
        if t==1:
            n=r//16; o=r%16
            return E|((65535-(1<<o))<<(n*16)), [(E,n,o)]+st
        if t==2:
            c=r; assert c<=N and wiped(E,c), ('wipe',c)
            if not st: return None, 'done'
            E2,n,o=st[0]; return E2|(1<<(n*16+o)), st[1:]
        raise Exception
    return step
def pieces(xs, step, target=1000):
    E=0; st=[]; out=[]; cur=[]; states=[]
    for k,i in enumerate(xs):
        cur.append(i); E,st=step(i,E,st)
        if st=='done':
            assert k==len(xs)-1; out.append(cur); return out,states
        if st==[] and len(cur)>=target and k<len(xs)-1:
            out.append(cur); states.append(E); cur=[]
    raise Exception('no final')
