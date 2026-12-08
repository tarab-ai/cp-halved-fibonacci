# Own encoding of the full-index first-return model for D6 = {1,4,17,72,305,1292}, C/P = 494/1293.
# Feasible at depth N <=> some D6-free 0=x0<...<xN has 1293 n - 494 x_n >= 1 for 1<=n<=N.  No prior constants.
import sys, time
from ortools.sat.python import cp_model
D=[1,4,17,72,305,1292]; P,C=1293,494
N=int(sys.argv[1])
m=cp_model.CpModel()
ub=[0]+[(P*n-1)//C for n in range(1,N+1)]
x=[m.NewIntVar(0,0,'x0')]+[m.NewIntVar(2*n,ub[n],f'x{n}') for n in range(1,N+1)]
for n in range(1,N+1): m.Add(x[n]>=x[n-1]+2)
for i in range(N+1):
    for j in range(i+1,N+1):
        lo=2*(j-i); hi=ub[j]-(0 if i==0 else 2*i)
        for d in D:
            if lo<=d<=hi: m.Add(x[j]-x[i]!=d)
s=cp_model.CpSolver(); s.parameters.num_workers=8; s.parameters.max_time_in_seconds=3000
t=time.time(); r=s.Solve(m)
print("N",N,s.StatusName(r),round(time.time()-t,1),"s")
if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    xs=[s.Value(v) for v in x]
    ok=all(xs[j]-xs[i] not in D for i in range(N+1) for j in range(i+1,N+1)) and all(P*n-C*xs[n]>=1 for n in range(1,N+1))
    print("solution verified",ok)
