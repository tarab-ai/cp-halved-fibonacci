import json,sys,subprocess,os
HERE=os.getcwd()
from exc import run, crude_n
fam=sys.argv[1]
ch=json.load(open(f'levels_{fam}.json')); ex=json.load(open(f'exc_{fam}.json'))
spec=[]
for L in ch[:4]:
    spec.append(dict(tag=L['tag'],D=L['D'],P=L['P'],C=L['C'],N=L['N'],SLs=L['SLs'],M=L['M'],exc=[],cert=f"{HERE}/{L['tag']}.cert",excdir=None,prev=[x['tag'] for x in ch[:ch.index(L)]]))
for L in ex:
    f=f"{HERE}/{L['tag']}m.cert"
    out=run(L['P'],L['C'],L['N'],L['D'],[tuple(s) for s in L['SLs']],f)
    assert 'INFEASIBLE' in out, (L['tag'],out)
    assert not L['fails']
    spec.append(dict(tag=L['tag'],D=L['D'],P=L['P'],C=L['C'],N=L['N'],SLs=L['SLs'],M=L['Psi'],exc=L['exc'],cert=f,excdir=f"{HERE}/exc_{fam}",prev=[s['tag'] for s in spec]))
    print(L['tag'],out,flush=True)
if len(sys.argv)>2:
    # final level
    D=json.loads(sys.argv[2]); P,C,N=map(int,sys.argv[3:6]); f=sys.argv[6]
    SL=[tuple(s) for s in ex[-1]['SLs']]+[(ex[-1]['P'],ex[-1]['C'],ex[-1]['Psi'])]
    M=max(crude_n(P,C,n,SL) for n in range(1,N)); M=max(M,0)
    spec.append(dict(tag=f"{fam}8",D=D,P=P,C=C,N=N,SLs=[list(s) for s in SL],M=M,exc=[],cert=f,excdir=None,prev=[s['tag'] for s in spec]))
json.dump(spec,open(f'spec_{fam}.json','w'))
print([ (s['tag'],s['N'],s['M'],len(s['exc'])) for s in spec])
