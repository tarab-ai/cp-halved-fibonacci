# Spec for a family with the crude depth constants only (no capped refutations).
# Used for the Fibonacci levels F1-F7.  usage: python3 mkspec_crude.py F
import json,sys,os
HERE=os.getcwd(); fam=sys.argv[1]
ch=json.load(open(f'levels_{fam}.json'))
spec=[]
for L in ch:
    spec.append(dict(tag=L['tag'],D=L['D'],P=L['P'],C=L['C'],N=L['N'],SLs=L['SLs'],M=L['M'],exc=[],
                     cert=f"{HERE}/{L['tag']}.cert",excdir=None,prev=[s['tag'] for s in spec]))
json.dump(spec,open(f'spec_{fam}crude.json','w'))
print([(s['tag'],s['P'],s['C'],s['N'],s['M']) for s in spec])
