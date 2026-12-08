import sys
def encode(path):
    out=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        if t[0]=='R':
            a,v,b=map(int,t[1:]); assert v<16 and b<65536; out.append(((a*16+v)*65536+b)*4)
        elif t[0]=='P':
            n,v=map(int,t[1:]); assert v<16; out.append((n*16+v)*4+1)
        elif t[0] in ('E','W'):
            out.append(int(t[1])*4+2)
    return out
def lean_list(xs, per=16):
    lines=[]
    for i in range(0,len(xs),per):
        lines.append('  '+', '.join(map(str,xs[i:i+per])))
    return '[\n'+',\n'.join(lines)+']'
if __name__=='__main__':
    xs=encode(sys.argv[1]); print(len(xs))
