"""Verify all 1,334,961 rows of an order-ten derangement partition.
Run python3 verify10.py in a directory containing ten10.txt, without -O.
Uses standard Python and no search code.
"""
from collections import Counter
from math import factorial
from pathlib import Path
from hashlib import sha256
if not __debug__: raise SystemExit('assertions required')
n=10
identity=bytes(range(n))
def inverse(g):return bytes(g.index(x) for x in identity)
def compose(g,h):return bytes(g[x] for x in h)
def closure(gs):
    seen={identity}
    q=[identity]
    for p in q:
        for g in gs:
            z=compose(p,g)
            if z not in seen:
                seen.add(z)
                q.append(z)
    return q
def generate():
    # GF(9) = F_3[i], i² = -1. a+bi has label a+3b. Infinity has label 9.
    # Translations 1 and i, inversion, multiplication by -i=(1+i)².
    keys=[]
    for a,b in [(1,0),(0,1)]:
        keys.append(bytes([(x%3+a)%3+3*((x//3+b)%3) for x in range(9)]+[9]))
    def recip(x):
        if x in [0,9]:return 9-x
        a,b=x%3,x//3
        t=(a*a+b*b)%3 # reciprocal of a nonzero norm equals itself
        return a*t%3 + 3*((-b*t)%3)
    keys.extend([bytes(map(recip,identity)),bytes([x//3+3*((-x)%3) for x in range(9)]+[9])])
    assert all(sorted(g)==list(identity) for g in keys)
    return closure(keys)
def run():
    buf=Path(__file__).with_name('ten10.txt').read_bytes()
    lines=buf.decode('ascii').splitlines()
    G=generate()
    assert len(G)==360
    moves=[(bytes.maketrans(identity,g),inverse(g)) for g in G]
    counts=Counter()
    used=set()
    for line in lines:
        ps=[bytes(map(int,f)) for f in line.split()]
        assert len(ps)==n-1
        assert all(sorted(p)==list(identity) for p in ps)
        assert all(len(set(col))==n for col in zip(identity,*ps))
        blocks=set()
        for table,inv in moves:
            block=tuple(sorted(bytes(map(p.translate(table).__getitem__,inv)) for p in ps))
            if block in blocks:continue
            blocks.add(block)
            for row in block:
                assert all(x!=i for i,x in enumerate(row)) and row not in used
                used.add(row)
        counts[len(blocks)]+=1
    expected=sum((-1)**i*(factorial(n)//factorial(i)) for i in range(n+1))
    assert len(used)==expected==1334961
    print('sha256',sha256(buf).hexdigest())
    print('representatives',len(lines),'group size',len(G),'block orbits',sorted(counts.items()))
    print('PASS:',len(used)//(n-1),'perfect sets covering',len(used),'distinct derangements')
if __name__=='__main__':run()
