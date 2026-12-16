"""Direct Boolean evaluation, independent of interpolation or symmetrization.

Row reduction over a prime gives a lower bound on rational rank. A basis
of the bounded-degree multiples of F gives an exact upper bound. For the
latter, use row reduction on the formal product under x^2=x. No imports
other than the Python standard library are needed.
"""
from itertools import combinations,product
from math import comb,prod
from functools import cache
from collections import Counter
from fractions import Fraction
from random import Random

def masks(n,k):
    return [sum(1<<j for j in t) for t in combinations(range(n),k)]

def rank(rows,p,upper):
    piv={}
    for row in rows:
        while row:
            j=min(row)
            a=row[j]
            if j not in piv:
                inv=pow(a,-1,p)
                piv[j]={k:(v*inv)%p for k,v in row.items()}
                if len(piv)==upper:return len(piv)
                break
            for k,v in piv[j].items():
                t=(row.get(k,0)-a*v)%p
                if t: row[k]=t
                else:row.pop(k,None)
    return len(piv)

def evaluate(D,L):
    ns=[2*D+1]+[2*D]*L
    n=sum(ns)
    w=[(-2)**i for i,g in enumerate(ns) for _ in range(g)]
    # Enumerate all bit assignments by successive doubling. Evaluate the
    # defining linear polynomial directly, with bit 0 the first variable.
    f=[-1]
    for v in w:
        f.extend([x+v for x in f])
    points=[i for i,x in enumerate(f) if x==0]
    assert f[0]!=0 and max(map(abs,w))==2**L
    del f
    Random(101).shuffle(points)
    allmon=sum([masks(n,j) for j in range(D+1)],[])
    for d in range(1,D+1):
        cols=sum(comb(n,j) for j in range(d+1))
        mon=allmon[:cols]
        smaller=mon[:cols-comb(n,d)]
        def multiples():
            for s in smaller:
                # Coefficients of x^s * F as a multilinear polynomial.
                r=Counter({s:-1})
                for i,v in enumerate(w):r[s|(1<<i)]+=v
                yield {j:x%1009 for j,x in r.items() if x%1009}
        def evaluations():
            for b in points:
                yield {s:1 for s in mon if b&s==s}
        k=rank(multiples(),1009,len(smaller))
        h=rank(evaluations(),1009,cols-k)
        assert k+h==cols and h==comb(n,d)
        print('D',D,'L',L,'bits',n,'true',len(points),'degree',d,
              'columns',cols,'exact rank',h,'multiples',k,flush=True)

def axis(D,L):
    # Test the actual root identities on the restriction of each monomial.
    # For a polynomial of degree <= D, count-grid values interpolate its
    # restriction at delta e_L. The weights below are its simplex Lagrange
    # coefficients evaluated there. Each of the D+1 barycentric deficits
    # is handled by the same falling-factorial formula.
    def C(t,j):
        return prod((t-i)/ (i+1) for i in range(j))
    def bounded(d,l):
        if l==0:
            yield ()
        else:
            for x in range(d+1):
                for r in bounded(d-x,l-1):yield (x,)+r
    def counts(u):
        return (1+2*u[0],)+tuple(u[i-1]+2*u[i] for i in range(1,L))+(u[-1],)
    delta=Fraction(1,(-2)**L)
    v=[Fraction(1,(-2)**(i+1)) for i in range(L)]
    v+=[D-sum(v)]
    grid=[]
    for t in bounded(D,L):
        b=t+(D-sum(t),)
        alpha=prod(C(x,j) for x,j in zip(v,b))
        s=counts(t)
        assert s[0]<=2*D+1 and max(s[1:])<=2*D and s[-1]<=D
        assert sum(x*(-2)**i for i,x in enumerate(s))==1
        grid.append((s,alpha))
    k=0
    for j in bounded(D,L+1):
        val=sum(a*prod(comb(c,r) for c,r in zip(s,j)) for s,a in grid)
        assert val==(0 if any(j[:-1]) else C(delta,j[-1]))
        k+=1
    # Directly check each alternating extraction, with unrelated random
    # signed coefficients. The proof itself is deterministic and general.
    rng=Random(77)
    extractions=0
    for j in range(1,D+1):
        X=range(2*D)
        a={frozenset(t):rng.randrange(-2000,2000) for t in combinations(X,j)}
        @cache
        def total(B):
            return sum(a[frozenset(t)] for t in combinations(B,j))
        for S,v0 in a.items():
            B=frozenset(sorted(set(X)-S)[:D])
            b=sum((-1)**(j-l)*total(B.union(u)) for l in range(j+1)
                  for u in combinations(S,l))
            assert v0==b
            extractions+=1
    print('axis',D,L,'grid',len(grid),'monomial types',k,'individual extractions',extractions,flush=True)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("assertions required")
    assert all(1009%j for j in range(2,32))
    for d,l in [(1,5),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2)]:
        evaluate(d,l)
    for d,l in [(1,12),(2,8),(3,5),(4,4),(5,3),(6,2)]:
        axis(d,l)
