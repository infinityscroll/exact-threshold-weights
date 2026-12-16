"""Independent exact checks of the translated hyperplane construction.

The proof holds for every D,L; these are small parameter sanity checks.
"""
from math import comb
from itertools import product,combinations


def small_tuples(n,k):
    if not k:
        yield ()
    else:
        for i in range(n+1):
            for t in small_tuples(n-i,k-1):
                yield (i,)+t


def grids(D,L):
    n=[2*D+1]+[2*D]*L
    tested=0
    for a in small_tuples(D,L+1):
        lo=a
        hi=[z-x for z,x in zip(n,a,strict=True)]
        K=D-sum(a)
        S=set()
        for v in small_tuples(K,L):
            u=[a[i+1]+(a[0]//2 if i==0 else 0)+v[i] for i in range(L)]
            s=[1+2*u[0]]+[u[i-1]+2*u[i] for i in range(1,L)]+[u[-1]]
            assert all(x<=y<=z for x,y,z in zip(lo,s,hi,strict=True))
            assert sum((-2)**i*y for i,y in enumerate(s))==1
            S.add(tuple(y-x for x,y in zip(lo,s)))
            tested+=1
        assert len(S)==comb(K+L,L)
    print(f"D={D} L={L} translated count grids feasible, {tested} placements")


def rank_minor(rows,k):
    # Fraction-free row reduction with a running gcd, no modular argument.
    from math import gcd
    pivots={}
    for row in rows:
        while any(row):
            i=next(i for i,x in enumerate(row) if x)
            if i not in pivots:
                pivots[i]=row
                break
            r=pivots[i]
            row=[x*r[i]-y*row[i] for x,y in zip(row,r)]
            g=gcd(*row)
            if g>1:row=[x//g for x in row]
        if len(pivots)==k:break
    return len(pivots)


def restricted_rank(D,L):
    tested=0
    for a in small_tuples(D,L+1):
        k=D-sum(a)
        weights=[(-2)**i for i in range(L+1) for _ in range(2*(D-a[i])+int(i==0))]
        target=1-sum((-2)**i*j for i,j in enumerate(a))
        n=len(weights)
        assert 2*k<n
        masks=[sum(1<<i for i in idx) for j in range(k+1) for idx in combinations(range(n),j)]
        def rows():
            for x in range(1<<n):
                if sum(w for i,w in enumerate(weights) if (x>>i)&1)==target:
                    yield [int(x&m==m) for m in masks]
        expected=comb(n,k)
        assert rank_minor(rows(),expected)==expected
        tested+=1
    print(f"D={D} L={L}, full-rank lower minors for all {tested} parameter restrictions")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    for d,l in [(1,11),(2,8),(3,7),(4,6),(5,5),(6,4),(7,3),(12,2),(20,1)]:
        grids(d,l)
    for d,l in [(1,2),(1,3),(2,1),(2,2)]:
        restricted_rank(d,l)
