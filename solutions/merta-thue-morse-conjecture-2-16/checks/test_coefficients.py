"""Finite cross-checks for Merta 2.16, independent of the Lean kernel.
Run python3 test_coefficients.py with assertions enabled. No network or dependencies.
"""
from itertools import groupby
from math import isqrt
import json

def contains(m, p, length):
    block = p**length
    while m:
        if m % block == block - 1:
            return True
        m //= p
    return False

def check(p, n):
    # Directly solve U + U^2 - U U^p = X by degree, with U(0) = 0.
    u=[0]*(n+1)
    for m in range(1,n+1):
        a=sum(u[k]*u[m-k] for k in range(1,m))
        b=sum(u[k]*u[m-p*k] for k in range(1,(m-1)//p+1))
        u[m]=(int(m==1)-a+b)%p
    c=[0]+[(-x)%p for x in u[2:]]
    # Independent composition with the original digit-sum series through degree 64.
    h=64
    z=[0]*(h+1)
    power=[1]+[0]*h
    t=[0]*(h+1)
    for k in range(1,h+1):
        t[k]=(k%p+t[k//p])%p
        power=[sum(power[i]*c[j-i] for i in range(j))%p for j in range(h+1)]
        z=[(v+t[k]*w)%p for v,w in zip(z,power)]
    assert z==[0,1]+[0]*(h-1)
    # Divide X(1+2X-X^p) repeatedly by 1+X-X^p. Test even p | m.
    a=[0]*(n+1)
    a[1]=1; a[2]=2; a[p+1]-=1
    for m in range(n+1):
        for j in range(1,n+1):
            a[j]=(a[j]-a[j-1]+(a[j-p] if j>=p else 0))%p
        assert u[m]==a[m], (p,m,'residue')
    hits=[m for m in range(1,n+1) if contains(m,p,3)]
    assert all(u[m]==0 for m in hits)
    if p>3:
        assert all(c[i]==0 for i in range(n) if (p+1)//2<=i%p<=p-2)
    blocks=[(s,len(list(g))) for s,g in groupby(map(bool,c))]
    mixed=max(k for s,k in blocks if s)
    assert mixed <= ((p+3)//2 if p>3 else p**3-1)
    return dict(p=p, max_m=n, nonzero_C=sum(bool(v) for v in c),
        forbidden_triples=len(hits), longest_zero=max(k for s,k in blocks if not s),
        longest_mixed=mixed, longest_constant_nonzero=max(len(list(g)) for s,g in groupby(c) if s),
        two_digit_counterexample=next(([m,u[m]] for m in range(1,n+1) if u[m] and contains(m,p,2)),None),
        unshifted_counterexample=next(([m,c[m]] for m in hits if m<n and c[m]),None))

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions.')
    print(json.dumps([check(p,2304 if p<=13 else 256) for p in range(2,98)
        if all(p%k for k in range(2,isqrt(p)+1))],indent=2))
