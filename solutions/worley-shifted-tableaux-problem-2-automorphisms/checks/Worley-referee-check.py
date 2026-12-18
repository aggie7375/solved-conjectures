from functools import cache
from itertools import combinations
def diagram(rows):
    return frozenset((i,j) for i,w in enumerate(rows) for j in range(i,i+w))
def add(D):
    # shifted diagram = ideal in upper triangular part of product order
    # all candidate cells are origin or a neighbor of an existing cell
    C={(0,0)}|{(i+di,j+dj) for i,j in D for di,dj in ((0,1),(1,0))}
    return [D|{(i,j)} for i,j in C-D if i<=j and (i==j or (i,j-1) in D) and (i==0 or (i-1,j) in D)]
def width(D):
    return sum(i==0 for i,j in D)
def strip(D):
    return frozenset((i-1,j-1) for i,j in D if i)
@cache
def dist(D):
    if len(add(D))==1:return 0
    return 1+min(dist(E) for E in add(D) if width(E)<=10)
tested=0
for n in range(1,11):
    for rows in combinations(range(10,0,-1),n):
        D=diagram(rows)
        w=width(D)
        assert dist(D)==w*(w+1)//2-len(D)
        assert sum(width(E)>w for E in add(D))==1
        assert {strip(E) for E in add(D) if width(E)==w}=={F for F in add(strip(D)) if width(F)<w}
        tested+=1
print(tested)
