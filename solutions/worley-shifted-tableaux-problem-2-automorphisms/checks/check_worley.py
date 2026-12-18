"""Independent finite checks. Standard Python 3.10+. No network or harness."""

N, D = 60, 21

# A set bit i means a part i+1. Increase a part by moving it to a
# vacant position, or insert 1. Neither operation uses the width lemma.
def children(m):
    if not m & 1:
        yield m | 1
    movable = m & ~(m >> 1)
    while movable:
        b = movable & -movable
        yield m + b
        movable ^= b

levels = [{0}]
for i in range(N+D):
    levels.append({c for m in levels[-1] for c in children(m)})
pairs = 0
for n, level in enumerate(levels[:N+1]):
    for m in level:
        w = m.bit_length()
        kids = list(children(m))
        assert (len(kids)==1) == (m == (1<<w)-1)
        assert sum(c.bit_length()>w for c in kids)==1
        if m:
            tail = m ^ (1<<(w-1))
            assert {c ^ (1<<(w-1)) for c in kids if c.bit_length()==w} == {
                c for c in children(tail) if c.bit_length()<w}
        if n<N:
            pairs += len(kids)*(len(kids)-1)//2
# Bottom-up multiset signatures of finite UNLABELED rooted path trees.
# Equal labels are assigned exactly for isomorphic truncations at each level.
labels = [{m:0 for m in level} for level in levels]
first = {n:0 for n in range(N+1) if len(levels[n])==1}
for depth in range(1,D+1):
    for n in range(N+D-depth+1):
        later = labels[n+1]
        ids = {}
        for m in levels[n]:
            sig = tuple(sorted(later[c] for c in children(m)))
            labels[n][m] = ids.setdefault(sig,len(ids))
        if n<=N and len(ids)==len(levels[n]):
            first.setdefault(n,depth)
    labels.pop()
    if len(first)==N+1: break
assert len(first)==N+1
print("Sizes 0 through",N,"shapes",sum(map(len,levels[:N+1])),"sibling pairs by parent shape",pairs)
print("Largest minimum distinguishing depth",max(first.values()),"attained at",[k for k,v in first.items() if v==max(first.values())])
print("First depth for each size:",[first[n] for n in range(N+1)])
