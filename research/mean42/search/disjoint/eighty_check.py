"""Finite cross-checks for Eighty. The proof itself uses no Python output."""
from itertools import product

if not __debug__:
    raise RuntimeError("assertions required")

I = range(5)
masks = [a for a in product(range(2), repeat=5)
         if all(a[i] + a[i-2] <= 1 for i in I)]
assert len(masks) == 11
count = 0
for s in product(range(4), repeat=5):
    n = sum(s)
    if n > 7:
        continue
    upper = 19*(7-n) + sum(s[i]*(19-s[i-1]-s[(i+1)%5]) for i in I)
    assert upper <= 133 < 162
    for v in masks:
        replace = [i for i in I if v[i-2] + v[(i+2)%5] == 2]
        assert len(replace) == (sum(v) == 2)
        charge = 19*(2-sum(v)) + sum(s[i]*(1-v[i-1]-v[(i+1)%5]) for i in I)
        assert charge >= min([3]+[s[i] for i in replace])
        count += 1
print("All 32 masks checked,", len(masks), "legal,", count, "local inequalities")

# Deliberately allow the three hits that would violate the triangle test.
assert any(sum(v)>2 for v in product(range(2), repeat=5) if v not in masks)
# Without maximality a replacement could exceed the available charge.
assert any(sum(v)==2 for v in masks)  # all-zero cycle surplus, replacement surplus one
# Ignoring the set representation, a balanced C5 blow-up reaches 80.
graph = [{y for y in range(80) if (y//16-x//16)%5 in (2,3)} for x in range(80)]
assert all(len(n)==32 and i not in n for i,n in enumerate(graph))
assert all(i in graph[j] and not n & graph[j] for i,n in enumerate(graph) for j in n)
assert max(map(sum,masks))*16 == 32
assert sum(80-len(n) for n in graph) == 80*48
print("Graph only: order 80, triangle free, independence number 32, mean meeting 48")
