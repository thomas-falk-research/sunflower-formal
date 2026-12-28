"""Recount degree/class assignments to distinct labels, independent of the price search.

Count vectors are only a reporting convention. Each vector is weighted by
the multinomial count of the corresponding maps on eighteen distinct labels.
"""
from itertools import combinations_with_replacement
from math import factorial, prod, comb
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError('enable assertions')


def possibilities(length):
    ans = {}
    for seq in combinations_with_replacement(range(13,17),length):
        if 16*length-sum(seq)<=12:
            ans.setdefault(sum(seq),[]).append(tuple(seq.count(d) for d in range(13,17)))
    return ans


def bound(exc):
    # Return the greatest integer satisfying all the displayed upper bounds.
    e = sum(exc)
    D = sum(d*v for d,v in enumerate(exc,13))
    limits = [(1,69),(1,7*e-36),(36,69*D-840*e+25*exc[0]-1440)]
    for charges in [(4080,2100,2850,2448),(7200,4200,2040,2448),(7200,5040,5100,2416)]:
        limits.append((304,sum(x*y for x,y in zip(exc,charges))-14400))
    if D==16*e:
        limits.append((496,3984*e-24000))
    # Walk down without using the division in the other implementation.
    a = 69
    while any(j*a>c for j,c in limits):
        a -= 1
    assert any(j*(a+1)>c for j,c in limits)
    return a


def cross_check(data):
    assert [case['e'] for case in data['cases']]==list(range(19))
    total = remain = labels = surviving = 0
    summary = []
    # Direct ordered dynamic program, independent of the two sorted lists.
    states = [1]+[0]*12
    for _ in range(18):
        states = [sum(states[max(0,i-3):i+1]) for i in range(13)]
    for case in data['cases']:
        e = case['e']
        P,Q = possibilities(e),possibilities(18-e)
        candidates = {(p,q):bound(p) for d in P for p in P[d] for q in Q.get(276-d,[])}
        assert len(case['profiles'])==len(candidates)
        for p,q,cap in case['profiles']:
            assert candidates[tuple(p),tuple(q)]==cap
        assert len({(tuple(p),tuple(q)) for p,q,cap in case['profiles']})==len(candidates)
        counts = {key:factorial(18)//prod(factorial(t) for t in key[0]+key[1]) for key in candidates}
        selected = [key for key in candidates if candidates[key]>=0]
        assert len(selected)==case['remaining']
        assert sum(counts.values())==comb(18,e)*states[12]
        assert (e>=7)==bool(selected)
        kept = sum(counts[k] for k in selected)
        summary.append(dict(e=e,profiles=len(candidates),left=len(selected),
                            labelled=sum(counts.values()),labelled_left=kept))
        total += len(candidates)
        remain += len(selected)
        labels += sum(counts.values())
        surviving += kept
    assert labels==2**18*states[12] and total==4529 and remain==3013
    return dict(profiles=total,remaining=remain,labelled=labels,labelled_left=surviving,cases=summary)


if __name__=='__main__':
    path = Path('results/seven-coverage.json')
    data = json.loads(path.read_text())
    exact = cross_check(data)
    print('PASS',exact['profiles'],'profiles,',exact['remaining'],'remaining')
    print('Labelled assignments',exact['labelled'],'remaining',exact['labelled_left'])
    doc = json.dumps(exact,indent=1)+'\n'
    out = Path('results/seven-labelled.json')
    if '--write' in sys.argv:
        out.write_text(doc)
    assert out.read_text()==doc
    for name in ['weak cap','duplicate','dropped case','wrong class']:
        test = json.loads(path.read_text())
        entries = test['cases'][7]['profiles']
        if name=='weak cap':
            entries[0][2] += 1
        elif name=='duplicate':
            entries[1] = entries[0]
        elif name=='dropped case':
            entries.pop()
        else:
            entries[0][0],entries[0][1] = entries[0][1],entries[0][0]
        try:
            cross_check(test)
        except (AssertionError,KeyError):
            print('REJECT',name)
        else:
            raise RuntimeError(name)
