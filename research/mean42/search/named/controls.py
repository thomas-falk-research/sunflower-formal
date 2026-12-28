"""Brute force, exact coverage, saved solution replay and adversarial tests."""
from collections import Counter
from copy import deepcopy
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import re
import sys

from family import snapshot, mask, members, flowers, obstruction
from audit import audit
from rates import prices   # adds the existing overlap search to sys.path
from ledger import cat

if not __debug__:
    raise RuntimeError("use an interpreter with assertions enabled")


def fixtures():
    def cone(i, j):
        return [1+2*t for t in cat()[i]]+[1+512*t for t in cat()[j]]
    def read(file, name):
        match = re.search(r'Definition '+name+r'\s*:=\s*\[([0-9;]+)\]', Path(file).read_text())
        return list(map(int, match[1].split(';')))
    return dict(f15=cone(63, 68), f16=cone(68, 68),
                crossed=read('proof/OverlapTests.v', 'crossed_masks'),
                W50=read('proof/Sharp.v', 'witness'))


def rejected(f, n, rec, why, floor=0):
    try:
        audit(f, n, rec, floor)
    except AssertionError as err:
        assert str(err) == why, (why, err)
    else:
        raise AssertionError('accepted mutation '+why)


def positive():
    rng = Random(4269)
    for name, f in fixtures().items():
        n = max(f).bit_length()
        rec = snapshot(f, n)
        audit(f, n, rec, rec['M'])
        assert rec['M'] == (1640 if name == 'W50' else len(f)**2)
        assert len(rec['exceptional']) == {'W50': 14, 'crossed': 1}.get(name, 0)
        if name == 'W50':
            assert max(sum(bool(x & y) for y in f) for x in f) == 44
        for _ in range(10):
            pi = rng.sample(range(n), n)
            renamed = [mask(pi[i] for i in members(a)) for a in f]
            rng.shuffle(renamed)
            test = snapshot(renamed, n)
            audit(renamed, n, test, rec['M'])
            assert test['M'] == rec['M']
            assert test['exceptional'] == tuple(sorted(pi[i] for i in rec['exceptional']))
        print('PASS',name,'size',len(f),'M',rec['M'],'exceptions',len(rec['exceptional']))
    f = fixtures()['crossed']
    n = max(f).bit_length()
    a = snapshot(f, n)
    b = deepcopy(a)
    p = next(t for t, g in b['graph'].items() if len(g) >= 3)
    alien = next(mask(t) for t in combinations(set(range(n))-set(p),2)
                 if mask(t) not in b['graph'][p])
    b['graph'][p] = tuple(sorted((alien,)+b['graph'][p][1:]))
    assert len(b['graph'][p]) == b['q'][p] and b['q'] == a['q']
    rejected(f, n, b, 'shared graph')
    b = deepcopy(a)
    p = next(t for t, g in b['repl'].items() if g)
    alien = next(1 << x for x in set(range(n))-set(p) if 1 << x not in b['repl'][p])
    b['repl'][p] = tuple(sorted((alien,)+b['repl'][p][1:]))
    rejected(f, n, b, 'replacement')
    b = deepcopy(a)
    del b['q'][next(t for t, v in b['q'].items() if v == 0)]
    rejected(f, n, b, 'pair table')
    b = deepcopy(a)
    i = next(i for i, h in b['hist'].items() if h[0] and h[1])
    z, u, *rest = b['hist'][i]
    b['hist'][i] = ((u[0],)+z[1:], (z[0],)+u[1:], *rest)
    assert list(map(len,b['hist'][i])) == list(map(len,a['hist'][i]))
    rejected(f, n, b, 'neighbour identity')
    rejected(f, n, dict(a, exceptional=(1,)), 'link class')
    rejected(f, n, dict(a, M=a['M']-len(f)), 'meetings')
    rejected(f, n, a, 'meetings', a['M']+1)
    rejected(f+[f[0]], n, a, 'duplicate')
    for size in range(4):
        g = [mask(list(range(size))+list(range(size+j*(4-size), size+(j+1)*(4-size))))
             for j in range(3)]
        rejected(g, 12, snapshot(g,12), 'sunflower')
    audit(f, n, a, a['M'])
    print('PASS 40 shuffled relabelings and 12 targeted rejections, originals rechecked')


def small():
    # Enumerate every subfamily, including invalid ones and unused labels.
    for n in (4, 5, 6):
        pool = [mask(t) for t in combinations(range(n), 4)]
        ok = Counter()
        for code in range(1 << len(pool)):
            rows = tuple(a for j, a in enumerate(pool) if code >> j & 1)
            F = [set(members(a)) for a in rows]
            literal = sum(a & b == a & c == b & c for a,b,c in combinations(F, 3))
            assert literal == sum(1 for _ in flowers(rows))
            if literal:
                continue
            rec = snapshot(rows,n)
            audit(rows,n,rec)
            ok[len(rows)] += 1
        print('PASS exhaustive n', n, 'tested', 1 << len(pool), 'valid by size', dict(ok))


def coverage():
    def groups(n):
        for a,b,c in product(range(n+1), repeat=3):
            d = n-a-b-c
            if d >= 0 and 3*a+2*b+c <= 12:
                yield (a,b,c,d), 3*a+2*b+c
    by_e = []
    for e in range(19):
        states = []
        for exc, de in groups(e):
            for split, ds in groups(18-e):
                if de+ds == 12:
                    states.append([exc, split])
        by_e.append(dict(e=e, status='excluded by Six.at_least_six' if e < 6 else 'unresolved',
                         max_full_rows_by_Six=7*e-36, histograms=len(states), profiles=states))
    assert sum(v['histograms'] for v in by_e) == 4529
    assert sum(v['histograms'] for v in by_e[:6]) == 960
    assert all(0 <= a[0] <= 4 for v in by_e for a,b in v['profiles'])
    for v in by_e:
        print('e', v['e'], v['histograms'], v['status'])
    return json.dumps(dict(labels=18, rows=69, degrees=[13,14,15,16],
                           order=['exceptional','split'], cases=by_e),separators=(',',':'))+'\n'


def replay():
    for tag in ('four','absent','present','five','six','free'):
        doc = json.loads(Path('results/named-'+tag+'.json').read_text())
        n, size, (lo,hi), e, floor, full, _, _, _ = doc['instance']
        assert (n,size,lo,hi,floor)==(18,69,13,16,2899)
        assert (e,full) == dict(four=(4,None), absent=(4,False), present=(4,True),
                                 five=(5,None), six=(6,None), free=(None,None))[tag]
        history = []
        for item in doc['iterations']:
            if 'rows' not in item:
                continue
            rows = item['rows']
            proposed = set(item['proposed'])
            assert len(rows) == size and (e is None or len(proposed) == e)
            assert proposed <= set(range(n))
            if full is not None:
                assert any(set(members(a)) <= proposed for a in rows) == full
            for forb, obs, excluded in history:
                assert all(not set(t) <= set(rows) for t in forb)
                assert all(x in proposed or not set(t) <= set(rows) for x,t in obs)
                assert all(x not in proposed or {a for a in rows if a>>x&1} != h for x,h in excluded)
            rec = snapshot(rows, n)
            assert min(rec['d'].values())>=lo and max(rec['d'].values())<=hi
            assert rec['M']==item['M'] and rec['exceptional']==tuple(item['actual'])
            failures = list(flowers(rows))
            assert audit(rows, n, rec, floor, allow_flowers=True)==len(failures)
            actual = set(rec['exceptional'])
            obs = [(x,obstruction([a for a in rows if a>>x&1], x)) for x in actual-proposed]
            excluded = [(x,{a for a in rows if a>>x&1}) for x in proposed-actual]
            counts = Counter('core'+str((a&b).bit_count()) for a,b,c in failures)
            counts.update({'obstruction':len(obs),'split':len(excluded)})
            assert counts == Counter(item['cuts'])
            assert failures or actual != proposed, 'survivor requires individual review'
            history.append((failures, obs, excluded))
        assert history
        print('REPLAY', tag, doc['status'], len(history), 'rejected assignments')


if __name__ == '__main__':
    positive()
    small()
    data = coverage()
    path = Path('results/named-coverage.json')
    if '--export' in sys.argv:
        path.write_text(data)
    else:
        assert path.read_text()==data
        replay()
