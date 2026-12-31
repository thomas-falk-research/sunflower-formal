"""Convert integer certificates to checked permutations and weighted Coq bids."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
from operator import or_
from functools import reduce
import gzip
import json
import sys
from bundle_check import mask, earlier, maps
from verify_prices import BASE, points, generate, original

HERE = Path(__file__).resolve().parent
TYPES = ['11122', '12122']


def read(name):
    return json.loads(gzip.decompress((BASE/('disjoint-'+name+'.json.gz')).read_bytes()))


def seq(items):
    return '['+';'.join(map(str, items))+']'


@cache
def row(x):
    return seq(sorted(points(x)))


def family(g):
    return seq(map(row, g))


def fee(z):
    k, t, *extra, m = z
    if k == 'X':
        v = 'Cell6 '+row(t)+' '+row(extra[0])
    else:
        v = ('Pass6 ' if k == 'T' else 'Meet6 ')+row(t)
    return '('+v+','+str(m)+'%Z)'


def witnesses(name, b):
    for a, x, y, d in permutations(b, 4):
        if a > d or a & (y | d) or x & d or not (a & x and x & y and y & d):
            continue
        pre = ((a & x).bit_count(), (x & y).bit_count(), (y & d).bit_count())
        ends = {(i, j) for i in (1, 2, 3) for j in (1, 2, 3)
                if earlier(name, pre+(i, j))}
        if ends:
            yield (a, x, y, d), ends


class Emitter:
    def __init__(self, name):
        self.name = name
        f, raw = generate(name)
        self.f = tuple(map(mask, f))
        self.n = max(self.f).bit_length()
        self.live = set(map(mask, set(raw)-set(original(name))))
        if name in TYPES:
            self.data = read('bundles-'+name)
            self.steps = read('bundle-steps')
        self.images = {}
        self.catalog = []

    def bid(self, g, rec):
        scale, total, charges, bonus = rec
        b = self.f + tuple(g)
        n = max(b).bit_length()
        assert reduce(or_, b) == (1 << n) - 1
        pairs, paths, uses = Counter(), Counter(), []
        chains = list(witnesses(self.name, b))
        for t in sorted(self.live | set(self.f)):
            for j in range(1 << (n-self.n)):
                q = t | (j << self.n)
                if q.bit_count() > 4:
                    continue
                paid = sum(z[-1] for z in charges if
                           (q & z[1] == z[1] if z[0] == 'T' else
                            q & z[1] == z[2] if z[0] == 'X' else q & z[1]))
                if paid >= scale + bonus.count(q):
                    continue
                assert q not in b
                pair = next(((a, c) for a, c in combinations(b, 2) if a & c == a & q == c & q), None)
                if pair:
                    pairs[pair] += 1
                    continue
                path = next((p for p, ends in chains if not q & (p[1] | p[2]) and
                             ((q & p[3]).bit_count(), (q & p[0]).bit_count()) in ends), None)
                if path:
                    paths[path] += 1
                    continue
                u = q | (((1 << (4-q.bit_count()))-1) << n)
                i, p = next(self.images[frozenset(k)] for count in (4, 5, len(g)+1)
                            for k in combinations(g+[u], count) if frozenset(k) in self.images)
                uses.append('('+row(q)+','+seq(p)+','+str(i)+'%N)')
        parts = [family(g), n-self.n, seq(map(fee, charges)),
                 seq('('+row(t)+','+str(m)+'%Z)' for t,m in Counter(bonus).items()), str(scale)+'%Z',
                 seq('('+row(a)+','+row(c)+')' for (a,c),_ in pairs.most_common()),
                 seq(family(p) for p,_ in paths.most_common()), seq(uses)]
        return 'Bid '+' '.join(map(str,parts))

    def first(self):
        return [(g,r) for g,r in self.data if r]

    def chunks(self):
        todo = self.first()
        return [todo[i:i+40] for i in range(0, len(todo), 40)]

    def initial_modules(self):
        for i, chunk in enumerate(self.chunks()):
            key = self.name+'_'+str(i)
            code = ['Require Export QuadCharts.', SCOPE]
            self.make_job(code, chunk, key)
            yield 'Bids'+key, code

    def make_job(self, code, chunk, key, prior='[]'):
        name = self.name
        test = f'batch4 base{name} {prior} bids{key}=true'
        code += [f'Definition bids{key} := [', ';\n'.join(self.bid(g, r) for g,r in chunk)+'].',
                 f'Lemma passed{key} : {test}.',
                 f'Proof. exact (eq_refl true <: {test}). Qed.']

    def record(self, group, idx, permute=True):
        assert len(self.catalog) == idx
        self.catalog.append(group)
        key = frozenset(group)
        if not permute:
            self.images[key] = (idx, ())
            return
        size = self.n + 4
        identity = tuple(range(size))
        self.images[key] = (idx, identity)
        todo = [key]
        for g in todo:
            p = self.images[g][1]
            for transform in self.generators:
                h = frozenset(map(transform, g))
                if h not in self.images:
                    todo.append(h)
                    move = tuple(transform(1 << i).bit_length()-1 for i in p)
                    self.images[h] = (idx, move)

    def finish(self):
        name = self.name
        self.generators = list(maps(self.f, self.live, self.n))
        jobs = self.first()
        count = len(jobs)
        for i,(g,r) in enumerate(jobs):
            self.record(g, i)
        imports = ' '.join(f'Bids{name}_{k}' for k in range(len(self.chunks())))
        code = [f'Require Export {imports}.', SCOPE]
        db = f'db{name}_0'
        code += [f'Definition {db} :=', ' '+' ++\n '.join(
            f'result4 base{name} bids{name}_{k}' for k in range(len(self.chunks())))+'.',
            f'Lemma clean{db} : denials (excluded base{name}) {db}.',
            'Proof.', f' unfold {db}.']
        for i in range(len(self.chunks())):
            if i+1 < len(self.chunks()):
                code.append(' apply denials_join.')
            code.append(f' exact (batch4_sound _ _ _ ready{name} (denials_nil _) passed{name}_{i}).')
        code.append('Qed.')
        batches = [[(self.data[int(k)][0],r) for k,r in stage.items()] for stage in self.steps[name]]
        nf = len(batches)
        if name == '11122':
            tasks = {k:list(v[0]) for k,v in self.steps['last'].items()}
            while any(tasks.values()):
                chunk = []
                for k, tests in tasks.items():
                    if not tests:
                        continue
                    q, r = tests.pop(0)
                    pivot = q | (((1 << (4-q.bit_count()))-1) << self.n)
                    chunk.append((self.data[int(k)][0]+[pivot], r))
                batches.append(chunk)
            batches.append([(self.data[int(k)][0],v[1]) for k,v in self.steps['last'].items()])
        for step, chunk in enumerate(batches, 1):
            key = name+'r'+str(step)
            self.make_job(code, chunk, key, db)
            nxt = f'db{name}_{step}'
            code += [f'Definition {nxt} := {db} ++ result4 base{name} bids{key}.',
                     f'Lemma clean{nxt} : denials (excluded base{name}) {nxt}.',
                     f'Proof. apply denials_join;[exact clean{db}|exact (batch4_sound _ _ _ ready{name} clean{db} passed{key})]. Qed.']
            for g,r in chunk:
                self.record(g, count, len(g) == 4)
                count += 1
            db = nxt
        code += [f'Definition catalog{name} := {db}.',
                 f'Theorem rounds{name} : denials (excluded base{name}) catalog{name}.',
                 f'Proof. exact clean{db}. Qed.']
        print(name, 'rounds', [len(chunk) for chunk in batches[:nf]], 'prices', count,
              'labelled', sum(len(x)==4 for x in self.images), flush=True)
        return 'Rounds'+name, code

    def coverage(self):
        n, f, name = self.n, self.f, self.name
        core = sorted((t for t in self.live if any(not t & (a | b)
                       for a,b in zip(f[:3], f[1:4]))), key=lambda t: tuple(i not in points(t) for i in range(n)))
        assert len(core) == 28 and min(map(int.bit_count, core)) == 3
        rows = list(f)+[t | sum(1 << i for i in subset) for t in core
                        for subset in combinations(range(n, n+4), 4-t.bit_count())]
        w = [[(a & b).bit_count() for b in rows] for a in rows]
        lookup = {}
        hist = Counter()

        def pack(kind, vals):
            return kind + sum(v << (4+4*i) for i,v in enumerate(vals))

        @cache
        def failed(part):
            for seeds in combinations(range(5), 3-len(part)) if len(part)<=3 else ():
                a,b,c = (rows[i] for i in seeds+part)
                if a & b == a & c == b & c:
                    return 0,seeds+part
            for seeds in combinations(range(5), 5-len(part)):
                ids = seeds+part
                if any(sum(bool(w[i][j]) for j in ids) != 3 for i in ids):
                    continue
                for perm in permutations(ids[1:]):
                    v = ids[:1]+perm
                    path = tuple(w[v[i-1]][v[i]] for i in range(5))
                    if all(path):
                        if earlier(name, path):
                            return 1,v
                        break
            return None

        def hint(group):
            key = frozenset(rows[i] for i in group)
            if key in self.images:
                idx, p = self.images[key]
                assert idx < 1024
                pid = lookup.setdefault(p, len(lookup))
                assert pid < 1024
                hist['prices'] += 1
                return 2 + (idx << 4) + (pid << 14)
            for k in range(2,5):
                for part in combinations(group,k):
                    proof = failed(part)
                    if proof is not None:
                        kind, path = proof
                        hist['sunflower' if kind == 0 else 'cycle'] += 1
                        return pack(kind, (i if i<5 else 5+group.index(i) for i in path))
            raise ValueError(name, group)

        stream = [hint(g) for g in combinations(range(5,len(rows)),4)]
        assert hist['prices'] == sum(len(k) == 4 for k in self.images)
        words = ['0x%x%%N'%sum(h << (24*j) for j,h in enumerate(stream[i:i+8]))
                 for i in range(0,len(stream),8)]
        print(name, 'eligible rows', len(rows)-5, 'quartets', len(stream), hist,
              'permutations', len(lookup), flush=True)
        code = ['Require Export QuadCharts QuadMatch.', SCOPE,
                f'Definition patterns{name} : list Family := map (app (planted base{name})) [',
                ';\n'.join(family(g) for g in self.catalog)+'].',
                f'Definition moves{name} : Family := [', ';\n'.join(map(seq,lookup))+'].',
                f'Definition words{name} : list N := concat [',
                ';\n'.join(seq(words[i:i+32]) for i in range(0,len(words),32))+'].']
        test = f'complete4 base{name} patterns{name} moves{name} (quartet_cases base{name}) words{name}=true'
        code += [f'Lemma checked{name} : {test}.',
                 f'Proof. exact (eq_refl true <: {test}). Qed.',
                 f'Lemma sizes{name} : length (narrow base{name})=28 /\\ length (full4 base{name})={len(rows)-5} /\\',
                 f' N.of_nat (length (quartet_cases base{name}))={len(stream)}%N.',
                 'Proof. vm_compute. auto. Qed.']
        return 'Cases'+name, code


SCOPE = 'Import ListNotations. Local Open Scope nat_scope.'


def save(mod, lines):
    p = HERE/(mod+'.v')
    s = '\n'.join(lines)+'\n'
    if '--write' in sys.argv and not (p.exists() and p.read_text() == s):
        p.write_text(s)
    elif p.read_text() != s:
        raise ValueError(p)
    print('Matched', mod, flush=True)


if __name__ == '__main__':
    for t in TYPES:
        e = Emitter(t)
        for mod, lines in e.initial_modules():
            save(mod, lines)
        save(*e.finish())
        save(*e.coverage())
