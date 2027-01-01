"""Check correspondence of the 79-bound receipts to sources and optional rebuilds."""
from review_triangles import HERE, RESULTS, ROOT, inventory
from pathlib import Path
import argparse
import gzip
import hashlib
import re

if not __debug__:
    raise RuntimeError('assertions required')


def module(path):
    return ('Sunflower.' if path.startswith('coq/') else '') + Path(path).stem


def run_log(stage):
    with gzip.open(RESULTS/f'disjoint-{stage}-kernel.log.gz', 'rt') as stream:
        data = stream.read()
    assert data.splitlines()[-1]=='Modules were successfully checked'
    assert data.count('Modules were successfully checked')==1
    checked = re.findall('^Checking library: (.*)$',data,re.M)
    assert len(checked)==len(set(checked))
    return set(checked)


def verify(objects, rebuilt):
    lines = (HERE/'check.sh').read_text().splitlines()
    roots, audit = [line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    saved = inventory('path')
    prior = inventory('triangle')
    assert len(saved)==283 and prior.items()<=saved.items()
    new = set(saved)-set(prior)
    assert {module(p) for p in new}==set(roots[185:195]) and len(new)==10
    names = {module(p) for p in saved}
    assert len(names)==len(saved)
    old = run_log('through80')
    fresh = run_log('path')
    assert names == (old | fresh) & names
    assert {module(p) for p in prior}<=old
    assert set(roots[:186])<=old
    assert set(roots[185:195])<=fresh
    assert all(m in names or m.startswith('Coq.') for m in fresh|old)
    print('Recursive through Eighty including WidthTwo',len(old),'libraries,',len(names & old),'project modules')
    print('Bound through PathCut',len(fresh),'libraries,',len(names & fresh),'project modules')
    reports = (RESULTS/'disjoint-path-review.txt').read_text()
    chunks = reports.split('Closed under the global context')
    assert len(chunks)==96 and not chunks[-1].strip() and 'Axioms:' not in reports
    queries = [s.strip().split()[0].split('.')[-1] for s in chunks[:-1]]
    assert queries==[s.split('.')[-1] for s in audit[437:532]]
    declared = [m+'.'+line.split()[1] for m in roots[185:195]
                for line in (HERE/(m+'.v')).read_text().splitlines()
                if line.startswith(('Theorem ','Lemma '))]
    assert declared==audit[437:532]
    with gzip.open(RESULTS/'disjoint-path-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==2
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert 'IotaRate.GAtMost 4 79' in joined
    assert 'g4_79\n     : IotaRate.GAtMost 4 79\nClosed under the global context' in reports
    print('95 new reports in declaration order, including g4_79 and circuit_cut')
    if objects:
        for p,digest in saved.items():
            assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==digest,p
        print('All 283 inventoried local objects match')
    if rebuilt:
        for p,digest in saved.items():
            if module(p) in fresh:
                assert (ROOT/p).with_suffix('.v').read_bytes()==(rebuilt/p).with_suffix('.v').read_bytes(),p
                assert hashlib.sha256((rebuilt/p).read_bytes()).hexdigest()==digest,p
        print('All project sources and objects in the PathCut kernel closure match the rebuild')


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--objects',action='store_true')
    parser.add_argument('--rebuilt',type=Path,help='root of a separate build through PathCut')
    args = parser.parse_args()
    verify(args.objects,args.rebuilt)
