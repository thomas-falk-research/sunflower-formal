"""Check the order-75 exclusion's receipts and optional source-only rebuild."""
import argparse
from pathlib import Path
import gzip
import hashlib
import re

import review_g75
from review_g79 import HERE, ROOT, RESULTS, check_reports, inventory, run_log, module

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build=None):
    review_g75.verify(build)
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    names='TopPair48 Search48 Link48 At75 Floor75 Exchange75 Edges75 Cells75 Saturate75 Groups75 Prices75 SeventyFour'.split()
    assert names==roots[272:284]
    decls=[]
    for m in names:
        src=(HERE/(m+'.v')).read_text()
        assert not re.search(r'\b(Axiom|Admitted|admit|Parameter|Conjecture|Abort)\b',src)
        decls.extend(m+'.'+q for q in re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)',src,re.M))
    assert len(decls)==79 and decls==audit[1044:1123]
    report=check_reports('g74',decls)
    with gzip.open(RESULTS/'disjoint-g74-joined.txt.gz','rt') as stream:
        joint=stream.read()
    assert joint.count('Closed under the global context')==19
    for t in (report,joint):
        assert 'Axioms:' not in t and 'Error:' not in t
        for q in ('exclude75\n     : forall F : Family, Regular 4 F -> length F = 75%nat -> False',
                  'g4_74\n     : IotaRate.GAtMost 4 74',
                  'upper_bound_4_3_75\n     : UpperBound 4 3 75'):
            assert q+'\nClosed under the global context' in t,q
    tests=(RESULTS/'disjoint-g74-tests.txt').read_text()
    assert tests.count('REJECT ')==8 and tests.count('PASS ')==5
    assert '13224 inputs and 14 shapes' in tests and '826 ordered and 92 classes' in tests
    library=run_log('g74')
    assert library==run_log('g75')|set(names)
    assert len(library)==471
    saved=inventory('g74')
    assert len(saved)==256 and {module(p) for p in saved}=={
        m for m in library if not m.startswith('Coq.')}
    assert inventory('g75').items()<=saved.items()
    if build:
        for p,h in saved.items():
            assert (ROOT/p).with_suffix('.v').read_bytes()==(build/p).with_suffix('.v').read_bytes(),p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest()==h,p
        print('Exact source and object matches for all 256 project modules')
    print('79 closed declarations, 471 recursively checked libraries, both bounds in the joint import')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
