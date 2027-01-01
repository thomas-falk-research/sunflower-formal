"""Check the order-75 theorem's receipts and optional source-only rebuild."""
import argparse
from pathlib import Path
import gzip
import hashlib
import re

import review_trace76
from review_g79 import HERE, ROOT, RESULTS, check_reports, inventory, run_log, module

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build=None):
    review_trace76.verify(build)
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    names='MaskTransfer49 MapTickets49 ApplyPlan49 LiftOrbit49 SharedNames49 Representation49 SeventyFive'.split()
    assert names==roots[265:272]
    decls=[]
    for m in names:
        src=(HERE/(m+'.v')).read_text()
        assert not re.search(r'\b(Axiom|Admitted|admit|Parameter|Conjecture|Abort)\b',src)
        decls.extend(m+'.'+q for q in re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)',src,re.M))
    assert len(decls)==51 and decls==audit[993:1044]
    report=check_reports('g75',decls)
    with gzip.open(RESULTS/'disjoint-g75-joined.txt.gz','rt') as stream:
        joint=stream.read()
    assert joint.count('Closed under the global context')==18
    for t in (report,joint):
        assert 'Axioms:' not in t and 'Error:' not in t
        for q in ('exclude76\n     : forall F : Family, Regular 4 F -> length F = 76%nat -> False',
                  'g4_75\n     : IotaRate.GAtMost 4 75',
                  'upper_bound_4_3_76\n     : UpperBound 4 3 76'):
            assert q+'\nClosed under the global context' in t,q
    library=run_log('g75')
    assert library==run_log('trace76')|run_log('orbit49')|set(names)
    assert len(library)==459
    saved=inventory('g75')
    assert len(saved)==244 and {module(p) for p in saved}=={
        m for m in library if not m.startswith('Coq.')}
    assert (inventory('trace76')|inventory('orbit49')).items()<=saved.items()
    if build:
        for p,h in saved.items():
            assert (ROOT/p).with_suffix('.v').read_bytes()==(build/p).with_suffix('.v').read_bytes(),p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest()==h,p
        print('Exact source and object matches for all 244 project modules')
    print('51 closed declarations, 459 recursively checked libraries, both bounds in the joint import')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
