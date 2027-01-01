"""Check the order-77 complete Wagner obstruction and its verification records."""
import argparse
import gzip
from pathlib import Path

from review_g79 import RESULTS, HERE, run_log
from review_wheel import stage
import review_g78


def verify(build=None):
    review_g78.verify(build)
    stage('w77','g78','Relay PairLock WTable WRing WBound'.split(),220,715,33,build)
    libraries=run_log('w77')
    assert len(libraries)==421 and sum(not m.startswith('Coq.') for m in libraries)==206
    roots=next(x[7:-1].split() for x in (HERE/'check.sh').read_text().splitlines()
               if x.startswith('roots='))
    assert len(set(roots[:220]) & run_log('g78'))==113
    assert len(set(roots[:225]) & libraries)==118
    with gzip.open(RESULTS/'disjoint-w77-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==6
    assert 'Axioms:' not in joined and 'Error:' not in joined
    report=(RESULTS/'disjoint-w77-review.txt').read_text()
    conclusion='Regular 4 L -> length L = 77%nat -> ring77 L A B C D E F G H -> False'
    assert all(conclusion+'\nClosed under the global context' in s for s in (report,joined))
    assert all(x in joined for x in ('g4_77','upper_bound_4_3_78','universal_relay',
                                     'force_bond77','table77','exclude_wagner77'))
    print('Complete Wagner obstruction checked in the joint import of 225 graph modules')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
