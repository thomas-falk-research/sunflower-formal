"""Check the order-78 exclusion receipts and optionally every rebuilt project object."""
import argparse
import gzip
from pathlib import Path

from review_g79 import RESULTS, run_log
from review_wheel import stage
import review_wheel


def verify(build=None):
    review_wheel.verify(build)
    names='TwoWay CostTable CostPath Count78 TenCorner SeventySeven'.split()
    stage('g78','wheel',names,214,677,38,build)
    libraries=run_log('g78')
    assert len(libraries)==416 and sum(not m.startswith('Coq.') for m in libraries)==201
    with gzip.open(RESULTS/'disjoint-g78-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==9
    assert 'Axioms:' not in joined and 'Error:' not in joined
    report=(RESULTS/'disjoint-g78-review.txt').read_text()
    for item in ('g4_77\n     : IotaRate.GAtMost 4 77',
                 'upper_bound_4_3_78\n     : UpperBound 4 3 78'):
        assert item+'\nClosed under the global context' in report and item in joined
    print('Both final statements verified in the joint import of all 220 graph modules')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
