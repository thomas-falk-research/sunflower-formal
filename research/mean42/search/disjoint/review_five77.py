"""Validate the conditional order-77 profile reduction and new verification records."""
import argparse
import gzip
from pathlib import Path

from review_g79 import RESULTS, run_log
from review_wheel import stage
import review_w77


def verify(build=None):
    review_w77.verify(build)
    stage('five77','w77','Reverse77 Five77 Count77'.split(),225,748,24,build)
    libraries=run_log('five77')
    assert len(libraries)==424 and sum(not m.startswith('Coq.') for m in libraries)==209
    with gzip.open(RESULTS/'disjoint-five77-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==10
    assert 'Axioms:' not in joined and 'Error:' not in joined
    report=(RESULTS/'disjoint-five77-review.txt').read_text()
    for q in (r'length profiles77 = 1250%nat /\ length codes77 = 133%nat',
              r'In v profiles77 /\ In (code77 v) codes77'):
        assert all(q+'\nClosed under the global context' in s for s in (report,joined))
    assert all(x in joined for x in ('g4_77','upper_bound_4_3_78','exclude_wagner77',
                                     'price_paid77','counts77','classify77'))
    print('Conditional profile classification checked in the joint import of 228 graph modules')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
