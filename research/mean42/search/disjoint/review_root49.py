"""Check the finite search, root-shape coverage and endpoint proof records."""
import argparse
import gzip
from pathlib import Path

from review_g79 import RESULTS
from review_wheel import stage


def verify(build=None):
    stage('root49','fifty','RootTable49 RootShapes49 RootEnds49 RootSearch49 RootSound49'.split(),
          228,772,26,build)
    with gzip.open(RESULTS/'disjoint-root49-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==8
    assert 'Axioms:' not in joined and 'Error:' not in joined
    report=(RESULTS/'disjoint-root49-review.txt').read_text()
    for q in ('length (Meeting R F) = 50%nat -> attained49 F R',
              'search49 = true','end49 S n B = true -> False'):
        assert all(q+'\nClosed under the global context' in s for s in (report,joined))
    assert all(x in joined for x in ('g4_77','upper_bound_4_3_78','meeting50','shape_coverage49',
                                     'large_edge49','cover_bound49','all_cases49','end_sound49'))
    print('Search and endpoint reports checked in the joint import of 233 graph modules')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
