"""Check both the finite search and its application to arbitrary four-set families."""
import argparse
import gzip
from pathlib import Path

from review_g79 import RESULTS,run_log
from review_wheel import stage
import review_root49


def verify(build=None):
    review_root49.verify(build)
    stage('meeting49','root49','RootMap49 RootCell49 RootPack49 RootAdd49 RootWalk49 Meeting49'.split(),
          233,798,50,build)
    assert len(run_log('meeting49'))==344
    with gzip.open(RESULTS/'disjoint-meeting49-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==13
    assert 'Axioms:' not in joined and 'Error:' not in joined
    report=(RESULTS/'disjoint-meeting49-review.txt').read_text()
    for q in ('MeetingBound 4 49','In R F -> length (Meeting R F) <> 50%nat',
              'walk49 S0 ts n B = true -> False'):
        assert all(q+'\nClosed under the global context' in s for s in (report,joined)),q
    assert all(x in joined for x in ('g4_77','upper_bound_4_3_78','meeting50','shape_coverage49',
                                     'all_cases49','end_sound49','run_root49','exclude50','meeting49'))
    print('Meeting bound and exclusion checked in the joint import of 239 graph modules')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
