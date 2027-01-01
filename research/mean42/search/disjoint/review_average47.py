"""Validate the weighted local inequality and arbitrary-family mean bound."""
import argparse
import gzip
from pathlib import Path

from review_g79 import RESULTS,run_log
from review_wheel import stage
import review_meeting49


def verify(build=None):
    review_meeting49.verify(build)
    stage('average47','meeting49','AverageTable47 AverageMove47 AverageWalk47 Average47'.split(),
          239,848,16,build)
    assert len(run_log('average47'))==348
    with gzip.open(RESULTS/'disjoint-average47-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==11
    assert 'Axioms:' not in joined and 'Error:' not in joined
    report=(RESULTS/'disjoint-average47-review.txt').read_text()
    for q in ('In R F -> mass (Meeting R F) <= 47 + gain (weights F) R',
              'tally (fun R : list nat => mass (Meeting R F)) F <= 47 * mass F'):
        assert all(q+'\nClosed under the global context' in s for s in (report,joined)),q
    assert all(x in joined for x in ('g4_77','upper_bound_4_3_78','meeting49','exclude50',
                                     'cert47','walk_sound47','reverse47','local47','average47'))
    print('Weighted inequality and average checked in the joint import of 243 graph modules')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
