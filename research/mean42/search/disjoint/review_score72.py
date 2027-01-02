"""Validate the score-47 exclusion on the same objects as the 72 bound."""
import argparse
from pathlib import Path

from review_exact46 import loaded
from review_g72 import verify as bound
from review_threshold9 import HERE, RESULTS, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    bound(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[328:331]
    assert names == ['IntersectTickets', 'Reprice72', 'Score72']
    report, libs = stage('score72', names, audit[1400:1411], 6, build)
    assert libs == set(names)
    old, new = loaded('g72'), loaded('score72')
    assert len(new-old) == 3 and {Path(p).stem for p in new-old} == libs
    assert len(new & old) == 494
    assert '(length (Meeting R F) <= 46)%nat' in report
    assert 'length (Meeting R F) = 46%nat\nClosed under the global context' in report
    replay = (RESULTS/'disjoint-score72-counts.txt').read_text()
    assert replay.count('Retest ') == 14 and replay.count('used Intersect') == 7
    assert 'Replayed 3926 plans 748839 traces' in replay
    print('Three extra modules checked with 494 shared libraries from the recursive bound')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
