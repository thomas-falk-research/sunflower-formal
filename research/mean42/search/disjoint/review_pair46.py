"""Check the two types of incompatible-ticket bounds at order 72."""
import argparse
from pathlib import Path

from review_exact46 import loaded
from review_score72 import verify as prior
from review_threshold9 import HERE, RESULTS, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    prior(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[331:339]
    assert names == ('MatchedTickets TicketData46 Reprice46 StrongPair46 '
                     'ClashPrice ClashSound ClashData SevenNine').split()
    report, libs = stage('pair46', names, audit[1411:1448], 6, build)
    assert libs == set(names)
    old, new = loaded('score72'), loaded('pair46')
    assert old <= new and len(new-old) == 8 and {Path(p).stem for p in new-old} == libs
    assert 'strong_pair46\n' in report and 'seven_nine46\n' in report
    replay = (RESULTS/'disjoint-pair46-counts.txt').read_text()
    assert 'Overlaps 286150 plans 3985 traces 757752' in replay and 'plans 8144' in replay
    print('Eight additional modules checked, all 497 inherited library paths agree')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
