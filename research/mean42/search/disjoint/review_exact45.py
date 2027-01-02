"""Check the order-71 reduction and the exact premise still needed for 70."""
import argparse
from pathlib import Path

from review_cap46 import verify as prior
from review_exact46 import loaded
from review_threshold9 import HERE, RESULTS, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    prior(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[355:359]
    assert names == 'Reprice71 Groups71 Shapes71 Exact45'.split()
    report, libs = stage('exact45', names, audit[1520:1541], 6, build)
    assert libs == set(names)
    old, new = loaded('g71') | loaded('cap46'), loaded('exact45')
    assert old <= new and len(old) == 521 and len(new) == 525
    assert {Path(p).stem for p in new-old} == libs
    for text in ('length F = 71%nat -> In R F -> length (Meeting R F) = 46%nat -> False',
                 'forall R : list nat, In R F -> (length (Meeting R F) <= 45)%nat',
                 'exists R : list nat, In R F /\\ length (Meeting R F) = 45%nat',
                 'length F = 71%nat -> In R F -> length (Meeting R F) <> 45%nat) ->\n       IotaRate.GAtMost 4 70'):
        assert text+'\nClosed under the global context' in report
    counts = (RESULTS/'disjoint-exact45-counts.txt').read_text()
    assert 'plans 12129 traces 2250929' in counts and 'Changed plans 20' in counts
    print('All 521 inherited library paths accounted for, order 71 reduced to score 45')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
