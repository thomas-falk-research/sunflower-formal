"""Check the order-dependent cap and joint statements against their proof records."""
import argparse
import gzip
from pathlib import Path

from review_threshold9 import HERE, RESULTS, inventory, run_log, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[294:299]
    assert names == 'Reprice49 Extra69 Pair69 Cap69 Window69'.split()
    body, libs = stage('window69', names, audit[1203:1217], 8, build)
    expected = run_log('threshold9') | run_log('miss34') | run_log('g74')
    assert libs-expected == set(names)
    assert inventory('threshold9').items() <= inventory('window69').items()
    with gzip.open(RESULTS/'disjoint-window69-joined.txt.gz', 'rt') as f:
        joint = f.read()
    assert joint.count('Closed under the global context') == 9
    assert 'Axioms:' not in joint and 'Error:' not in joint
    assert 'IotaRate.GAtMost 4 74\nClosed under the global context' in joint
    for report in (body, joint):
        for phrase in ('cap47_at69\n', '69 <= length F', 'length (Meeting R F) <= 47',
                       'exact47_at74\n', 'length F = 74', 'length (Meeting R F) = 47',
                       'g4_73_of_no47\n', 'length (Meeting R F) <> 47',
                       'g4_68_of_window69\n', '44 <= length (Meeting R F) <= 47'):
            assert phrase in report, phrase
    print('Window69 implications match their explicit premises. See SeventyThree for the unconditional bound.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
