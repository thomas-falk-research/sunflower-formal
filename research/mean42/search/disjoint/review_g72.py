"""Verify receipts for the unrestricted bound with optional object comparison."""
import argparse
import gzip
from pathlib import Path
import re

from review_exact46 import loaded, verify as previous
from review_threshold9 import HERE, RESULTS, inventory, run_log, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    previous(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[321:328]
    assert names == 'NearFrame FrameCells FrameWings FrameLocks FrameGroups FrameCost SeventyTwo'.split()
    body, libs = stage('g72', names, audit[1348:1400], 10, build)
    assert libs == run_log('g73') | run_log('exact46') | set(names)
    assert len(libs) == len(loaded('g72')) == 505
    saved = inventory('g72')
    assert len(saved) == 290
    assert (inventory('g73') | inventory('exact46')).items() <= saved.items()
    with gzip.open(RESULTS/'disjoint-g72-joined.txt.gz', 'rt') as stream:
        joined = stream.read()
    queries = re.findall(r'^Check (\S+)\. Print Assumptions \1\.', (HERE/'AuditBound72.v').read_text(), re.M)
    assert len(queries) == joined.count('Closed under the global context') == 9
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert all('\n'+q.split('.')[-1]+'\n' in joined for q in queries)
    for phrase in ('length A = n /\\ NoDup A', 'In B F -> ~ SetEq A B',
                   'Uniform n F /\\ Distinct F /\\ ~ ContainsKSunflower 3 F',
                   'Uniform b F -> Distinct F -> ~ ContainsKSunflower 3 F -> (length F <= M)',
                   'Uniform n F -> Distinct F -> (length F >= m)%nat -> ContainsKSunflower k F',
                   'SetEq (inter A B) core', 'SubFamilySetEq S F /\\ KSunflower k S'):
        assert phrase in joined
    for statement in ('Regular 4 F -> length F = 73%nat -> False', 'GAtMost 4 72', 'UpperBound 4 3 73'):
        assert statement+'\nClosed under the global context' in body
        assert statement+'\nClosed under the global context' in joined
    counts = (RESULTS/'disjoint-g72-counts.txt').read_text()
    assert 'All 120 ordered surplus patterns' in counts
    assert 'Order 73 floor 27 ordered 1190 survivors 0' in counts
    print('Checked the definitions, both endpoints and the full recursive library list')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
