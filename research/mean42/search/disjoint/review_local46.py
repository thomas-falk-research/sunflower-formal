"""Check the pair-plus-triple proof against the inherited recursive verification."""
import argparse
import gzip
from pathlib import Path

from review_exact46 import loaded
from review_g73 import verify as bound
from review_threshold9 import HERE, RESULTS, inventory, run_log, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    bound(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[319:321]
    assert names == ['MixedCover46', 'LocalBases46']
    body, libs = stage('local46', names, audit[1341:1348], 4, build)
    assert libs == set(names) and not (libs & run_log('g73'))
    assert not (inventory('g73').keys() & inventory('local46').keys())
    old, new = loaded('g73'), loaded('local46')
    assert len(new) == 345 and len(new-old) == 2
    assert {Path(f).stem for f in new-old} == set(names)
    assert 'three_local_caps46\n' in body and 's F R (name46 L 0) <= 6' in body
    with gzip.open(RESULTS/'disjoint-local46-joined.txt.gz', 'rt') as stream:
        joint = stream.read()
    reports = joint.split('Closed under the global context')
    assert len(reports) == 196 and not reports[-1].strip() and 'Axioms:' not in joint
    assert [r.split()[0].split('.')[-1] for r in reports[:-1]] == [
        q.split('.')[-1] for q in audit[1153:1348]]
    result = (RESULTS/'disjoint-local46-counts.txt').read_text()
    assert 'rejected all 19 single-row deletions' in result
    assert result.count('Local ') == 9
    assert 'Order 73 all signatures locally covered 7238' in result
    assert 'Order 72 all signatures locally covered 16839' in result
    print('343 inherited libraries from the bound, both new libraries checked separately')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
