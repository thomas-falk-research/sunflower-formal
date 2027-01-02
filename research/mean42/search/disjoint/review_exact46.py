"""Verify the incremental extension against the recursively checked bound."""
import argparse
import gzip
from pathlib import Path
import re

from review_g73 import verify as bound
from review_threshold9 import HERE, RESULTS, inventory, run_log, stage

if not __debug__:
    raise RuntimeError('assertions required')


def loaded(key):
    with gzip.open(RESULTS/f'disjoint-{key}-kernel.log.gz', 'rt') as stream:
        items = re.findall(r'^\[intern (.*?\.vo) \.\.\.$', stream.read(), re.M)
    assert len(items) == len(set(items))
    return set(items)


def verify(build):
    bound(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[315:319]
    assert names == ['LastTwo47', 'Reprice73', 'Tight73', 'Exact46']
    body, libs = stage('exact46', names, audit[1328:1341], 6, build)
    assert libs == set(names)
    assert not (libs & run_log('g73'))
    assert not (inventory('g73').keys() & inventory('exact46').keys())
    old, new = loaded('g73'), loaded('exact46')
    assert len(old) == len(run_log('g73')) == 494
    assert old <= new and len(new) == 498
    assert {Path(f).stem for f in new-old} == set(names)
    for phrase in ('(length (Meeting R F) <= 46)%nat', 'length (Meeting R F) = 46%nat',
                   'length (Meeting R F) <> 46%nat) ->\n       IotaRate.GAtMost 4 72'):
        assert phrase in body
    counts = (RESULTS/'disjoint-exact46-counts.txt').read_text()
    assert counts.count('Price 41 ') == 6 and 'Retested 3926' in counts
    assert "('signatures', 18)" in counts
    print('All 494 inherited libraries used the same paths. The four extra libraries were each checked.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
