"""Verify the nine-row obstruction and variable-degree proof records."""
import argparse
import hashlib
import re
from pathlib import Path

from review_g79 import HERE, RESULTS, ROOT, inventory, run_log, module, check_reports

if not __debug__:
    raise RuntimeError('assertions required')


def stage(key, names, queries, failures, build):
    declared = []
    for name in names:
        code = (HERE/(name+'.v')).read_text()
        assert not re.search(r'\b(Axiom|Parameter|Admitted|admit|Abort|Conjecture|vm_cast_no_check)\b', code)
        declared.extend(name+'.'+q for q in re.findall(r'^(?:Theorem|Lemma|Corollary) (\w+)', code, re.M))
    assert declared == queries
    report = check_reports(key, queries)
    tests = (RESULTS/f'disjoint-{key}-tests.txt').read_text()
    assert re.findall('^PASS (.*)$', tests, re.M) == names
    assert tests.count('REJECT ') == failures
    saved = inventory(key)
    libs = run_log(key)
    assert {module(p) for p in saved} == {q for q in libs if not q.startswith('Coq.')}
    assert len(saved) == len({module(p) for p in saved})
    previous = inventory('g74') | inventory('band74') | inventory('miss34')
    for p, h in saved.items():
        if p in previous:
            assert previous[p] == h, p
        if build:
            assert (ROOT/p).with_suffix('.v').read_bytes() == (build/p).with_suffix('.v').read_bytes(), p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest() == h, p
    print(key, 'closed', len(queries), 'libraries', len(libs), 'project objects', len(saved),
          'rejected mutations', failures, 'build compared', bool(build))
    return report, libs


def verify(build=None):
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[287:294]
    assert names == 'NineContact RingNine ZeroFrame CellsNine GroupsNine CostNine ThresholdNine'.split()
    report, libs = stage('ring9', names[:2], audit[1153:1162], 4, build)
    assert 'no_nine_ring\n' in report and 'no_path_nine\n' in report
    assert libs-run_log('g74') == set(names[:2])
    body, more = stage('threshold9', names[2:], audit[1162:1203], 8, build)
    assert more == libs | run_log('band74') | set(names[2:])
    assert inventory('ring9').items() <= inventory('threshold9').items()
    assert 'sparse69_25\n' in body and 'large_meeting72\n' in body
    assert 'length (miss R F) <= 25' in body and 'length (miss R F) <= 26' in body
    counts = (RESULTS/'disjoint-threshold9-counts.txt').read_text()
    assert counts.count('after clean paths 0') == 6 and '19600' in counts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
