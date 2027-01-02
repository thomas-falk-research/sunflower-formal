"""Check the proof chain and optionally compare every project object to a rebuild."""
import argparse
from collections import Counter
import gzip
import hashlib
from pathlib import Path
import re

from review_exact46 import loaded
from review_g79 import HERE, ROOT, RESULTS, check_reports, inventory, module, run_log
from review_pair46 import verify as prior

if not __debug__:
    raise RuntimeError('assertions required')


def kernel(names, build):
    first, last = run_log('table46'), run_log('g71')
    assert first == set(names[:2]) and last == set(names[2:]) and not first & last
    parent, table, final = map(loaded, ['pair46', 'table46', 'g71'])
    assert parent | table <= final and len(final) == 516
    assert loaded('score72') <= table and len(table) == 499
    assert {Path(p).stem for p in table-parent} == first
    assert len(final-parent) == len(names) and {Path(p).stem for p in final-parent} == first | last
    assert len(final-(table | parent)) == len(last)

    # Follow paths across the recursive check and all four incremental checks.
    checked = set()
    objects = {}
    for key in ['g72', 'score72', 'pair46', 'table46', 'g71']:
        paths, libraries = loaded(key), run_log(key)
        assert len(paths-checked) == len(libraries)
        if checked:
            assert {Path(p).stem for p in paths-checked} == libraries
        checked |= paths
        if key != 'table46':
            new = inventory(key)
            assert not objects.keys() & new.keys()
            objects.update(new)
    assert len(checked) == 527 and len(objects) == 312
    assert {module(p) for p in inventory('g71')} == set(names)
    for p, digest in objects.items():
        assert sum(s.endswith('/'+p) for s in checked) == 1
        if build:
            assert (ROOT/p).with_suffix('.v').read_bytes() == (build/p).with_suffix('.v').read_bytes(), p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest() == digest, p
    assert sum(any(s.endswith('/'+p) for s in final) for p in objects) == 301
    print('All 516 loaded paths covered, 301 project objects for the new bound,',
          '312 across both proofs, build compared', bool(build))


def verify(build):
    prior(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[339:350]
    assert names == ('TopPair46 Shapes46 Remaining46 Bare46 TwentySix Covered46 '
                     'Sixteen SevenLeft FinalSearch46 Finish46 SeventyOne').split()
    kernel(names, build)
    declared = []
    for name in names:
        code = (HERE/(name+'.v')).read_text()
        assert not re.search(r'\b(Axiom|Parameter|Admitted|admit|Abort|Conjecture|'
                             r'vm_cast_no_check|native_cast_no_check|exact_no_check)\b', code)
        declared.extend(name+'.'+q for q in re.findall(r'^(?:Theorem|Lemma|Corollary) (\w+)', code, re.M))
    assert len(declared) == 49 and declared == audit[1448:1497]
    body = check_reports('g71', declared)
    tests = (RESULTS/'disjoint-g71-tests.txt').read_text()
    expected = dict(Shapes46=1, Remaining46=1, TwentySix=2, Sixteen=1, SevenLeft=1, SeventyOne=3)
    assert re.findall('^PASS (.*)$', tests, re.M) == list(expected)
    assert Counter(re.findall(r'^REJECT (\w+) ', tests, re.M)) == expected
    with gzip.open(RESULTS/'disjoint-g71-joined.txt.gz', 'rt') as stream:
        joined = stream.read()
    queries = re.findall(r'^Check (\S+)\. Print Assumptions \1\.', (HERE/'AuditBound71.v').read_text(), re.M)
    assert len(queries) == joined.count('Closed under the global context') == 10
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert all('\n'+q.split('.')[-1]+'\n' in joined for q in queries)
    for phrase in ('length A = n /\\ NoDup A', 'In B F -> ~ SetEq A B',
                   'Uniform n F /\\ Distinct F /\\ ~ ContainsKSunflower 3 F',
                   'Uniform b F -> Distinct F -> ~ ContainsKSunflower 3 F -> (length F <= M)',
                   'Uniform n F -> Distinct F -> (length F >= m)%nat -> ContainsKSunflower k F',
                   'SetEq (inter A B) core', 'SubFamilySetEq S F /\\ KSunflower k S'):
        assert phrase in joined
    for statement in ('Regular 4 F -> length F = 72%nat -> False', 'GAtMost 4 71', 'UpperBound 4 3 72'):
        for report in (body, joined):
            assert statement+'\nClosed under the global context' in report
    counts = (RESULTS/'disjoint-shapes46-counts.txt').read_text()
    more = (RESULTS/'disjoint-shapes46-remaining.txt').read_text()
    assert more.startswith(counts) and 'remaining records 784 shapes 86' in counts
    assert 'Remaining records 604 shapes 46' in counts and 'Remaining shapes 16 labelled records 270' in more
    ends = (RESULTS/'disjoint-g71-counts.txt').read_text()
    assert ends.count('three cells') == 4 and ends.count('all cells') == 3
    assert "('bundles', 186), ('signatures', 90)" in ends
    print('49 declarations closed, joint audit of ten results, nine rejected mutations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
