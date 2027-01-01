"""Check the order-band and short-cover proof receipts. No claim of g(4) <= 73."""
import argparse
import gzip
import hashlib
import re
from pathlib import Path
from review_g79 import HERE, RESULTS, ROOT, inventory, run_log, module, check_reports

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build=None):
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    old = inventory('g74')
    previous = run_log('g74')
    assert roots[284:287] == ['Band74', 'Capacity74', 'MissTickets']
    with gzip.open(RESULTS/'disjoint-frontier74-joined.txt.gz', 'rt') as f:
        joint = f.read()
    assert joint.count('Closed under the global context') == 11
    assert 'Axioms:' not in joint and 'Error:' not in joint
    for key, names, queries, n in [('band74', roots[284:286], audit[1123:1149], 5),
                                    ('miss34', roots[286:287], audit[1149:1153], 2)]:
        declared = []
        for name in names:
            code = (HERE/(name+'.v')).read_text()
            assert not re.search(r'\b(Axiom|Parameter|Admitted|admit|Abort|Conjecture|vm_cast_no_check)\b', code)
            declared.extend(name+'.'+q for q in re.findall(r'^(?:Theorem|Lemma|Corollary) (\w+)', code, re.M))
        assert declared == queries
        report = check_reports(key, queries)
        if key == 'band74':
            for text in (report, joint):
                assert 'g4_73_of_cap46\n' in text and 'length F = 74%nat -> In R F' in text
                assert 'IotaRate.GAtMost 4 73\nClosed under the global context' in text
                assert 'large_meeting74\n' in text and 'sparse_vertex74\n' in text
        else:
            for text in (report, joint):
                assert 'partial_cover34\n' in text and 'few_traces34\n' in text
                assert 'length (avoiding34 F a b) <= 37' in text
        controls = (RESULTS/f'disjoint-{key}-tests.txt').read_text()
        assert controls.count('PASS ') == len(names) and controls.count('REJECT ') == n
        libs = run_log(key)
        assert libs-previous == set(names)
        saved = inventory(key)
        assert {module(p) for p in saved} == {q for q in libs if not q.startswith('Coq.')}
        assert all(old[p] == h for p, h in saved.items() if module(p) not in names)
        if build:
            for p, h in saved.items():
                assert (ROOT/p).with_suffix('.v').read_bytes() == (build/p).with_suffix('.v').read_bytes(), p
                assert hashlib.sha256((build/p).read_bytes()).hexdigest() == h, p
            print('Exact sources and objects', key, len(saved))
        print(key, 'closed', len(queries), 'recursive libraries', len(libs), 'rejected mutations', n)
    external = (RESULTS/'disjoint-frontier74-tests.txt').read_text()
    for phrase in ('21022', '1741', '9960', 'Rejected four corrupted cover records', 'classes 54 survive 0'):
        assert phrase in external
    print('External replay counts present. The meeting cap at order 74 is still an explicit premise.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
