"""Audit the cap of 46 at orders from 69 onward, with optional build checks."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

from review_exact46 import loaded
from review_g71 import verify as prior
from review_g79 import HERE, ROOT, RESULTS, check_reports, inventory, module, run_log

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    prior(build)
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[350:355]
    assert names == 'MaxPairs69 PriceAt69 SecondGroup DemandAt69 Cap46'.split()
    decls = []
    for name in names:
        code = (HERE/(name+'.v')).read_text()
        assert not re.search(r'\b(Axiom|Parameter|Admitted|admit|Abort|Conjecture|'
                             r'vm_cast_no_check|native_cast_no_check|exact_no_check)\b', code)
        decls.extend(name+'.'+q for q in re.findall(r'^(?:Theorem|Lemma|Corollary) (\w+)', code, re.M))
    assert decls == audit[1497:1520] and len(decls) == 23
    report = check_reports('cap46', decls)
    for text in ('(69 <= length F)%nat -> length (Meeting R F) = 47%nat -> False',
                 'forall R : list nat, In R F -> (length (Meeting R F) <= 46)%nat',
                 '(length F <= length (Meeting R F) + 26)%nat',
                 'In R F -> (44 <= length (Meeting R F) <= 46)%nat -> False) ->\n       IotaRate.GAtMost 4 68'):
        assert text+'\nClosed under the global context' in report
    assert 'length F = 69%nat ->' in report
    tests = (RESULTS/'disjoint-cap46-tests.txt').read_text()
    assert re.findall('^PASS (.*)$', tests, re.M) == names[1:]
    assert Counter(re.findall(r'^REJECT (\w+) ', tests, re.M)) == dict(
        PriceAt69=1, SecondGroup=1, DemandAt69=2, Cap46=2)
    old, new = loaded('g71'), loaded('cap46')
    saved = inventory('cap46')
    assert len(old & new) == 502 and len(new-old) == len(saved) == 5
    assert run_log('cap46') == {module(p) for p in saved} == set(names)
    for p, digest in saved.items():
        assert sum(s.endswith('/'+p) for s in new-old) == 1
        if build:
            assert (ROOT/p).with_suffix('.v').read_bytes() == (build/p).with_suffix('.v').read_bytes(), p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest() == digest, p
    counts = (RESULTS/'disjoint-cap46-counts.txt').read_text()
    assert 'Score 47 records 176100' in counts and 'Residual records 65 shapes 6' in counts
    assert '272823 overlaps 3926 plans 748839 traces' in counts and '42 alternative plans 10403 traces' in counts
    print('Cap of 46 at 69 or more rows, 23 closed results, six mutations rejected,',
          '502 prior and five new kernel libraries, build compared', bool(build))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
