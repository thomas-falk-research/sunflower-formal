"""Paired kernel replay tests for enumeration and matching."""
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise RuntimeError("assertions required")
for label, goal, mutated in [
    ('frontier', 'walk13 prog00 starts00=ends00',
     'walk13 prog00 starts00=tl ends00'),
    ('permutation', 'ids_ok leaves13 matches13=true',
     'ids_ok leaves13 ((0,[])::tl matches13)=true'),
    ('missing leaf', 'ids_ok leaves13 matches13=true',
     'ids_ok (tl leaves13) matches13=true'),
    ('invalid prune', 'retain [7;11]%N 1%N=true',
     'retain [7;11]%N 1%N=false')]:
    for i, term in enumerate([goal, mutated]):
        Path('CoverageControl.v').write_text(
            'Require Import Coverage13 Order00. Import ListNotations. Local Open Scope nat_scope.\n'
            'Example control : ' + term + '. Proof. exact (eq_refl (' +
            term.split('=')[1] + ') <: ' + term + '). Qed.\n')
        p = run(['coqc', *sys.argv[1:], 'CoverageControl.v'], capture_output=True, text=True)
        if i:
            assert p.returncode and ('Unable to unify' in p.stderr or
                                     'expected to have type' in p.stderr), p.stderr[:400]
        else:
            assert p.returncode == 0, p.stderr[:400]
    print('PASS original and REJECT mutation', label)
