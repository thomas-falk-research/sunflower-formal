"""Changing a guard point to an absent label must break its certificate."""
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise RuntimeError("assertions required")
for bad, y in enumerate(['snd item', '99%nat']):
    term = 'guard (fst item) (' + y + ')=true'
    Path('GuardControl.v').write_text('Require Import Guards13.\n'
        'Import ListNotations. Definition item := hd ([],0%nat) guarded13.\n'
        'Example control : ' + term + '. Proof. exact (eq_refl true <: ' + term + '). Qed.\n')
    p = run(['coqc', *sys.argv[1:], 'GuardControl.v'], capture_output=True, text=True)
    if bad:
        assert p.returncode and ('Unable to unify' in p.stderr or
                                 'expected to have type' in p.stderr), p.stderr[:400]
    else:
        assert p.returncode == 0, p.stderr[:400]
print('PASS original and REJECT mutation guard point')
