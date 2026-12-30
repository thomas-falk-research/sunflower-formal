"""Compile true equalities and then demand conversion failures on mutants."""
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise RuntimeError('assertions required')

prefix = """Require Import TableSix. Import ListNotations. Local Open Scope nat_scope.
Definition a2 := [2;6;12;13].
Definition a3 := [2;6;8;12].
"""
for name, good, bad in [
    ('entry with missing trace', 'enter6',
     'check6 target12 anchors paths5 (tl cross2++cross3) fees0 [sb;sb] 3'),
    ('two-point charge removed', 'local2 [2;6]',
     'check6 (seq 0 14) (a2::anchors) (paths7 a2) [] (tl (fees2 2 6 a2)) [sa;sc] 3'),
    ('missing chain at three points', 'local3 [2;6;8]',
     'check6 (seq 0 13) (a3::anchors) paths5 cross2 (fees3 2 6 a3) [] 4')]:
    for i, term in enumerate((good, bad)):
        expr = '(' + term + ')=true'
        Path('SixControl.v').write_text(prefix + 'Example control : ' + expr +
            '. Proof. exact (eq_refl true <: ' + expr + '). Qed.\n')
        p = run(['coqc', *sys.argv[1:], 'SixControl.v'], capture_output=True, text=True)
        if i:
            assert p.returncode and ('Unable to unify' in p.stderr or
                                     'expected to have type' in p.stderr), p.stderr[:600]
        else:
            assert p.returncode == 0, p.stderr[:600]
    print('PASS original and REJECT mutation', name, flush=True)
