"""Exercise the new reflected checks with known cases and corrupted claims."""
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise RuntimeError('assertions required')

prefix = """Require Import SeventhChoice. Import ListNotations.
Local Open Scope nat_scope.
Definition z := Profiles.lab 0 0 0 1.
Definition p := Profiles.cnt 2 2 2 2 2 2.
Definition example5 := [[0;4;5;6];[0;1;7;8];[1;2;9;10];[2;3;11;12];[3;4;13;14]].
Definition corner := [[0;5;6;7];[0;1;8;9];[1;2;3;10];[2;3;4;11];[4;5;6;7]].
"""
for label, term, mutation in [
    ('47 threshold', 'Profiles.allowed_counts Profiles.codes z 4 p && (total47 z 4 p <=? 47)',
     'Profiles.allowed_counts Profiles.codes z 4 p && (total47 z 4 p <=? 46)'),
    ('split design', 'split_entry [7;11;21;26;28;38;41;44;49]%N',
     'split_entry [7;11;21;26;28;38;41;49;49]%N'),
    ('cycle selection', 'any_seven example5', 'any_seven corner')]:
    for i, expr in enumerate((term, mutation)):
        goal = '(' + expr + ')=true'
        Path('SevenControl.v').write_text(prefix + 'Example control : ' +
            goal + '. Proof. exact (eq_refl true <: ' + goal + '). Qed.\n')
        p = run(['coqc', *sys.argv[1:], 'SevenControl.v'], capture_output=True, text=True)
        if i:
            assert p.returncode and ('Unable to unify' in p.stderr or
                                     'expected to have type' in p.stderr), p.stderr[:600]
        else:
            assert p.returncode == 0, p.stderr[:600]
    print('PASS original and REJECT mutation', label)
