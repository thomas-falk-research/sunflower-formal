"""Negative controls. Recompute two false strengthenings in Coq itself."""
import subprocess
import sys
from pathlib import Path

# Run in the scratch build. Keep the defining expressions for the table tests.
for source,stop,original,changed in [
    ('Design','Lemma same_len','[0;0;0;1;1;2;3]','[0;0;0;0;1;2;3]'),
    ('Crossing','Lemma cross_result','(4<=?j)','(5<=?j)')]:
    text=Path(source+'.v').read_text().split(stop)[0]
    assert text.count(original)==1
    if source=='Crossing':
        text='Require Import Petals. Import ListNotations. Local Open Scope nat_scope.\n'+text[text.index('Definition can_hit'):]
    for bad,data in enumerate((text,text.replace(original,changed))):
        Path('OverlapControl.v').write_text(data)
        p=subprocess.run(['coqc',*sys.argv[1:],'OverlapControl.v'],capture_output=True,text=True)
        if bad:
            assert p.returncode and ('Unable to unify' in p.stderr or 'expected to have type' in p.stderr),p.stderr[:400]
        else:
            assert not p.returncode,p.stderr[:400]
    print('PASS original and REJECT mutation',source,flush=True)
