"""Run the actual finite tests with one premise or charge changed in each."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("assertions required")

for source, stop, literal, changed in [
        ('Witness', 'Lemma outside_witness', '(length K-8)', '(length K-7)'),
        ('PointPrice', 'Definition coversB', 'a*n+b*m', 'a*n+b*n')]:
    text = Path(source + '.v').read_text().split(stop)[0]
    assert text.count(literal) == 1
    for bad, data in enumerate((text, text.replace(literal, changed))):
        Path('BranchControl.v').write_text(data)
        p = subprocess.run(['coqc', *sys.argv[1:], 'BranchControl.v'],
                           capture_output=True, text=True)
        if bad:
            assert p.returncode and ('Unable to unify' in p.stderr or
                                     'expected to have type' in p.stderr), p.stderr[:400]
        else:
            assert not p.returncode, p.stderr[:400]
    print('PASS original and REJECT mutation', source, flush=True)
