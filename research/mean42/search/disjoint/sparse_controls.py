"""Compile the actual proof, then weaken each of three premises and retry it."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

if not __debug__:
    raise RuntimeError('assertions required')

source=Path(__file__).with_name('SparsePath.v').read_text()
changes=[
    ('14<=mass P','13<=mass P','allow only thirteen end rows'),
    ('11<=mass (cheap79 Q A)','10<=mass (cheap79 Q A)','allow only ten low-meeting rows'),
    ('2*(mass B-10)<=lack','2*(mass B-10)+1<=lack','add one to the first diagonal lower bound')]

with TemporaryDirectory(dir=Path.cwd()) as directory:
    probe=Path(directory)/'SparseControl.v'
    for text,label in [(source,'unaltered proof')]+[(source.replace(a,b),n) for a,b,n in changes]:
        probe.write_text(text)
        result=run(['coqc',*sys.argv[1:],str(probe)],capture_output=True,text=True)
        if text==source:
            assert label=='unaltered proof' and not result.returncode,result.stderr
            print('PASS',label,flush=True)
        else:
            error=('expected to have type "11 <= mass (cheap79 Q A)"'
                   if label=='allow only ten low-meeting rows' else 'Cannot find witness')
            assert result.returncode and error in result.stderr,result.stderr
            print('REJECT',label,flush=True)
