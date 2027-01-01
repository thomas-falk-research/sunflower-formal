"""Compile the actual proof, then weaken each of three premises and retry it."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

if not __debug__:
    raise RuntimeError('assertions required')

source=Path(__file__).with_name('NinePath.v').read_text()
changes=[
    ('13<=mass P','12<=mass P','lower P by one'),
    ('20<=mass P+mass B-lack P B','19<=mass P+mass B-lack P B','allow another P,B meeting'),
    ('26<=mass A+mass Q-lack A Q','25<=mass A+mass Q-lack A Q','allow another A,Q meeting')]

with TemporaryDirectory(dir=Path.cwd()) as directory:
    probe=Path(directory)/'NineControl.v'
    for text,label in [(source,'unaltered proof')]+[(source.replace(a,b),n) for a,b,n in changes]:
        probe.write_text(text)
        result=run(['coqc',*sys.argv[1:],str(probe)],capture_output=True,text=True)
        if text==source:
            assert label=='unaltered proof' and not result.returncode,result.stderr
            print('PASS',label,flush=True)
        else:
            assert result.returncode and 'Cannot find witness' in result.stderr,result.stderr
            print('REJECT',label,flush=True)
