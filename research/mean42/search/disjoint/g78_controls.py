"""Require valid compilation, then an explicit arithmetic or conversion failure."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

if not __debug__:
    raise RuntimeError('assertions required')


def probes(module,changes):
    source=Path(__file__).with_name(module+'.v').read_text()
    with TemporaryDirectory(dir=Path.cwd()) as folder:
        file=Path(folder)/'OrderProbe.v'
        for before,after,expected in [('', '', '')]+changes:
            if before:
                assert source.count(before)==1,before
            file.write_text(source.replace(before,after,1))
            result=run(['coqc',*sys.argv[1:],str(file)],capture_output=True,text=True)
            if before:
                assert result.returncode and expected in result.stderr,result.stderr
                print('REJECT',module,before,'changed to',after,flush=True)
            else:
                assert not result.returncode,result.stderr
                print('PASS',module,flush=True)


if __name__=='__main__':
    failure='Cannot find witness'
    probes('TwoWay',[('11+2*k<=mass P ->\n NoDup T','10+2*k<=mass P ->\n NoDup T',failure),
                     ('3*l<mass B ->','3*l<=mass B ->',failure)])
    probes('CostPath',[('mass P-10<=lack X P.','mass P-9<=lack X P.',failure)])
    probes('TenCorner',[('9<=length P -> universal78 P x','8<=length P -> universal78 P x',failure)])
    probes('CostTable',[('(e=?22)','(e=?21)','Unable to unify'),
                        ('(3*l<?b)','(4*l<?b)','Unable to unify')])
