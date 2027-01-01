"""Run the supplied arguments against valid sources and one-premise mutations."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

if not __debug__:
    raise RuntimeError('assertions required')


def controls(module,changes):
    source=Path(__file__).with_name(module+'.v').read_text()
    with TemporaryDirectory(dir=Path.cwd()) as directory:
        probe=Path(directory)/'WheelControl.v'
        for a,b in [('', '')]+changes:
            if a:
                assert source.count(a)==1,a
            probe.write_text(source.replace(a,b,1))
            result=run(['coqc',*sys.argv[1:],str(probe)],capture_output=True,text=True)
            if not a:
                assert not result.returncode,result.stderr
                print('PASS',module,flush=True)
            else:
                assert result.returncode and 'Cannot find witness' in result.stderr,result.stderr
                print('REJECT',module,a,'changed to',b,flush=True)


if __name__=='__main__':
    controls('MixedPath',[('mass F < 3 * delta','mass F <= 3 * delta'),
                           ('11 + 3 * k <= mass P -> In r','10 + 3 * k <= mass P -> In r')])
    controls('Wagner',[('at78 F -> budget8 F 10.','at78 F -> budget8 F 9.'),
                        ('0<=credit8 a b c d x y z t v.', '1<=credit8 a b c d x y z t v.')])
