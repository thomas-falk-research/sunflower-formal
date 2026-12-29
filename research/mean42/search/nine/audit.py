"""Inspect all statements and dependencies for the new proof roots."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError('enable assertions')

HERE = Path(__file__).resolve().parent
FLAGS = ['-Q','../../proof','','-Q','../../../../coq','Sunflower']
ROOTS = ['Ten','Witnesses','NamedDegrees']
STATEMENTS = '''
FivePatterns.roots16
Witnesses.realizes33 Witnesses.realizes35 Witnesses.realizes65 Witnesses.realizes70 Witnesses.realizes71
Nine.tri_bound Nine.nine_bound Nine.at_least_nine Nine.no_eight Nine.nine_full_limit
Nine.mean_with_eight Nine.nine_reduction Nine.conditional_nine68
Neighbours16.no_codegree_three
Catalogue15.catalogue15 StarCost.cost_from_book Ten.bound15 Ten.star_bound Ten.ten_bound
Ten.at_least_ten Ten.no_nine Ten.ten_full_limit Ten.mean_with_nine Ten.ten_reduction Ten.conditional_ten68
NamedDegrees.degree15_profiles NamedDegrees.zero_budget NamedDegrees.zeros15
'''.split()


def assumptions():
    with TemporaryDirectory() as folder:
        path = Path(folder)/'TestRoots.v'
        path.write_text('Require '+' '.join(ROOTS)+'.\n'+
                        ''.join(f'Check {s}. Print Assumptions {s}.\n' for s in STATEMENTS))
        test = subprocess.run(['coqc',*FLAGS,str(path)],cwd=HERE,text=True,capture_output=True)
        assert not test.returncode and not test.stderr, test.stderr
        assert test.stdout.count('Closed under the global context')==len(STATEMENTS)
        assert 'Axioms:' not in test.stdout
        print(test.stdout.strip())
        print('PASS',len(STATEMENTS),'closed statements',flush=True)


def verify(log):
    data=log.read_text()
    assert data.rstrip().endswith('Modules were successfully checked')
    checked={s.removeprefix('Checking library: ') for s in data.splitlines()
             if s.startswith('Checking library: ')}
    required={p.stem for p in HERE.glob('*.v')}
    assert required<=checked, sorted(required-checked)
    print('PASS recursive coqchk',len(required),'local modules,',len(checked),'libraries total')


def kernel():
    with TemporaryDirectory() as folder:
        log=Path(folder)/'coqchk.log'
        with log.open('w') as out:
            subprocess.run(['coqchk','-bytecode-compiler','yes',*FLAGS,*ROOTS],
                           cwd=HERE,stdout=out,stderr=subprocess.STDOUT,check=True)
        verify(log)


if __name__=='__main__':
    assumptions()
    if '--assumptions-only' not in sys.argv:
        kernel()
