"""Run from research/mean42 after the main build. Keep this check independent of Eight."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("enable assertions")

ROOT = Path(__file__).resolve().parents[2]
MODULES = ('CycleTest','Cycle')


def command(tool, folder):
    return [tool] + (['-bytecode-compiler','yes'] if tool=='coqchk' else []) + [
        '-Q','../../../coq','Sunflower','-Q',str(folder),'']


def build(folder):
    for name in MODULES:
        src = folder/(name+'.v')
        src.write_bytes(Path(__file__).with_name(src.name).read_bytes())
        print('Compiling',name,flush=True)
        subprocess.run(command('coqc',folder)+[str(src)],cwd=ROOT/'proof',check=True)


def audit(folder):
    for name in MODULES:
        src = folder/(name+'.v')
        assert src.read_bytes()==Path(__file__).with_name(src.name).read_bytes()
    pre = """Require Import Cycle.
From Coq Require Import NArith.
Import ListNotations. Local Open Scope nat_scope.
"""
    def compile_text(code):
        src = folder/'CycleAudit.v'
        src.write_text(pre+code)
        return subprocess.run(command('coqc',folder)+[str(src)],cwd=ROOT/'proof',
                              capture_output=True,text=True)
    names = ('cycles_closed','cycle_limits','at_end','cycle_split','five_cycle')
    test = compile_text(''.join(f'Check {k}. Print Assumptions {k}.\n' for k in names))
    assert not test.returncode and not test.stderr, test.stderr
    assert test.stdout.count('Closed under the global context')==len(names) and 'Axioms:' not in test.stdout
    print(test.stdout.strip())
    print('PASS',len(names),'explicit cycle audits')
    # The first tuple is a regular split leaf, the last is a regular
    # exceptional family with five edges in a different pair graph.
    leaf = '1792;1664;1408;5184;3136;832;704;448;52;44;26;7;21;35;25;41'
    other = '7;11;13;49;81;3328;2816;1792;3200;2688;1664;448;416;28;26;22'
    tests = [('pair limit','limited (3,[1;2]) 2','limited (3,[1;2]) 1'),
             ('distinct count',leaf,leaf.replace('1792','1664')),
             ('intersection test',leaf,other)]
    for name,good,bad in tests:
        for x in (good,bad):
            claim = x if x.startswith('limited') else f'complete_cycle [{x}]%N 13'
            t = compile_text(f'Example test : {claim}=true. Proof. vm_compute. reflexivity. Qed.\n')
            if x==good:
                assert not t.returncode and not t.stderr, t.stderr
            else:
                assert t.returncode and 'Unable to unify' in t.stderr and all(
                    v in t.stderr for v in ('true','false')),t.stderr
        print('PASS',name,'Coq accepted original and rejected mutation',flush=True)


def check_log(path):
    log = path.read_text()
    assert log.rstrip().endswith('Modules were successfully checked')
    modules = {line.removeprefix('Checking library: ') for line in log.splitlines()
               if line.startswith('Checking library: ')}
    assert set(MODULES).union({'SearchSound','SplitLinks'})<=modules
    print('PASS recursive coqchk Cycle, libraries',len(modules))


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        build(folder)
        audit(folder)
        log = folder/'coqchk.log'
        with log.open('w') as out:
            subprocess.run(command('coqchk',folder)+['Cycle'],cwd=ROOT/'proof',stdout=out,
                           stderr=subprocess.STDOUT,check=True)
        check_log(log)


if __name__=='__main__':
    main()
