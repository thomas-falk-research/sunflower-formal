"""Build the three specializations and recursively check them with all previous roots."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from refine import instance, RATES, PARTS, name, HERE, PROOF, ROOT

if not __debug__:
    raise RuntimeError('enable assertions')

MAIN = 'PairMultiplicity NeighbourControl Five Identities Records SixEdges Seven Eight Rooted'.split()
EXTRA = [name(u)+p for u in RATES for p in (*PARTS,'Bound')]+['Refined']
CORE = {p.stem for p in PROOF.glob('*.v')}
LOG = ROOT/'results/recursive.log'


def args(folder):
    return ['-Q','../../../coq','Sunflower','-Q',str(folder),'']


def emit(folder):
    for u in RATES:
        instance(u,folder)
    (folder/'Refined.v').write_bytes((HERE/'Refined.v').read_bytes())


def compile_all(folder):
    for module in EXTRA:
        print('Compiling',module,flush=True)
        subprocess.run(['coqc',*args(folder),str(folder/(module+'.v'))],cwd=PROOF,check=True)


def audit(folder):
    prefix = 'Require Import Refined.\n'
    names = [name(u)+part+'.'+lemma for u in RATES for part,lemma in
             [('Blocks','cert_blocks'),('Check','cert_rows'),('Bound','mix_bound')]]
    names += ['distribution','three_bounds','verified_list','no_listed','mean_listed',
              'refined_reduction','conditional_refined68']
    def run(text):
        src = folder/'RefinedAudit.v'
        src.write_text(prefix+text)
        return subprocess.run(['coqc',*args(folder),str(src)],cwd=PROOF,text=True,capture_output=True)
    output = run(''.join(f'Check {k}. Print Assumptions {k}.\n' for k in names))
    assert not output.returncode and not output.stderr, output.stderr
    assert output.stdout.count('Closed under the global context')==len(names) and 'Axioms:' not in output.stdout
    print(output.stdout.strip())
    print('PASS',len(names),'explicit refinement audits',flush=True)
    # The first histogram is a sharp exclusion by unit 816. The second
    # passes all three numerical thresholds. Both have eight exceptions.
    for h in ('(2,0,0,6)','(0,0,0,8)'):
        c = run('From Coq Require Import ZArith. Local Open Scope Z_scope.\n'+
                f'Example claim : short {h}=true. Proof. vm_compute. reflexivity. Qed.\n')
        if h=='(2,0,0,6)':
            assert not c.returncode and not c.stderr,c.stderr
        else:
            assert c.returncode and all(s in c.stderr for s in ('Unable to unify','true','false')),c.stderr
    print('PASS histogram Coq accepted original and rejected mutation',flush=True)


def kernel(folder,log):
    with log.open('w') as f:
        subprocess.run(['coqchk','-bytecode-compiler','yes',*args(folder),*MAIN,'Refined'],
                       cwd=PROOF,check=True,stdout=f,stderr=subprocess.STDOUT)


def check_log(log):
    data = log.read_text()
    checked = {s.removeprefix('Checking library: ') for s in data.splitlines()
               if s.startswith('Checking library: ')}
    assert data.rstrip().endswith('Modules were successfully checked')
    assert (CORE|set(EXTRA))<=checked
    print('PASS recursive coqchk',len(CORE),'core,',len(EXTRA),'refinement modules,',
          len(checked),'libraries total')


if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        emit(folder)
        compile_all(folder)
        audit(folder)
        kernel(folder,LOG)
        check_log(LOG)
