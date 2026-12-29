"""Rebuild all price instances in a temporary directory. Run from research/mean42."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import csv,hashlib,shutil,sys
import subprocess
from instantiate import HERE,NINE,NAMES,PARTS,instance
import audit

if not __debug__:
    raise RuntimeError('enable assertions')

BASE=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'zero'))
import extension
sys.path.insert(0,str(HERE.parent/'eleven'))
import check_more
sys.path.insert(0,str(HERE.parent/'small'))
import check_pair
import check_short
sys.path.insert(0,str(HERE.parent/"graph"))
import check_graph
ELEVEN='--with-eleven' in sys.argv
FLAGS=['-Q',str(BASE/'proof'),'','-Q',str(NINE),'','-Q',str(BASE.parents[1]/'coq'),'Sunflower']
GENERATED=['Mix'+n+p for n in NAMES for p in PARTS]
LOCAL=GENERATED+['Remaining','Range']+(extension.MODULES+check_more.MODULES+check_pair.MODULES+check_short.MODULES+check_graph.MODULES if ELEVEN else [])

def emit(folder):
    if ELEVEN:
        extension.emit(folder)
        check_more.emit(folder)
        check_pair.emit(folder)
        check_short.emit(folder)
        check_graph.emit(folder)
    for name in NAMES:instance(name,folder)
    for name in ('Remaining.v','Range.v'):
        (folder/name).write_bytes((HERE/name).read_bytes())

def build(folder):
    def compile_one(m):
        print('Compiling',m,flush=True)
        subprocess.run(['coqc',*FLAGS,m+'.v'],cwd=folder,check=True)
    def schedule(name):
        for p in PARTS:
            compile_one('Mix'+name+p)
    compile_one('Remaining')
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(schedule,NAMES))
    compile_one('Range')
    if ELEVEN:
        extension.build(compile_one)
        check_more.build(compile_one)
        check_pair.build(compile_one)
        check_short.build(compile_one)
        check_graph.build(compile_one)

def statements(folder):
    if ELEVEN:
        extension.statements(folder,FLAGS)
        check_more.statements(folder,FLAGS)
        check_pair.statements(folder,FLAGS)
        check_short.statements(folder,FLAGS)
        check_graph.statements(folder,FLAGS)
    names=['Mix'+n+p+'.'+k for n in NAMES for p,k in
           [('Check','cert_rows'),('Blocks','cert_blocks'),('Cost','cost_from_book'),('Bound','star_bound')]]
    names+=['membership','twenty_left','mix_test','profile_limits','ten_profiles',
            'ten_mixed','mean_outside','range_reduction','conditional_range68']
    def compile_body(body):
        path=folder/'VerifyRange.v'
        path.write_text('Require Import Ten Remaining Range. Import ListNotations. Local Open Scope Z_scope.\n'+body)
        return subprocess.run(['coqc',*FLAGS,path.name],cwd=folder,capture_output=True,text=True)
    res=compile_body(''.join(f'Check {n}. Print Assumptions {n}.\n' for n in names))
    assert not res.returncode and not res.stderr,res.stderr
    assert 'Axioms:' not in res.stdout and res.stdout.count('Closed under the global context')==len(names)
    print(res.stdout.strip())
    print('PASS',len(names),'additional closed statements',flush=True)
    with (BASE/'results/range-ten.csv').open() as f:
        data=list(csv.reader(f))[1:]
    assert len(data)==20 and all(len(row)==8 for row in data)
    pairs=['(('+','.join(row[:4])+'),('+','.join(row[4:])+'))' for row in data]
    def literal(p):return '['+';'.join(p)+']'
    cases=[
        ('profile list','remaining10='+literal(pairs),'remaining10='+literal(pairs[:-1])),
        ('profile count','length remaining10=20%nat','length remaining10=19%nat'),
        ('threshold equality','score 960 1680 1500 1200 (0,0,8,2)=14400',
                              'score 960 1680 1500 1200 (0,0,8,2)=14401'),
        ('second schedule','MixBBound.loss10 15=990','MixBBound.loss10 15=991'),
        ('third schedule','MixCBound.loss10 14=1540','MixCBound.loss10 14=1539')]
    for label,good,bad in cases:
        for claim in [good,bad]:
            t=compile_body(f'Example test : {claim}. Proof. vm_compute. reflexivity. Qed.\n')
            if claim==good:
                assert not t.returncode and not t.stderr,t.stderr
            else:
                assert t.returncode and 'Unable to unify' in t.stderr,t.stderr
        print('PASS original, REJECT mutation',label,flush=True)

def verify(log):
    audit.verify(log)
    checked={line.removeprefix('Checking library: ') for line in log.read_text().splitlines()
             if line.startswith('Checking library: ')}
    assert set(LOCAL)<=checked,sorted(set(LOCAL)-checked)
    print('PASS',len(LOCAL),'extra modules in same recursive run')

def object_log(folder,out):
    """Retain digests of the temporary proof objects for independent comparisons."""
    with out.open('w') as fp:
        for m in sorted(LOCAL):
            path=folder/(m+'.vo')
            print(hashlib.sha256(path.read_bytes()).hexdigest(),path.name,sep='  ',file=fp)

def kernel(folder,log):
    with log.open('w') as f:
        subprocess.run(['coqchk','-bytecode-compiler','yes',*FLAGS,'Range','Witnesses','NamedDegrees',
                        *(extension.ROOTS+['Further','Contract','PairSpectrum','GraphFlags','Short']+check_graph.ROOTS if ELEVEN else [])],
                       cwd=folder,stdout=f,stderr=subprocess.STDOUT,check=True)
    verify(log)

if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        folder=Path(tmp)
        emit(folder)
        build(folder)
        statements(folder)
        log=folder/'kernel.log'
        kernel(folder,log)
        if ELEVEN:
            shutil.copyfile(log,BASE/'results/eleven-recursive.log')
            object_log(folder,BASE/'results/eleven-objects.log')
