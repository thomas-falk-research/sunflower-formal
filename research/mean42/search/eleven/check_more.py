"""Compile every additional instance. Check both lists against the exact CSV rows."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import csv,subprocess
from expand import HERE,NAMES,PARTS,instance

STATIC=['Filtered11','Further','Expected','Contract','PairSpectrum']
MODULES=['Band'+letter+p for letter in NAMES for p in PARTS]+STATIC
AUDIT=['Band'+n+p+'.'+k for n in NAMES for p,k in [
    ('Check','cert_rows'),('Blocks','cert_blocks'),('Cost','cost_from_reps'),('Bound','marked_bound')]]
AUDIT+='''Filtered11.prior11 Filtered11.counts11 Filtered11.requirements11
Further.further_limits Further.eleven_profiles Further.eleven_mixed
Further.further_reduction Further.conditional_further68
Contract.point_and_row Contract.exact_fee Contract.whole_row Contract.both_parts
Contract.score_at_69 Contract.no_tight Contract.exclude_ten Contract.lower_limit
Contract.arbitrary_support Contract.spectrum Contract.degree_ranges Contract.remaining_mean Contract.reduction_68
PairSpectrum.triple_moment PairSpectrum.degree_moment PairSpectrum.entire_box
PairSpectrum.band_interior PairSpectrum.nonnegative_combination'''.split()

def emit(folder):
    for n in NAMES:instance(n,folder)
    assert set(STATIC)=={p.stem for p in HERE.glob('*.v')}
    for module in STATIC:
        name=module+'.v'
        (folder/name).write_bytes((HERE/name).read_bytes())

def build(compile_one):
    def schedule(n):
        for p in PARTS:compile_one('Band'+n+p)
    compile_one('Filtered11')
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(schedule,NAMES))
    for module in STATIC[1:]:compile_one(module)

def statements(folder,flags):
    p=folder/'VerifyMore.v'
    pre='Require Contract PairSpectrum. Require Import Further Filtered11 Ten Remaining. Import ListNotations. Local Open Scope Z_scope.\n'
    body=''.join(f'Check {n}. Print Assumptions {n}.\n' for n in AUDIT)
    for name,path,n in [('initial11','zero-eleven',156),('remaining11','eleven-remaining',139)]:
        with open('results/'+path+'.csv') as f:
            data=sorted(tuple(map(int,r)) for r in list(csv.reader(f))[1:])
        assert len(set(data))==n==len(data)
        items=[f'(({a},{b},{c},{d}),({x},{y},{z},{w}))' for a,b,c,d,x,y,z,w in data]
        good='['+';'.join(items)+']'
        bad='['+';'.join(items[:-1])+']'
        body+=f'Example ok_{name} : {name}={good}. Proof. vm_compute. reflexivity. Qed.\n'
        body+=f'Fail Definition short_{name} : {name}={bad} := ltac:(vm_compute;reflexivity).\n'
    p.write_text(pre+body)
    test=subprocess.run(['coqc',*flags,p.name],cwd=folder,capture_output=True,text=True)
    assert not test.returncode and not test.stderr,test.stderr
    assert test.stdout.count('Closed under the global context')==len(AUDIT) and 'Axioms:' not in test.stdout
    print(test.stdout.strip())
    print('PASS',len(AUDIT),'additional closed statements and both CSV comparisons with mutations',flush=True)
