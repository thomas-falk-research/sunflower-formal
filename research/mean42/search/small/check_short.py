"""Build the three schedules and compare both full profile lists with CSV."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import csv,subprocess
from build import HERE,PARTS,emit_one
import check_pair
NAMES='HIJ'
STATIC=['AllProfiles','Short']
MODULES=['Short'+n+p for n in NAMES for p in PARTS]+STATIC
AUDIT=['Short'+n+p+'.'+k for n in NAMES for p,k in [
    ('Check','cert_rows'),('Blocks','cert_blocks'),('Book','ext_account_split'),
    ('Cost','cost_from_reps'),('Bound','short_bound')]]
AUDIT+='''AllProfiles.earlier_coverage AllProfiles.ledger_counts Short.short_limits
Short.all_profiles AllProfiles.low_points Short.degree13_limits Short.mean_short Short.short_reduction Short.conditional_short68
Short.compare_mean Short.compare_bound'''.split()

def emit(folder):
    for n in NAMES:emit_one(n,folder)
    assert set(STATIC+check_pair.MODULES)=={p.stem for p in HERE.glob('*.v')}
    for module in STATIC:
        name=module+'.v'
        (folder/name).write_bytes((HERE/name).read_bytes())

def build(compile_one):
    def schedule(n):
        for p in PARTS:compile_one('Short'+n+p)
    compile_one('AllProfiles')
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(schedule,NAMES))
    compile_one('Short')

def compare():
    body=''
    for name,file,count in [('earlier','prior',1411),('survivors','remaining',1356)]:
        with open('results/short-'+file+'.csv') as f:
            rows=[tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
        assert len(rows)==len(set(rows))==count and all(11<=sum(r[:4])<=18 for r in rows)
        for e in range(11,19):
            items=[f'(({a},{b},{c},{d}),({x},{y},{z},{w}))' for a,b,c,d,x,y,z,w in rows if a+b+c+d==e]
            good='['+';'.join(items)+']'
            bad='['+';'.join(items[:-1])+']'
            body+=f'Example check_{name}{e} : {name} {e}={good}. Proof. vm_compute. reflexivity. Qed.\n'
            body+=f'Fail Definition remove_{name}{e} : {name} {e}={bad} := ltac:(vm_compute;reflexivity).\n'
    return body

def statements(folder,flags):
    p=folder/'VerifyShort.v'
    pre='Require Short. Require Import AllProfiles Ten Remaining. Import ListNotations. Local Open Scope Z_scope.\n'
    body=''.join(f'Check {n}. Print Assumptions {n}.\n' for n in AUDIT)
    p.write_text(pre+body+compare())
    test=subprocess.run(['coqc',*flags,p.name],cwd=folder,capture_output=True,text=True)
    assert not test.returncode and not test.stderr,test.stderr
    assert test.stdout.count('Closed under the global context')==len(AUDIT) and 'Axioms:' not in test.stdout
    print(test.stdout.strip())
    print('PASS',len(AUDIT),'closed statements for short components, 16 CSV comparisons and 16 deletions',flush=True)
