"""Audit the classification of ordered pair completions."""
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
MODULES=['PairTypes','Anchored','RootPairs','GraphFlags']
AUDIT='''Anchored.number_of_types Anchored.pair_cover Anchored.unique_type
RootPairs.pair_type GraphFlags.single_other GraphFlags.read_pair'''.split()

def emit(folder):
    for m in MODULES:
        p=m+'.v'
        (folder/p).write_bytes((HERE/p).read_bytes())

def build(compile_one):
    for m in MODULES:compile_one(m)

def statements(folder,flags):
    p=folder/'VerifyPairs.v'
    body='Require Import GraphFlags. Import ListNotations. Local Open Scope nat_scope.\n'
    body+=''.join(f'Check {n}. Print Assumptions {n}.\n' for n in AUDIT)
    body+='''
Example ok : description [3;5;10;12]%N=(4,2,2,false).
Proof. vm_compute. reflexivity. Qed.
Fail Definition broken : description [3;5;10;12]%N=(4,2,1,false) := ltac:(vm_compute;reflexivity).
Example different : description [3;5;10;20]%N=(4,2,1,false).
Proof. vm_compute. reflexivity. Qed.
Fail Definition confusion : description [3;5;10;20]%N=description [3;5;10;12]%N := ltac:(vm_compute;reflexivity).
'''
    p.write_text(body)
    test=subprocess.run(['coqc',*flags,p.name],cwd=folder,capture_output=True,text=True)
    assert not test.returncode and not test.stderr,test.stderr
    assert test.stdout.count('Closed under the global context')==len(AUDIT) and 'Axioms:' not in test.stdout
    print(test.stdout.strip())
    print('PASS',len(AUDIT),'closed statements and two paired ordered-edge controls',flush=True)
