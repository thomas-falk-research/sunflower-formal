"""Re-run positive and deliberately damaged statements through the kernel."""
from pathlib import Path
import subprocess,sys

head="""Require Import Trials Offers.
Import ListNotations. Local Open Scope nat_scope.
Definition dkt ts K:=(length K,rate K,map (offer K) ts).
Definition first:=hd (Build_sample 0 [] [] 0 0) trials.
Definition corrupt:=Build_sample (support first) (planted first) (projected first) (pivot first) 999.
"""
checks=[
 ('shapes','forallb (fun w=>existsb (Pentagon.matches w) SH) Pentagon.vectors','SH','Pentagon.shapes','(tl Pentagon.shapes)'),
 ('point-price','proposal (dkt CAP (nth 1 catalogue [])) (dkt CAP (nth 71 catalogue []))','CAP','tickets','[[];[0];[1]]'),
 ('trace','test TRACE','TRACE','first','corrupt')]
for label,body,key,original,mutation in checks:
    for bad,text in enumerate((original,mutation)):
        term=body.replace(key,text)
        path=Path('Mutation.v')
        path.write_text(head+'Example control : '+term+'=true. Proof. exact (eq_refl true <: '+term+'=true). Qed.\n')
        p=subprocess.run(['coqc',*sys.argv[1:],str(path)],capture_output=True,text=True)
        if bad:
            assert p.returncode and ('Unable to unify' in p.stderr or 'expected to have type' in p.stderr),p.stderr[:400]
        else:assert p.returncode==0,p.stderr[:400]
    print('PASS original and REJECT mutation',label,flush=True)
