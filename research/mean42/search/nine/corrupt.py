"""Positive and single-change negative controls through the proof checker."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

HERE=Path(__file__).resolve().parent

CASES=[
    ('omitted orbit','coverage negatives = true','negatives','(tl negatives)'),
    ('attained root','inspect_root (ask 1 0 0 1 3 3) = false','false','true'),
    ('coincident pair','five 5 5 8 1 1 2 = true','5 5','5 6'),
    ('third tone absent','five 5 5 8 1 1 2 = true','8','0'),
    ('uncommon exterior','five 2 2 2 3 3 3 = true','2 2 2','2 2 4'),
    ('first occurrence','record3 8 0 8 0 1 2 = ask 1 0 1 0 1 2','ask 1 0 1','ask 1 0 2'),
    ('band edge','Nine.loss 15 = 613%Z','613','612'),
    ('eight deficit','(208*(4*69-14*18)-8*613)%Z = 88%Z','88','87'),
    ('lost completion','inspect15 leaves15 (ask 0 0 0 1 3 3) = true','leaves15','(tl leaves15)'),
    ('invalid leaf','audit15 (hd [] leaves15) = true','(hd [] leaves15)','(tl (hd [] leaves15))'),
    ('fee at degree fifteen','fee15 0 0 0 1 3 3 = 96%Z','96','95'),
    ('nine deficit','(512*(4*69-14*18)-9*1360)%Z = 48%Z','48','47')]

def check(out,claim):
    out.write_text("""Require Import Nine Witnesses StarCost StarRows.
Import ListNotations. Local Open Scope nat_scope.
Example validate : """+claim+""".
Proof. vm_compute. reflexivity. Qed.
""")
    return subprocess.run(['coqc','-Q','../../proof','','-Q','../../../../coq','Sunflower',str(out)],
                          cwd=HERE,text=True,capture_output=True)

if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        for label,claim,old,new in CASES:
            assert claim.count(old)==1
            bad=claim.replace(old,new)
            r=check(Path(tmp)/'Before.v',claim)
            if r.returncode: raise RuntimeError((label,claim,r.stderr[-700:]))
            r=check(Path(tmp)/'After.v',bad)
            if r.returncode==0 or 'Unable to unify' not in r.stderr:
                raise RuntimeError((label,bad,r.stderr[-700:]))
            print('PASS original, REJECT',label,flush=True)
