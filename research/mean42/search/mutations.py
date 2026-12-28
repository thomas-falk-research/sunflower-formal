"""Compile valid statements and then require Coq to reject single-value changes."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

CASES=[
    ('coefficient', '(pairsum token (fam (representative 59)) + 3*1*(3-1))%Z = 377%Z',
     '3*1', '4*1'),
    ('center', 'value f16 0 = 3284%Z','3284','2883'),
    ('meeting', 'length (Meeting baseRoot W50) = 44%nat','44','42'),
    ('table', 'certified_table slots16 16 0 276 56036 = true','56036','56035'),
    ('gluing', 'frequency f15 0 = 3%Z','3%Z','2%Z'),
    ('crossed star', 'splitb crossed 0 = false','false','true'),
    ('uniform penalty', 'three_price boundary_lab boundary_counts = 174%Z','174','173'),
    ('corrected penalty', 'let z:=lab 0 0 1 2 in (three_price z boundary_counts + raise3 z boundary_counts)%Z = 149%Z','149','148'),
    ('same neighbour','forallb audit_fix catalogue = true','true','false'),
    ('minimum coloured cost', 'due 8 = 250%Z','250','249'),
    ('exterior debit','debit 8 = 60%Z','60','59'),
    ('charged row', 'bill4 (lab 1 1 1 2) (cnt 1 1 2 1 2 2) true true true false = 60%Z','60','59'),
    ('tetrahedral test','ExteriorTable.special (lab 1 1 1 2) (cnt 1 1 2 1 2 2) = true','true','false'),
    ('routes','forallb test_routes catalogue = true','true','false'),
    ('historical repair','mock_M 10 6 = 2903%nat','2903','2902'),
    ('meeting expansion','(6*square_sum W50-3*Q2 W50+R2 W50-6*50)%Z = (6*1640)%Z','1640','1641'),
    ('eight-block twins','forallb FacePeak.twin_test catalogue = true','true','false'),
    ('shared cut triggers','FacePrice.bonus (lab 1 1 1 2) (cnt 1 1 2 1 2 2) true true true false = 1440%Z','1440','0'),
    ('boundary four','FacePrice.bonus (lab 1 1 1 2) (cnt 1 1 2 1 2 0) true true true false = 0%Z','0%Z','1440%Z'),
    ('narrow premium','FacePrice.debit 5 = 56%Z','56','55'),
    ('failed edge','PeakDefs.estimate PeakRates.MiddleBook 8 true true true 1 2 1 1 2 0 0 = 96%Z','96','78'),
    ('low tariff','PeakBound.loss PeakRates.LowBook 14 = 2100%Z','2100','2101'),
    ('middle tariff','PeakBound.loss PeakRates.MiddleBook 15 = 2040%Z','2040','2041'),
    ('top tariff','PeakBound.loss PeakRates.TopBook 16 = 2416%Z','2416','2415'),
    ('common signal maximum','SignalDefs.worst 24 (-24) (-24) 0 = 0%Z','0%Z','24%Z'),
    ('visible replacement','SignalRates.changeRate true true false 1 2 0 2 2 2 = 24%Z','24','23'),
    ('other endpoint','SignalRates.changeRate true true false 0 2 0 2 0 2 = (-24)%Z','-24','-23'),
    ('linked bill','SignalDefs.combined (lab 0 1 2 0) (cnt 2 2 2 0 2 2) true true true false = 0%Z','0%Z','24%Z'),
    ('empty core', 'Extend.conflict 7 56 448 = true','true','false'),
    ('duplicate guard', 'Extend.conflict 7 7 7 = false','false','true'),
    ('degree 15 attainable', 'Extend.root_test 0 0 2 3 3 5 = false',' 5 =',' 6 ='),
    ('second split needed', 'SecondCert.second_test 1 1 2 2 2 4 = false',' 4 =',' 5 ='),
    ('second split ceiling', 'MixDefs.ceiling 10 true true false 3 1 1 2 2 2 2 = 6%nat',
        'true true false','true false false'),
    ('failed edge fee', 'MixDefs.estimate true true 10 true true false 3 1 1 2 2 2 2 = 303%Z',
        '303','200'),
    ('mixed row flag', 'MixDefs.bill4 true (lab 1 1 2 3) (cnt 2 1 2 1 2 2) true true false false = (-1)%Z',
        'bill4 true','bill4 false'),
    ('twin billed', 'MixDefs.bill4 true (lab 1 1 0 0) (cnt 0 3 3 3 3 0) true true false false = 0%Z',
        '0%Z','1%Z'),
    ('degree 13 loss','Eight.loss 13 = 4246%Z','4246','4245'),
    ('degree 14 loss','Eight.loss 14 = 4242%Z','4242','4240'),
    ('degree 15 loss','Eight.loss 15 = 4240%Z','4240','4241'),
    ('degree 16 loss','Eight.loss 16 = 4240%Z','4240','4241'),
    ('seven deficit','(1240*(276-14*18)-7*4246)%Z = 38%Z','38%Z','37%Z'),
    ('six-neighbour test', 'six_neighbours crossed 0 = 0%Z','0%Z','1%Z')]

def compile_one(out,claim):
    out.write_text('Require Import PairMultiplicity NeighbourControl Sharp Five Records. Require Seven Eight Rooted.\nExample probe : '+claim+'.\nProof. vm_compute. reflexivity. Qed.\n')
    return subprocess.run(['coqc','-Q','../../../coq','Sunflower',str(out)],
                          cwd='proof',text=True,capture_output=True,timeout=180)

if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        for name,correct,old,new in CASES:
            a=compile_one(Path(tmp)/'Positive.v',correct)
            if a.returncode:
                raise RuntimeError(a.stderr)
            b=compile_one(Path(tmp)/'Negative.v',correct.replace(old,new))
            if b.returncode==0 or "Unable to unify" not in b.stderr:
                raise RuntimeError(name+b.stderr)
            print("PASS",name,"Coq accepted original, rejected",old,"changed to",new)
