"""Compile all new roots, compare the profile ledger and reject deletions."""
from concurrent.futures import ThreadPoolExecutor
import csv,subprocess
from stamps import HERE,generate,PARTS
STATIC=['MaskMark','MarkedGraph','Reach','Twelve','StampTests','MoreMarks']
MODULES=STATIC+[prefix+part for prefix in ('Stamp','LowMark') for part in PARTS]
ROOTS=['MoreMarks','StampTests']
AUDIT='''
MaskMark.stamp_map MaskMark.legal_dye MaskMark.lift_dye
MarkedGraph.edge_stamp MarkedGraph.marked_readback
StampCheck.cert_rows StampBlocks.cert_blocks StampAudit.audited15 StampAudit.audited16
StampBook.ext_account_split StampCost.cost_from_reps StampRows.star_total
StampBound.whole15 StampBound.whole16 StampBound.replacement_bound
Twelve.graph_budget Twelve.graph_score Twelve.twelve_exceptions Twelve.mean_with_eleven
Twelve.graph_profiles Twelve.eleven_slice Twelve.graph_reduction Twelve.conditional_graph68
Twelve.compare_mean Twelve.compare_bound StampTests.block_positive StampTests.fees_positive
StampTests.shared_positive StampTests.shared_negative
Reach.reach_inside LowMarkCheck.cert_rows LowMarkBlocks.cert_blocks
LowMarkAudit.audited15 LowMarkAudit.audited16 LowMarkBook.ext_account_split
LowMarkCost.cost_from_reps LowMarkRows.star_total LowMarkBound.whole15
LowMarkBound.whole16 LowMarkBound.replacement_bound MoreMarks.low_score
MoreMarks.marked_profiles MoreMarks.next_slices MoreMarks.marked_reduction
MoreMarks.conditional_marked68 MoreMarks.compare_mean MoreMarks.compare_bound
'''.split()

def emit(folder):
    assert set(STATIC)=={p.stem for p in HERE.glob('*.v')}
    for m in STATIC:
        name=m+'.v'
        (folder/name).write_bytes((HERE/name).read_bytes())
    generate(folder)
    generate(folder,low=True)

def build(compile_one):
    def stage(names):
        for m in names.split():
            compile_one(m)
    stage('MaskMark Reach MarkedGraph')
    def schedule(prefix):
        def run(suffixes):
            for m in suffixes.split():
                compile_one(prefix+m)
        run('Rates Prices Defs Order')
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(run,['Check','Audit Cost Blocks Book']))
        run('Rows Bound')
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(schedule,['Stamp','LowMark']))
    stage('Twelve StampTests MoreMarks')

def compare():
    def encode(rows):
        return '['+';'.join(f'(({a},{b},{c},{d}),({u},{v},{w},{x}))'
                            for a,b,c,d,u,v,w,x in rows)+']'
    def read(name):
        with open('results/graph-'+name+'.csv') as f:
            return [tuple(map(int,r[:8])) for r in list(csv.reader(f))[1:]]
    left=read('remaining')
    lost=read('excluded')
    extra=read('low-excluded')
    assert len(lost)==121 and len(left)==1129 and len(extra)==106 and len(set(left+lost+extra))==1356
    assert all(12<=sum(h[:4])<=13 for h in extra)
    assert all(sum(h[:4])==11 for h in lost) and all(12<=sum(h[:4])<=18 for h in left)
    body=''
    for n in range(11,19):
        test='survivors' if n==11 else 'left_after_marks'
        rows=lost if n==11 else [r for r in left if sum(r[:4])==n]
        body+=f'Example check{n} : {test} {n}={encode(rows)}. Proof. vm_compute;reflexivity. Qed.\n'
        body+=f'Fail Definition missing{n} : {test} {n}={encode(rows[:-1])} := ltac:(vm_compute;reflexivity).\n'
    for n in (12,13):
        rows=[r for r in extra if sum(r[:4])==n]
        test=f'filter (fun p=>negb (passes_low p)) (residual {n})'
        body+=f'Example extra{n} : {test}={encode(rows)}. Proof. vm_compute;reflexivity. Qed.\n'
        body+=f'Fail Definition remove{n} : {test}={encode(rows[:-1])} := ltac:(vm_compute;reflexivity).\n'
    return body

def statements(folder,flags):
    p=folder/'VerifyGraph.v'
    pre='Require StampTests. Require Import AllProfiles Ten Remaining Twelve MoreMarks. Import ListNotations. Local Open Scope Z_scope.\n'
    body=''.join(f'Check {n}. Print Assumptions {n}.\n' for n in AUDIT)
    p.write_text(pre+body+compare())
    test=subprocess.run(['coqc',*flags,p.name],cwd=folder,capture_output=True,text=True)
    assert not test.returncode and not test.stderr,test.stderr
    assert test.stdout.count('Closed under the global context')==len(AUDIT) and 'Axioms:' not in test.stdout
    print(test.stdout.strip())
    print('PASS',len(AUDIT),'closed statements, 10 CSV comparisons and 10 deletions',flush=True)
