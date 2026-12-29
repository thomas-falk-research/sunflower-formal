"""The final stage of the combined range and marked-link checker."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
STAGES=[
    'Slack Census16 Leaves16 Catalogue16 RepData RepCover',
    'SlotPrices ElevenRates ElevenDefs ElevenOrder ElevenBlocks ElevenBook',
    'ElevenCheck ElevenRows',
    'SlotAudit SlotCost ElevenBound Eleven NamedSixteen SlotTests']
MODULES=' '.join(STAGES).split()
ROOTS=['Eleven','SlotTests','Slack','NamedSixteen']
NAMES='''
Slack.balanceA Slack.zero_slack Slack.tight15 Slack.tight_whole Slack.tight_blocks
Census16.at_end16 Catalogue16.catalogue16
RepCover.maps_ok15 RepCover.maps_ok16 RepCover.reindex_rep
SlotAudit.audited15 SlotAudit.audited16 SlotCost.cost_from_reps
ElevenBlocks.cert_blocks ElevenCheck.cert_rows ElevenBook.ext_account_split
ElevenRows.star_total ElevenBound.whole15 ElevenBound.whole16 ElevenBound.marked_bound
NamedSixteen.degree16_profiles NamedSixteen.spectrum16 NamedSixteen.six_neighbours
Eleven.marked_limit Eleven.tight_impossible Eleven.ceiling10 Eleven.no_ten
Eleven.at_least_eleven Eleven.mean_with_ten Eleven.eleven_reduction Eleven.conditional_eleven68
'''.split()

def emit(folder):
    assert set(MODULES)=={p.stem for p in HERE.glob('*.v')}
    for script in ['retain16','represent','price']:
        subprocess.run([sys.executable,str(HERE/(script+'.py'))],check=True)
    for m in MODULES:
        (folder/(m+'.v')).write_bytes((HERE/(m+'.v')).read_bytes())

def build(compile_one):
    def stage(i):
        for m in STAGES[i].split():compile_one(m)
    with ThreadPoolExecutor(max_workers=3) as pool:
        census=pool.submit(stage,0)
        for m in STAGES[1].split():
            compile_one(m)
            if m=='ElevenDefs':
                checks=pool.submit(compile_one,'ElevenCheck')
        checks.result()
        compile_one('ElevenRows')
        census.result()
    stage(3)

def statements(folder,flags):
    p=folder/'VerifyZero.v'
    p.write_text('Require '+' '.join(ROOTS)+'.\n'+
                 ''.join(f'Check {n}. Print Assumptions {n}.\n' for n in NAMES))
    test=subprocess.run(['coqc',*flags,p.name],cwd=folder,capture_output=True,text=True)
    assert not test.returncode and not test.stderr,test.stderr
    assert test.stdout.count('Closed under the global context')==len(NAMES) and 'Axioms:' not in test.stdout
    print(test.stdout.strip())
    print('PASS',len(NAMES),'closed statements for the marked-link argument')
    print('PASS six paired controls in SlotTests',flush=True)
