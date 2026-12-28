"""Check recursive coverage and label the assumption audit. Run after check.sh."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

THEOREMS = """
Six.distribution_bound Six.exterior_compatibility Six.full_row_budget
Six.at_least_six Six.no_four Six.no_five Six.six_full_limit Six.mean_with_five
Six.six_reduction Six.conditional_six68
ExteriorBook.cert_blocks ExteriorTable.cert_rows ExteriorPay.shared_exterior
ExteriorPay.ext_account_split ExteriorRows.net_row
Tetra.four_tight_faces TightRows.shape_facts TightRows.four_special
ShadowCap.all_routes TetraCap.tetra_ceiling Six.high_impossible
Six.net_exception_exact Six.net_total_exact
Identities.shared_completions Identities.named_pair Identities.named_triple
Identities.pair_budget Identities.triple_budget Identities.multiplicity_caps
Identities.meeting_identity Identities.incidence_identity
SixEdges.six_completions SixEdges.triangle_partition
Records.score_check Records.directed_identity Records.first_mock Records.second_mock
""".split()


def run():
    if not __debug__:
        raise RuntimeError('enable assertions')
    proof = Path('proof')
    transcript = Path('results/recursive.log').read_text().splitlines()
    assert transcript[-1] == 'Modules were successfully checked'
    checked = {s.removeprefix('Checking library: ') for s in transcript
               if s.startswith('Checking library: ')}
    local = {f.stem for f in proof.glob('*.v')}
    assert local <= checked, sorted(local-checked)
    print('Recursive coverage',len(local),'local sources,',len(checked),'distinct libraries')
    with TemporaryDirectory() as tmp:
        source = Path(tmp)/'Closed.v'
        source.write_text('Require Import Five Records SixEdges.\n' +
                          ''.join(f'Check {t}. Print Assumptions {t}.\n' for t in THEOREMS))
        r = subprocess.run(['coqc','-Q','../../../coq','Sunflower',str(source)],
                           cwd=proof,capture_output=True,text=True,check=True)
        assert not r.stderr, r.stderr
        entries = r.stdout.split('Closed under the global context')
        assert len(entries)==len(THEOREMS)+1 and not entries[-1].strip()
        for theorem, entry in zip(THEOREMS,entries):
            assert theorem.split('.')[1] in entry and 'Axioms:' not in entry
            print('\n'+theorem)
            print("\n".join(line.rstrip() for line in entry.strip().splitlines()))
            print('Closed under the global context')
        print('\nPASS',len(THEOREMS),'explicit assumption audits')


if __name__=='__main__':
    run()
