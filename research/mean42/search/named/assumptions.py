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
FacePacking.four_bounded_faces FacePeak.twin_table FacePeak.eight_no_tetra
FaceDebit.exclusive_charges FaceDebit.premium_cap
CrossBudget.bipartite_four SharedCut.shared_cut
FacePrice.cert_blocks FacePrice.cert_rows FacePrice.ext_account_split
FaceRows.cut_row FaceRows.cut_total FaceBound.face_bound FaceBound.face_band
FaceBound.deficit_low FaceBound.six_degrees FaceBound.face_reduction FaceBound.conditional_faces68
PeakCheck.cert_blocks PeakCheck.cert_rows PeakPrice.ext_account_split
PeakRows.local_consistent PeakRows.peak_incidence PeakRows.peak_row PeakRows.peak_total
PeakBound.peak_bound PeakBound.six_saturated PeakBound.six_rigid
PeakBound.mean_with_mixed_six PeakBound.peak_reduction PeakBound.conditional_peak68
SignalCheck.cert_blocks SignalCheck.cert_rows SignalBook.warned_tr
SignalBook.quote_book SignalBook.ext_account_split SignalRows.worst_ok
SignalRows.signal_incidence SignalRows.signal_row SignalRows.signal_total
Seven.signal_budget Seven.saturated_bound Seven.at_least_seven Seven.no_six
Seven.mean_with_six Seven.seven_reduction Seven.conditional_seven68
Packing.pack_mono Packing.pack_offered SearchSound.run_complete
ExtCert.no_failed_16 TwinCert.no_twins_16 Projection.seeds Projection.root_cells
Projection.forced_slot Obstruction.extension_obstruction Obstruction.strong_edge Obstruction.twin_obstruction
SecondCert.no_failed_15 Second.second_obstruction Second.second_edge
MixBlocks.cert_blocks MixCheck.cert_rows MixOrder.order_four MixOrder.high_consistent
MixOrder.actual_ceiling MixOrder.actual_estimate
MixBook.paintable MixBook.quote_book MixBook.ext_account_split MixRows.exterior_raw
MixRows.mix_incidence MixRows.mix_row MixRows.mix_total Eight.mix_bound Eight.mix_max
Eight.eight_bound Eight.at_least_eight Eight.no_seven Eight.eight_full_limit
Eight.mean_with_seven Eight.eight_reduction Eight.conditional_eight68
Rooted.rooted_nonextension Rooted.seventeen_nonextension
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
        source.write_text('Require Import Five Records SixEdges. Require Seven Eight Rooted.\n' +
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
