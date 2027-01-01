"""Cross-check the source-only rebuild receipts, optionally with a local replay."""
from review_g79 import ROOT, RESULTS, HERE, inventory, module, run_log, check_reports
import argparse
import hashlib
import gzip
import re


def verify(build=None):
    clean=inventory('ninepath-clean')
    prior=inventory('g79')
    assert len(clean)==188
    assert set(clean)-set(prior)=={'research/mean42/search/disjoint/NinePath.vo'}
    assert sum(clean[p]==prior.get(p) for p in clean)==73
    old=run_log('g79')
    other=run_log('g79-clean')
    full=run_log('ninepath')
    assert old==other and old|{'NinePath'}==full
    assert {module(p) for p in clean}=={m for m in full if not m.startswith('Coq.')}
    print('Rebuilt SeventyEight and NinePath closures',len(other),len(full),'libraries')
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    assert roots[206]=='NinePath'
    declarations=['NinePath.'+q for q in re.findall(
        r'^(?:Lemma|Theorem|Corollary) (\w+)',(HERE/'NinePath.v').read_text(),re.M)]
    assert len(declarations)==12 and audit[603:615]==declarations
    report=check_reports('ninepath',declarations)
    assert '13 <= mass P' in report.split('path20_26\n')[1].split('Closed under')[0]
    with gzip.open(RESULTS/'disjoint-ninepath-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==3
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert 'IotaRate.GAtMost 4 78' in joined and 'UpperBound 4 3 79' in joined and 'path20_26' in joined
    print('All 12 reports closed. Both bounds and path20_26 closed with all 207 graph imports')
    if build:
        for p,h in clean.items():
            assert (ROOT/p).with_suffix('.v').read_bytes()==(build/p).with_suffix('.v').read_bytes(),p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest()==h,p
        print('All 188 clean project sources and compiled objects match')


if __name__=='__main__':
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
