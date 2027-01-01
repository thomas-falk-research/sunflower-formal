"""Compare the 76-bound reports, kernel dependency set, and optional fresh build."""
import argparse
import gzip
import hashlib
from pathlib import Path
import re

from review_g79 import HERE, RESULTS, ROOT, inventory, module, run_log, check_reports
import review_average47


def verify(build=None):
    review_average47.verify(build)
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    names='FrameBound77 Charge77 Groups77 Prices77 SeventySix'.split()
    assert names==roots[243:248]
    decls=[m+'.'+q for m in names for q in re.findall(
        r'^(?:Lemma|Theorem|Corollary) (\w+)',(HERE/(m+'.v')).read_text(),re.M)]
    assert decls==audit[864:903] and len(decls)==39
    report=check_reports('g76',decls)
    with gzip.open(RESULTS/'disjoint-g76-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==13
    assert 'Axioms:' not in joined and 'Error:' not in joined
    for q in ('g4_76\n     : IotaRate.GAtMost 4 76','upper_bound_4_3_77\n     : UpperBound 4 3 77',
              'exclude77\n     : forall F : Family, Regular 4 F -> length F = 77%nat -> False'):
        assert all(q+'\nClosed under the global context' in s for s in (report,joined)),q
    libs=run_log('g76')
    assert len(libs)==443
    assert libs==run_log('average47') | (run_log('five77')-{'Count77'}) | set(names)
    saved=inventory('g76-closure')
    assert len(saved)==228
    assert {module(p) for p in saved}=={m for m in libs if not m.startswith('Coq.')}
    for key in ('g76','average47','meeting49','root49','w77'):
        assert inventory(key).items()<=saved.items(),key
    for p,digest in saved.items():
        src=(ROOT/p).with_suffix('.v')
        if module(p) in names:
            assert not re.search(r'\b(Axiom|Admitted|admit|Parameter|Conjecture|Abort)\b',
                                 src.read_text())
        if build:
            assert src.read_bytes()==(build/p).with_suffix('.v').read_bytes(),p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest()==digest,p
    print('39 new closed statements, both final bounds checked with all 248 graph modules')
    print('443 checked libraries include the 228 project modules in the saved dependency list')
    if build:
        print('Exact source and object matches across the entire SeventySix dependency closure')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
