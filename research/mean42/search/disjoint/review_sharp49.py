"""Audit the equality witness and the proof obstructing an extension."""
import argparse
import gzip
import hashlib
from pathlib import Path
import re

from review_g79 import HERE, RESULTS, ROOT, inventory, module, run_log, check_reports


def verify(build=None):
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    names='Sharp49 Twin49 Lock49'.split()
    assert names==roots[248:251]
    decls=[]
    for name in names:
        src=(HERE/(name+'.v')).read_text()
        assert not re.search(r'\b(Axiom|Admitted|admit|Parameter|Conjecture|Abort)\b',src)
        decls.extend(name+'.'+q for q in re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)',src,re.M))
    assert decls==audit[903:917] and len(decls)==14
    report=check_reports('sharp49',decls)
    assert '~ LinkCombine.MeetingBound 4 48\nClosed under the global context' in report
    with gzip.open(RESULTS/'disjoint-sharp49-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==12
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert r'MeetingBound 4 49 /\ ~ MeetingBound 4 48' in joined
    assert 'fun F : list (list nat) => size_lock49 F meeting49' in joined
    libs=run_log('sharp49')
    assert len(libs)==224 and len(libs-run_log('g76'))==3
    assert libs-run_log('g76')==set(names)
    saved=inventory('sharp49')
    assert {module(p) for p in saved}==set(names)
    if build:
        for p,digest in saved.items():
            assert (ROOT/p).with_suffix('.v').read_bytes()==(build/p).with_suffix('.v').read_bytes(),p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest()==digest,p
        print('Exact source and object matches through Lock49')
    print('224 checked libraries, 14 closed reports and the joint applications of meeting49')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
