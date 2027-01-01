"""Check recorded closures, inventory and declared theorem coverage through SparsePath."""
from review_g79 import ROOT, RESULTS, HERE, inventory, module, run_log, check_reports
import review_ninepath
import argparse
import hashlib
import gzip
import re
from pathlib import Path


def verify(build=None):
    review_ninepath.verify(build)
    saved=inventory('sparse')
    assert len(saved)==1
    path,digest=next(iter(saved.items()))
    assert module(path)=='SparsePath'
    whole=run_log('sparse')
    assert whole==run_log('ninepath')|{'SparsePath'} and len(whole)==404
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    assert roots[207]=='SparsePath'
    decls=['SparsePath.'+x for x in re.findall(
        r'^(?:Lemma|Theorem|Corollary) (\w+)',(HERE/'SparsePath.v').read_text(),re.M)]
    assert len(decls)==6 and decls==audit[615:621]
    check_reports('sparse',decls)
    with gzip.open(RESULTS/'disjoint-sparse-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==4
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert all(x in joined for x in ('sparse_path','sparse_cut','IotaRate.GAtMost 4 78','UpperBound 4 3 79'))
    print('404 libraries in SparsePath closure, 6 reports closed and 4 assumption checks in all 208 graph imports')
    if build:
        assert (ROOT/path).with_suffix('.v').read_bytes()==(build/path).with_suffix('.v').read_bytes()
        assert hashlib.sha256((build/path).read_bytes()).hexdigest()==digest
        print('The final SparsePath source and object also match')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
