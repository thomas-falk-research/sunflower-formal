"""Verify inventories and reports for the order-78 partition, optionally against a fresh build."""
import argparse
import gzip
import hashlib
import re
from pathlib import Path
from review_g79 import ROOT, RESULTS, HERE, inventory, module, run_log, check_reports
import review_sparse


def stage(name,previous,modules,start,offset,count,build):
    saved=inventory(name)
    assert {module(p) for p in saved}==set(modules) and len(saved)==len(modules)
    assert run_log(name)==run_log(previous)|set(modules)
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    assert roots[start:start+len(modules)]==modules
    decls=[]
    for m in modules:
        source=(HERE/(m+'.v')).read_text()
        assert not re.search(r'\b(Axiom|Admitted|admit|Parameter|Conjecture|Abort)\b',source)
        decls.extend(m+'.'+x for x in re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)',source,re.M))
    assert len(decls)==count and decls==audit[offset:offset+count]
    check_reports(name,decls)
    if build:
        for p,digest in saved.items():
            assert (ROOT/p).with_suffix('.v').read_bytes()==(build/p).with_suffix('.v').read_bytes(),p
            assert hashlib.sha256((build/p).read_bytes()).hexdigest()==digest,p
        print('Exact new source and object matches through',modules[-1])
    print(len(run_log(name)),'libraries checked through',modules[-1],count,'new closed reports')


def verify(build=None):
    review_sparse.verify(build)
    stage('wheel','sparse','MixedPath Wagner WagnerCharge WagnerPeak WagnerPath Wheel78'.split(),
          208,621,56,build)
    with gzip.open(RESULTS/'disjoint-wheel-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==6
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert all(x in joined for x in ('sparse_cut_k','no_independent_corners','no_peak78','groups78',
                                    'IotaRate.GAtMost 4 78','UpperBound 4 3 79'))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
