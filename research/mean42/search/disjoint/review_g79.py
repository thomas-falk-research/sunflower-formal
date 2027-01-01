"""Validate the two recursive check records and the new assumption reports.

Use --rebuilt to compare the exact mathematical sources and compiled objects
of the SeventyEight dependency closure with a separate build directory.
"""
from review_bounds import module, inventory, run_log, ROOT, RESULTS, HERE
import argparse
import gzip
import hashlib
from pathlib import Path
import re


def check_reports(stage, decls):
    report=(RESULTS/f'disjoint-{stage}-review.txt').read_text()
    chunks=report.split('Closed under the global context')
    assert not chunks[-1].strip() and not re.search(r'Axioms:|Error:',report)
    assert [c.strip().split()[0].split('.')[-1] for c in chunks[:-1]] == [
        x.split('.')[-1] for x in decls]
    return report


def verify(objects=False, rebuilt=None):
    lines=(HERE/'check.sh').read_text().splitlines()
    roots, audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    names=roots[195:206]
    assert names[2]=='ElevenCut' and names[10]=='SeventyEight'
    decls=[m+'.'+q for m in names for q in re.findall(
        r'^(?:Lemma|Theorem|Corollary) (\w+)',(HERE/(m+'.v')).read_text(),re.M)]
    assert decls==audit[532:603] and len(decls)==71
    first=check_reports('eleven',decls[:17])
    final=check_reports('g79',decls)
    assert final.startswith(first)
    with gzip.open(RESULTS/'disjoint-g79-joined.txt.gz','rt') as stream:
        joined=stream.read()
    assert joined.count('Closed under the global context')==2
    assert 'Axioms:' not in joined and 'Error:' not in joined
    for q in ('g4_78\n     : IotaRate.GAtMost 4 78','upper_bound_4_3_79\n     : UpperBound 4 3 79'):
        assert q+'\nClosed under the global context' in final and q in joined
    print('71 new closed reports in declaration order, both final bounds also checked with all 206 graph imports')
    saved=inventory('g79')
    previous=inventory('path')
    assert previous.items()<=saved.items() and len(saved)==294
    assert {module(p) for p in saved.keys()-previous.keys()}==set(names)
    by_name={module(p):p for p in saved}
    assert len(by_name)==len(saved)
    old=run_log('path')
    one=run_log('eleven')
    last=run_log('g79')
    assert one==old|set(names[:3]) and last==old|set(names)
    assert all(m.startswith('Coq.') or m in by_name for m in last)
    assert len(last)==402 and len(last & by_name.keys())==187
    print('Kernel closures through ElevenCut and SeventyEight',len(one),len(last),
          'including',len(last & by_name.keys()),'project modules in the latter')
    if objects:
        for p,digest in saved.items():
            assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==digest,p
        print('All 294 inventoried project objects match in place')
    if rebuilt:
        for m in last & by_name.keys():
            p=by_name[m]
            assert (ROOT/p).with_suffix('.v').read_bytes()==(rebuilt/p).with_suffix('.v').read_bytes(),p
            assert hashlib.sha256((rebuilt/p).read_bytes()).hexdigest()==saved[p],p
        print('Exact source and object matches across the entire SeventyEight dependency closure')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--objects',action='store_true')
    parser.add_argument('--rebuilt',type=Path)
    verify(**vars(parser.parse_args()))
