"""Audit the order-76 reduction and the independent finite orbit proof."""
import argparse
from pathlib import Path
import re
import gzip
import hashlib

from review_g79 import inventory, check_reports, run_log, module, ROOT, HERE, RESULTS

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build=None):
    lines=(HERE/'check.sh').read_text().splitlines()
    roots,audit=[line[7:-1].split() for line in lines if line.startswith(('roots=','audit='))]
    main='TopPair49 TwoSizes49 Floor76 Charge76 Groups76 Prices76 Order76 Transversal23 Residual49 PayPair49 Trace76'.split()
    small='PairOrbit49 OrbitData49 OrbitSound49'.split()
    assert main+small==roots[251:265]
    for key,names,index,count,closed,nlibs in [
            ('trace76',main,917,64,17,449),('orbit49',small,981,12,14,199)]:
        decls=[]
        for m in names:
            s=(HERE/(m+'.v')).read_text()
            assert not re.search(r'\b(Axiom|Admitted|admit|Parameter|Conjecture|Abort)\b',s)
            decls.extend(m+'.'+q for q in re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)',s,re.M))
        assert decls==audit[index:index+count] and len(decls)==count
        report=check_reports(key,decls)
        with gzip.open(RESULTS/f'disjoint-{key}-joined.txt.gz','rt') as stream:
            joint=stream.read()
        assert joint.count('Closed under the global context')==closed
        assert 'Axioms:' not in joint and 'Error:' not in joint
        if key=='trace76':
            assert 'length (miss R F) = 27%nat' in report and '41 <= length (rest49 F a b)' in report
            assert 'forced_root76' in joint
        else:
            assert 'all_matchings49' in joint and 'matching49 t -> located49 i j t' in report
        assert '~ exhausted49 F R a b (domain49 F R a b)' in joint
        checked=run_log(key)
        assert len(checked)==nlibs
        records=inventory(key)
        assert {module(p) for p in records}=={x for x in checked if not x.startswith('Coq.')}
        if key=='trace76':
            prev=run_log('g76')-set('Prices77 FrameBound77 SeventySix Groups77 Charge77'.split())
            assert checked==prev|set(main)
            assert len(run_log('order76'))==445 and run_log('order76')==checked-set(main[7:])
            assert len(run_log('twosizes49'))==329 and run_log('twosizes49')<=checked
            assert len(records)==234
            old=inventory('g76-closure')
            assert all(h==old[p] for p,h in records.items() if module(p) not in main)
        else:
            assert len(records)==3 and set(small).isdisjoint(run_log('trace76'))
        if build:
            for p,h in records.items():
                assert (build/p).with_suffix('.v').read_bytes()==(ROOT/p).with_suffix('.v').read_bytes(),p
                assert hashlib.sha256((build/p).read_bytes()).hexdigest()==h,p
            print(key,'exact source and object matches',len(records))
        print(key,'closed declarations',len(decls),'recursively checked libraries',nlibs)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt',type=Path)
    verify(parser.parse_args().rebuilt)
