"""Cross-check archived Coq receipts through WidthTwo, optionally matching local builds.

The receipts are evidence of previous runs. To repeat the kernel checks use fresh.sh.
"""
from pathlib import Path
import argparse
import csv
import gzip
import hashlib
import re

if not __debug__:
    raise RuntimeError('assertions required')

HERE = Path(__file__).resolve().parent
RESULTS = HERE.parents[1] / 'results'
ROOT = HERE.parents[3]
STAGES = ['five', 'three', 'heavy', 'triangle']


def inventory(stage):
    with (RESULTS/f'disjoint-{stage}-objects.csv').open() as source:
        records = list(csv.DictReader(source))
    index = {r['module_path']:r['sha256'] for r in records}
    assert len(records)==len(index)
    for name, digest in index.items():
        path = Path(name)
        assert not path.is_absolute() and '..' not in path.parts and path.suffix=='.vo'
        assert (ROOT/path).with_suffix('.v').is_file()
        assert re.fullmatch('[a-f0-9]{64}',digest)
    return index


def kernel(stage):
    path = RESULTS/f'disjoint-{stage}-kernel.log.gz'
    with gzip.open(path, 'rt') as source:
        data = source.read()
    batches = [s for s in re.split('^===== .* =====\n',data,flags=re.M) if s.strip()]
    checked = set()
    for batch in batches:
        assert batch.splitlines()[-1]=='Modules were successfully checked'
        modules = re.findall('^Checking library: (.*)$',batch,re.M)
        assert modules
        checked.update(modules)
    return checked


def verify(objects, baseline, checked_graph):
    script = (HERE/'check.sh').read_text()
    roots, audit = [line[7:-1].split() for line in script.splitlines()
                    if line.startswith(('roots=','audit='))]
    known, queries = {},[]
    for stage in STAGES:
        entries = inventory(stage)
        assert known.items() <= entries.items()
        new = set(entries)-set(known)
        modules = {('Sunflower.' if p.startswith('coq/') else '')+Path(p).stem for p in new}
        checked = kernel(stage)
        if stage=='five':
            checked |= kernel('five-pair')
        assert len(modules)==len(new) and modules<=checked
        known = entries
        review = (RESULTS/f'disjoint-{stage}-review.txt').read_text()
        assert 'Axioms:' not in review
        sections = review.split('Closed under the global context')
        assert not sections[-1].strip()
        queries.extend(s.strip().split()[0].split('.')[-1] for s in sections[:-1])
        print(stage,'objects',len(known),'new',len(new),'closed reports',len(sections)-1)
    # Reports may display a short or a qualified name. Match the name and
    # position of every report, while check.sh supplies the query to Coq.
    assert len(queries)==437 and queries==[s.split('.')[-1] for s in audit[:437]]
    expected = {Path(p).stem for p in known if '/search/disjoint/' in p}
    assert len(expected)==185 and expected==set(roots[:185])
    assert len(known)==273
    original = inventory('five')
    if baseline:
        for name,digest in original.items():
            obj = baseline/name
            assert obj.with_suffix('.v').read_bytes()==(ROOT/name).with_suffix('.v').read_bytes()
            assert hashlib.sha256(obj.read_bytes()).hexdigest()==digest,name
        print('Matched',len(original),'rebuilt baseline source and object pairs')
    if checked_graph:
        extra = set(known)-set(original)
        for name in extra:
            obj = checked_graph/Path(name).name
            assert hashlib.sha256(obj.read_bytes()).hexdigest()==known[name],name
        print('Matched',len(extra),'additional kernel input objects')
    if objects:
        for name,digest in known.items():
            assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
        print('Matched all local Coq object hashes')
    print('PASS recorded library coverage, object continuity and declaration order')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--objects',action='store_true',help='also compare in-place .vo files')
    parser.add_argument('--baseline',type=Path,help='repository root of a second in-place build')
    parser.add_argument('--checked-graph',type=Path,help='flat directory of graph kernel inputs')
    args = parser.parse_args()
    verify(args.objects,args.baseline,args.checked_graph)
