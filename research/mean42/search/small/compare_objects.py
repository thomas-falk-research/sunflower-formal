"""Optional byte-for-byte replay control with exactly the recorded toolchain."""
from pathlib import Path
import csv,hashlib

root=Path(__file__).resolve().parents[4]
base=root/'research/mean42'
if not __debug__:raise RuntimeError('enable assertions')

def entries(name):
    with (base/'results'/name).open() as f:
        rows=list(csv.reader(f))
    assert rows[0]==['module_path','sha256']
    values=dict(rows[1:])
    assert len(values)+1==len(rows)
    return values

def main():
    old=entries('range-objects.csv')
    expected=entries('eleven-objects.csv')
    assert len(old)==241 and len(expected)==349
    assert old.items()<=expected.items()
    path=base/'results/eleven-objects.log'
    lines=path.read_text().splitlines()
    actual={'generated/'+name:digest for digest,name in (s.split() for s in lines)}
    assert len(lines)==len(actual)
    if len(lines)==171:
        # The later marked-graph build emits 28 more objects. This
        # historical comparison still checks the original 349 digests.
        assert len(actual)==171
        actual={k:v for k,v in actual.items() if k in expected}
    assert len(actual)==143
    for p in expected:
        if not p.startswith('generated/'):
            actual[p]=hashlib.sha256((root/p).read_bytes()).hexdigest()
    diff=sorted(k for k in set(expected)|set(actual) if actual.get(k)!=expected.get(k))
    assert not diff,diff
    print('PASS 241 previous and 108 additional proof object digests')
if __name__=='__main__':main()
